/// The JSON parser: a single-pass recursive descent over a `String` and a
/// byte OFFSET, with no intermediate representation and no backtracking.
///
/// WHY THIS EXISTS RATHER THAN THE `parsec` COMBINATORS. The parser used to be
/// built from `parsec`, whose input is `Text` = `List Char`. Parsing a
/// document therefore allocated a boxed cons cell per BYTE first
/// (`Text.of_string`), and then `alt [null, bool, string, array, object,
/// number]` made every value at every nesting level try and fail up to five
/// parsers, each re-walking that list. Measured on a real 827 KB corpus (four
/// session-history blocks): **5854 ms** to parse, against **6 ms** to read the
/// same bytes from disk. The JSON was not the cost; the linked-list walk and
/// the failed alternatives were.
///
/// This walks the UTF-8 bytes once. `String.get` is an O(1) byte read,
/// `String.length` is O(1), and `String.slice`/`String.drop` are byte
/// oriented, which is all a JSON scanner needs. Dispatch is on the first byte
/// of a value, so a value is never attempted by a parser that cannot match it.
///
/// THE AFFINE IDIOM. A match-pattern binder is given an unresolved type
/// variable by the affine walk (`Option.some b` reports `b : A`, not `b : U8`),
/// so it cannot see that `Copy U8` licenses reusing `b`. The cheap fix, used
/// throughout, is to use the bound byte ONCE -- in an equality test -- and
/// re-read it with `String.get` when it is needed again. `String.get` is an
/// O(1) `ptr[i]` on the compiled backend, so two reads beat a `Clone.clone`
/// pair. `Clone.clone` remains the escape where a value is genuinely needed
/// twice (see `utf8_of_codepoint`'s callers and `object_after_value`).
///
/// SEMANTICS ARE UNCHANGED, deliberately, including the odd ones:
///   * a fractional or exponent literal parses to its INTEGER truncation --
///     there is no `String -> F64` in the language (only `F64.bits_of_string`,
///     which yields a bit pattern), so the parser accepts the JSON grammar
///     without inventing a value it cannot represent;
///   * a `\uXXXX` surrogate half becomes U+FFFD, not a combined pair;
///   * duplicate object keys: the LAST wins (the old `pairs_to_map` inserted
///     from the front of a reversed list, so the earliest pair went in last and
///     overwrote the rest).
///
/// `Json.parse`'s signature is unchanged, so every consumer -- `toolkit`,
/// `lsp`, `serde_backend`, and the compiler surface through `serde` -- is
/// untouched.
use init::string {}
use init::number {}
use init::copy {}
use std::map {Map, BTreeMap}
use lib::types {Json, Json.Number, Json.ParseError}

// ─── errors ─────────────────────────────────────────────────────────────

/// A failure names what was expected and what was there, the shape the old
/// `ParseError.expected` produced: `Json.ParseError.to_string` renders it as
/// `expected: <e> found: <f>`.
def expect_err (what : String) (found : String) : Json.ParseError :=
    Json.ParseError.expected what found

// ─── bytes ──────────────────────────────────────────────────────────────

/// A byte as an `I64`, so every comparison downstream is in a type whose
/// `Copy` instance resolves and no pattern binder has to be reused. `-1` is
/// past the end.
///
/// `String.get`, through an `Option`, because that is the accessor every
/// published nightly has.
///
/// THE ONE-LINE OPTIMIZATION WAITING ON A NIGHTLY. `String.get`'s bounds check
/// is an O(i) `memchr` on the compiled backend (`monad_string_has_index`), so a
/// scanner built from it is QUADRATIC: measured, 800,000 `String.get` reads
/// took **6086 ms** where the same loop reading no bytes took 10 ms. The
/// support for the fix -- `#[native string_byte_at]` in `init/string.mo`, its
/// `monad_string_byte_at` in `runtime/src/runtime_core.c`, its
/// `native_runtime_fn_name` entry and `runtime_declarations` declare in
/// `codegen/src/natives.mo`, and its arm in `rust/core/src/core_native.rs` --
/// is landed but NOT used here yet, because this mote is compiler-source
/// surface: a nightly predating the native cannot build the tree, so using it
/// before one is published breaks bootstrap (`AGENTS.md`, "Two-step rollout").
/// Once a nightly carries it, this body becomes `String.byte_at s i` and the
/// parser stops being quadratic. `tests/zz_at_bench.mo` records the numbers.
def at (s : String) (i : I64) : I64 :=
    match String.get s i {
        Option.none => 0i64 - 1i64,
        Option.some b => U8.to_i64 b,
    }

/// How many bytes `s` holds. O(1), and named so the scan reads as offsets.
def len (s : String) : I64 :=
    String.length s

def is_digit_at (s : String) (i : I64) : Bool :=
    let c : I64 := at s i in
    Bool.and (Bool.not (I64.lt c 48i64)) (Bool.not (I64.gt c 57i64))

def is_ws_at (s : String) (i : I64) : Bool :=
    let c : I64 := at s i in
    Bool.or (I64.beq c 32i64)
        (Bool.or (I64.beq c 9i64) (Bool.or (I64.beq c 10i64) (I64.beq c 13i64)))

/// The text at `i` for an error message: one character if it is there and
/// printable, `end of input` past it, and the raw byte otherwise (a control
/// byte or a UTF-8 lead, which is what the old parser reported too).
def found_text (s : String) (i : I64) : String :=
    let c : I64 := at s i in
    if I64.lt c 0i64 then "end of input"
    else if Bool.or (I64.lt c 32i64) (I64.gt c 126i64)
    then String.from_list [U32.to_u8 (I64.to_u32 c)]
    else String.slice s i 1

/// `s` contains `lit` starting at `i`.
def has_at (s : String) (i : I64) (lit : String) : Bool :=
    let n : I64 := String.length lit in
    Bool.and (Bool.not (I64.lt (I64.sub (len s) n) i)) (String.beq (String.slice s i n) lit)

/// Skip JSON whitespace (space, tab, LF, CR) from `i`.
#[partial]
def skip_ws (s : String) (i : I64) : I64 :=
    if is_ws_at s i then skip_ws s (I64.add i 1i64) else i

// ─── numbers ────────────────────────────────────────────────────────────
//
// The integer part's value is accumulated as it is scanned, so no digit run is
// ever copied into a substring. A fraction and an exponent are CONSUMED but do
// not change the value: the old parser assembled `int * 10^fracLen + frac` and
// then scaled by the exponent inside I64, which overflowed on any real float
// and differed from truncation. Truncation is the documented behaviour (see
// this file's header), so the digits are skipped deliberately.

def num_max_digits : I64 := 18i64

def num_digit (mag : I64) (c : I64) : I64 :=
    I64.add (I64.mul mag 10i64) (I64.sub c 48i64)

/// A mantissa: the digits before any '.' and, when there was one, the digits
/// after it, already folded in. `flen` is how many fractional digits there
/// were, which the exponent scale is measured against.
struct Mant {
    mag : I64,
    flen : I64,
    ndig : I64,
}

/// `Mant` is three I64s, so duplicating it is three register moves. Declaring
/// the instance is what lets the affine checker see that rebuilding it from a
/// field (`{ m with mag := ... }`) is fine.
instance Copy Mant {
    def copy (m : Mant) : Pair Mant Mant := Pair.pair m m
}

/// The integer digits, before any '.' or exponent.
#[terminating]
def scan_int_digits (s : String) (i : I64) (m : Mant) : Pair I64 Mant :=
    if Bool.not (is_digit_at s i) then Pair.pair i m
    else if I64.lt m.ndig num_max_digits
    then
        let m2 : Mant := { m with mag := num_digit m.mag (at s i), ndig := I64.add m.ndig 1i64 } in
        scan_int_digits s (I64.add i 1i64) m2
    else scan_int_digits s (I64.add i 1i64) m

/// The fractional digits, folded into `mag` as `int * 10^flen + frac`.
#[terminating]
def scan_frac_digits (s : String) (i : I64) (m : Mant) : Pair I64 Mant :=
    if is_digit_at s i
    then
        let m2 : Mant := { m with mag := num_digit m.mag (at s i), flen := I64.add m.flen 1i64 } in
        scan_frac_digits s (I64.add i 1i64) m2
    else Pair.pair i m

/// The mantissa from `i` (not past a leading '-'): integer digits, then an
/// optional '.' and its digits.
def scan_mantissa (s : String) (i : I64) : Pair I64 Mant :=
    let m0 : Mant := { mag := 0i64, flen := 0i64, ndig := 0i64 } in
    match scan_int_digits s i m0 {
        Pair.pair j m1 => mantissa_frac s j m1,
    }

/// Past the integer digits: a '.' starts the fraction.
def mantissa_frac (s : String) (j : I64) (m1 : Mant) : Pair I64 Mant :=
    if I64.beq (at s j) 46i64 then scan_frac_digits s (I64.add j 1i64) m1
    else Pair.pair j m1

/// The exponent's digits as a value.
#[terminating]
def scan_exp_digits (s : String) (i : I64) (acc : I64) : Pair I64 I64 :=
    if is_digit_at s i
    then scan_exp_digits s (I64.add i 1i64) (I64.add (I64.mul acc 10i64) (I64.sub (at s i) 48i64))
    else Pair.pair i acc

/// The exponent at `i` (just past the mantissa): how far to move the decimal
/// point. 0 when there is none, which is also the no-exponent case.
def scan_exponent (s : String) (i : I64) : Pair I64 I64 :=
    let c : I64 := at s i in
    if Bool.or (I64.beq c 101i64) (I64.beq c 69i64) then
        let j : I64 := I64.add i 1i64 in
        let sc : I64 := at s j in
        let neg : Bool := I64.beq sc 45i64 in
        let start : I64 := if Bool.or (I64.beq sc 43i64) (I64.beq sc 45i64) then I64.add j 1i64 else j in
        match scan_exp_digits s start 0i64 {
            Pair.pair end n => Pair.pair end (if neg then I64.neg n else n),
        }
    else Pair.pair i 0i64

/// `10^n`; 0 past what an I64 holds (a scale that large has no integer
/// meaning, and the old `pow10` wrapped to 0 there too).
#[terminating]
def pow10 (n : I64) : I64 :=
    if I64.lt n 1i64 then 1i64
    else if I64.gt n 18i64 then 0i64
    else I64.mul 10i64 (pow10 (I64.sub n 1i64))

/// Scan a number literal from `i` (not past a leading '-').
///
/// ## Integers stay INTEGERS; fractions and exponents keep their VALUE
///
/// A literal with neither a fraction nor an exponent takes the exact integer
/// route (`Json.Number.int`, the accumulated magnitude scaled by `pow10`), so
/// `9007199254740993` still parses exactly -- the double route would round it
/// to 2^53.
///
/// A literal WITH either becomes `Json.Number.float`, parsed by `strtod` over
/// the literal's own text. The header's claim that "there is no `String -> F64`
/// in the language" is not right: `F64.bits_of_string` returns the value's
/// IEEE-754 bit pattern and `F64.of_bits` turns a pattern back into the `F64`,
/// so the two chained ARE the conversion. Truncating instead is not a harmless
/// display convenience -- `{"norm_eps": 1e-05}` became the integer ZERO, so a
/// model config either rejected a good file or silently normalized with a zero
/// epsilon.
def scan_number (s : String) (i : I64) : Pair I64 Json.Number :=
    let neg : Bool := I64.beq (at s i) 45i64 in
    let start : I64 := if neg then I64.add i 1i64 else i in
    match scan_mantissa s start {
        Pair.pair j m => number_scaled s i start j neg m,
    }

/// The exponent, then the value: an integer when the literal is a plain digit
/// run, a `float` otherwise.
def number_scaled (s : String) (lit_start : I64) (start : I64) (j : I64)
    (neg : Bool) (m : Mant) : Pair I64 Json.Number :=
    match scan_exponent s j {
        // A `Pair` binder carries no written type, so `k` read twice (as the
        // end index and in the integer test) looks like a use-twice to the
        // affine checker. Re-bind with an annotation.
        Pair.pair k_raw exp =>
            let k : I64 := k_raw in
            Pair.pair k (number_of s lit_start start j k neg m exp),
    }

/// The literal is a plain integer when it has no fraction digits and no
/// exponent part; only then is the exact path taken.
def number_of (s : String) (lit_start : I64) (start : I64) (j : I64) (k : I64)
    (neg : Bool) (m : Mant) (exp : I64) : Json.Number :=
    if Bool.and (I64.beq m.flen 0i64) (I64.beq k j)
    then Json.Number.int (number_value neg m exp)
    else Json.Number.float (F64.of_bits (F64.bits_of_string (literal_text s lit_start k)))

/// The literal's own bytes, `[-]digits[.digits][e[+-]digits]`, which is exactly
/// what `strtod` reads -- so the exponent and sign need no separate handling.
def literal_text (s : String) (from : I64) (to_ : I64) : String :=
    String.slice s from (I64.sub to_ from)

/// `int.frac * 10^(exp - flen)`, truncated. Used only for the INTEGER path,
/// where it is exact.
def number_value (neg : Bool) (m : Mant) (exp : I64) : I64 :=
    let scale : I64 := I64.sub exp m.flen in
    let v : I64 := if I64.lt scale 0i64
        then I64.div m.mag (pow10 (I64.neg scale))
        else I64.mul m.mag (pow10 scale) in
    if neg then I64.neg v else v

// ─── strings ────────────────────────────────────────────────────────────

/// A UTF-8 continuation byte (0b10xxxxxx).
def is_cont (c : I64) : Bool :=
    Bool.and (Bool.not (I64.lt c 0i64)) (I64.beq (I64.and c 192i64) 128i64)

/// How many bytes the character starting at `i` occupies, clamped to what is
/// actually there: `got` starts at 1, because the LEAD byte is already the
/// character's first byte. Counting from 0 here was a real bug -- a lead byte
/// is never a continuation byte, so every ASCII character measured zero bytes
/// and the string scanner refused to advance.
#[terminating]
def seq_len (s : String) (i : I64) (need : I64) (got : I64) : I64 :=
    if Bool.not (I64.lt got need) then got
    else if is_cont (at s (I64.add i got)) then seq_len s i need (I64.add got 1i64)
    else got

/// The byte length a lead byte announces.
def utf8_len (c : I64) : I64 :=
    if I64.lt c 128i64 then 1i64
    else if I64.beq (I64.and c 224i64) 192i64 then 2i64
    else if I64.beq (I64.and c 240i64) 224i64 then 3i64
    else 4i64

pub def Parser.char_width (s : String) : I64 := char_len s 0i64

/// How many bytes the character at `i` takes. A multi-byte character is read
/// WHOLE: stepping one byte into it produced an empty piece and a remainder
/// that read as end-of-input (the old `parse_string_char` records that bug --
/// every em dash and curly quote in the corpus failed to parse).
def char_len (s : String) (i : I64) : I64 :=
    let c : I64 := at s i in
    if I64.lt c 0i64 then 0i64 else seq_len s i (utf8_len c) 1i64

/// One hex digit's value, or -1.
def hex_nibble (c : I64) : I64 :=
    if Bool.and (Bool.not (I64.lt c 48i64)) (Bool.not (I64.gt c 57i64)) then I64.sub c 48i64
    else if Bool.and (Bool.not (I64.lt c 97i64)) (Bool.not (I64.gt c 102i64)) then I64.sub c 87i64
    else if Bool.and (Bool.not (I64.lt c 65i64)) (Bool.not (I64.gt c 70i64)) then I64.sub c 55i64
    else 0i64 - 1i64

#[terminating]
def hex4_go (s : String) (i : I64) (k : I64) (acc : I64) : I64 :=
    if Bool.not (I64.lt k 4i64) then acc
    else
        let n : I64 := hex_nibble (at s (I64.add i k)) in
        if I64.lt n 0i64 then 0i64 - 1i64
        else hex4_go s i (I64.add k 1i64) (I64.add (I64.mul acc 16i64) n)

/// A code point as its UTF-8 bytes. A surrogate half becomes U+FFFD: combining
/// a `\uD83D\uDE00` pair is not implemented (unchanged from the old parser).
def utf8_of_codepoint (cp : I64) : String :=
    let bad : Bool := Bool.and (Bool.not (I64.lt cp 55296i64)) (Bool.not (I64.gt cp 57343i64)) in
    let c : I64 := if bad then 65533i64 else cp in
    if I64.lt c 128i64
    then String.from_list [U32.to_u8 (I64.to_u32 c)]
    else if I64.lt c 2048i64
    then String.from_list [
        U32.to_u8 (I64.to_u32 (I64.add 192i64 (I64.div c 64i64))),
        U32.to_u8 (I64.to_u32 (I64.add 128i64 (I64.sub c (I64.mul 64i64 (I64.div c 64i64))))),
    ]
    else String.from_list [
        U32.to_u8 (I64.to_u32 (I64.add 224i64 (I64.div c 4096i64))),
        U32.to_u8 (I64.to_u32 (I64.add 128i64 (I64.sub (I64.div c 64i64) (I64.mul 64i64 (I64.div c 4096i64))))),
        U32.to_u8 (I64.to_u32 (I64.add 128i64 (I64.sub c (I64.mul 64i64 (I64.div c 64i64))))),
    ]

/// A named escape's replacement, or "" when the byte is not one.
def named_escape (c : I64) : String :=
    if I64.beq c 34i64 then "\""
    else if I64.beq c 92i64 then "\\"
    else if I64.beq c 47i64 then "/"
    else if I64.beq c 98i64 then "\b"
    else if I64.beq c 102i64 then "\f"
    else if I64.beq c 110i64 then "\n"
    else if I64.beq c 114i64 then "\r"
    else if I64.beq c 116i64 then "\t"
    else ""

/// The escape at `i` (past the backslash): the replacement text and the offset
/// after it, or an error.
def scan_escape (s : String) (i : I64) : Result Json.ParseError (Pair String I64) :=
    let c : I64 := at s i in
    if I64.lt c 0i64 then Result.err (expect_err "an escape character after \\" "end of input")
    else if I64.beq c 117i64 then
        let cp : I64 := hex4_go s (I64.add i 1i64) 0i64 0i64 in
        if I64.lt cp 0i64
        then Result.err (expect_err "4 hex digits after \\u" (found_text s (I64.add i 1i64)))
        else Result.ok (Pair.pair (utf8_of_codepoint cp) (I64.add i 5i64))
    else
        let out : String := named_escape c in
        if String.is_empty out
        then Result.err (expect_err "a valid escape after \\" (found_text s i))
        else Result.ok (Pair.pair out (I64.add i 1i64))

/// The body of a string, from just past the opening quote to just past the
/// closing one. `start` is where the current unescaped run began; pieces
/// accumulate in reverse and are joined ONCE, because a `String.concat` per
/// character is quadratic and this string is a whole source file whenever an
/// LSP `didOpen` echoes it back.
#[terminating]
def scan_string_go (s : String) (i : I64) (start : I64) (acc : List String)
    : Result Json.ParseError (Pair String I64) :=
    let c : I64 := at s i in
    if I64.lt c 0i64 then Result.err (expect_err "a closing quote" "end of input")
    else if I64.beq c 34i64 then
        let run : String := String.slice s start (I64.sub i start) in
        Result.ok (Pair.pair (String.concat_list (List.reverse (List.cons run acc))) (I64.add i 1i64))
    else if I64.beq c 92i64 then
        let run : String := String.slice s start (I64.sub i start) in
        match scan_escape s (I64.add i 1i64) {
            Result.err e => Result.err e,
            Result.ok pr => match pr {
                Pair.pair piece next => scan_string_continue s next piece run acc,
            },
        }
    else
        let n : I64 := char_len s i in
        // `n < 1` cannot happen (there is a byte here), but a zero step would
        // loop forever if it did.
        if I64.lt n 1i64
        then Result.err (expect_err "a string character" (found_text s i))
        else scan_string_go s (I64.add i n) start acc

/// The escape's end offset is used as both the next scan position and the
/// start of the new unescaped run. Passing it once and rebinding it as an
/// annotated local keeps every use a single use (see THE AFFINE IDIOM).
#[terminating]
def scan_string_continue (s : String) (next : I64) (piece : String) (run : String)
    (acc : List String) : Result Json.ParseError (Pair String I64) :=
    scan_string_go s next next (List.cons piece (List.cons run acc))

// ─── the parser ─────────────────────────────────────────────────────────
//
// Every function returns the END OFFSET and the value, or an error. There is no
// remainder to re-scan, which is what makes it single pass.

def parse_literal (s : String) (i : I64) (lit : String) (v : Json) : Result Json.ParseError (Pair Json I64) :=
    if has_at s i lit
    then Result.ok (Pair.pair v (I64.add i (String.length lit)))
    else Result.err (expect_err lit (found_text s i))

/// An array at `i` (past the `[`).
#[partial]
def parse_array_at (s : String) (i : I64) : Result Json.ParseError (Pair Json I64) :=
    let j : I64 := skip_ws s i in
    if I64.lt (at s j) 0i64 then Result.err (expect_err "a closing ]" "end of input")
    else if I64.beq (at s j) 93i64 then Result.ok (Pair.pair (Json.array List.empty) (I64.add j 1i64))
    else parse_array_elems s j List.empty

#[terminating]
def parse_array_elems (s : String) (i : I64) (acc : List Json) : Result Json.ParseError (Pair Json I64) :=
    match parse_value_at s i {
        Result.err e => Result.err e,
        Result.ok pr => match pr {
            Pair.pair v next =>
                let j : I64 := skip_ws s next in
                let acc2 : List Json := List.cons v acc in
                if I64.lt (at s j) 0i64 then Result.err (expect_err "a closing ]" "end of input")
                else if I64.beq (at s j) 44i64 then parse_array_elems s (skip_ws s (I64.add j 1i64)) acc2
                else if I64.beq (at s j) 93i64 then
                    Result.ok (Pair.pair (Json.array (List.reverse acc2)) (I64.add j 1i64))
                else Result.err (expect_err ", or ]" (found_text s j)),
        },
    }

/// An object at `i` (past the `{`).
#[partial]
def parse_object_at (s : String) (i : I64) : Result Json.ParseError (Pair Json I64) :=
    let j : I64 := skip_ws s i in
    if I64.lt (at s j) 0i64 then Result.err (expect_err "a closing }" "end of input")
    else if I64.beq (at s j) 125i64 then Result.ok (Pair.pair (Json.object BTreeMap.empty) (I64.add j 1i64))
    else parse_object_members s j BTreeMap.empty

/// The value of a member whose key has just been read; `i` is past the colon.
/// Not `#[terminating]`: the recursive call is in `object_after_value`, and the
/// cycle is justified by the offset strictly advancing.
#[partial]
def object_value (s : String) (key : String) (i : I64) (acc : BTreeMap String Json)
    : Result Json.ParseError (Pair Json I64) :=
    match parse_value_at s i {
        Result.err e => Result.err e,
        Result.ok pr => match pr {
            Pair.pair v next => object_after_value s key v (skip_ws s next) acc,
        },
    }

#[partial]
def parse_object_members (s : String) (i : I64) (acc : BTreeMap String Json) : Result Json.ParseError (Pair Json I64) :=
    if I64.lt (at s i) 0i64 then Result.err (expect_err "a string key" "end of input")
    else if Bool.not (I64.beq (at s i) 34i64) then Result.err (expect_err "a string key" (found_text s i))
    else
        match scan_string_go s (I64.add i 1i64) (I64.add i 1i64) List.empty {
            Result.err e => Result.err e,
            Result.ok kpr => match kpr {
                Pair.pair key after_key =>
                    let j : I64 := skip_ws s after_key in
                    if I64.lt (at s j) 0i64 then Result.err (expect_err "a colon" "end of input")
                    else if Bool.not (I64.beq (at s j) 58i64) then Result.err (expect_err "a colon" (found_text s j))
                    else object_value s key (skip_ws s (I64.add j 1i64)) acc,
            },
        }

#[partial]
def object_after_value (s : String) (key : String) (v : Json) (j : I64)
    (acc : BTreeMap String Json) : Result Json.ParseError (Pair Json I64) :=
    let acc2 : BTreeMap String Json := Map.insert key v acc in
    if I64.lt (at s j) 0i64 then Result.err (expect_err "a closing }" "end of input")
    else if I64.beq (at s j) 44i64 then parse_object_members s (skip_ws s (I64.add j 1i64)) acc2
    else if I64.beq (at s j) 125i64 then Result.ok (Pair.pair (Json.object acc2) (I64.add j 1i64))
    else Result.err (expect_err ", or }" (found_text s j))

/// A value at `i` (which is already past leading whitespace). Dispatch is on
/// the first byte, so no parser is ever attempted on input it cannot match.
#[partial]
def parse_value_at (s : String) (i : I64) : Result Json.ParseError (Pair Json I64) :=
    let c : I64 := at s i in
    if I64.lt c 0i64 then Result.err (expect_err "a JSON value" "end of input")
    else if I64.beq c 123i64 then parse_object_at s (I64.add i 1i64)
    else if I64.beq c 91i64 then parse_array_at s (I64.add i 1i64)
    else if I64.beq c 34i64 then
        match scan_string_go s (I64.add i 1i64) (I64.add i 1i64) List.empty {
            Result.err e => Result.err e,
            Result.ok pr => match pr {
                Pair.pair text next => Result.ok (Pair.pair (Json.str text) next),
            },
        }
    else if I64.beq c 116i64 then parse_literal s i "true" (Json.bool true)
    else if I64.beq c 102i64 then parse_literal s i "false" (Json.bool false)
    else if I64.beq c 110i64 then parse_literal s i "null" Json.null
    else if Bool.or (I64.beq c 45i64) (is_digit_at s i) then
        match scan_number s i {
            Pair.pair next n => Result.ok (Pair.pair (Json.num n) next),
        }
    else Result.err (expect_err "a JSON value" (found_text s i))

// ─── the entry point ────────────────────────────────────────────────────

/// A whole document: leading whitespace, one value, trailing whitespace, then
/// the end of the input.
pub def Parser.parse (s : String) : Result Json.ParseError Json :=
    match parse_value_at s (skip_ws s 0i64) {
        Result.err e => Result.err e,
        Result.ok pr => match pr {
            Pair.pair v next =>
                let j : I64 := skip_ws s next in
                if I64.lt j (len s)
                then Result.err (Json.ParseError.generic "unexpected trailing input")
                else Result.ok v,
        },
    }
