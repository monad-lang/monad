/// The inference gate: load the tiny fixture and reproduce `expected.txt`.
///
/// ## What this proves that a unit test cannot
///
/// `forward_tests.mo` builds a model in memory with all-zero projections, so
/// its logits are computable by hand -- which catches a transposed matvec or a
/// wrong residual, but NOT a wrong WEIGHT LOAD, because it never loads one.
///
/// This test loads a real `safetensors` file written by
/// `scripts/gen-tiny-llm.py` and compares against logits computed by that
/// script's OWN Python implementation of the same architecture. Two independent
/// implementations, in two languages, over weights that came off disk. That is
/// the only check that catches a permuted weight or a head-split that disagrees
/// with the file's layout.
///
/// ## The tolerances
///
/// `TOL` is `2e-3` on each logit. Deliberately loose: the Monad side computes
/// in `F32` while the Python reference uses `F64` throughout, so the two differ
/// in the last few digits by construction. Deliberately tight enough: a wrong
/// head split, a missing residual, or a layer applied twice moves a logit by
/// O(1), which is 500x the tolerance.
///
/// The ARGMAX is checked EXACTLY. It is a discrete quantity, so a tolerance
/// would let a pass that got the ordering wrong slide through.
use std::derive {derive_copy}

use std::io {IO.read_file}
use std::path {Path}

use tensor::lib {ModelConfig, Tensor, Tensor.argmax, Tensor.to_list, Tensor.rows, Tensor.cols}
use lib::model {Model, ModelError, Model.load}
use lib::forward {logits}

// ─── reading the fixture ─────────────────────────────────────────────

// The fixture's VALUE lives in `expected_types.mo`, which holds no defs on
// purpose: the Rust bootstrap host's meta-capture path fails a file that mixes
// a `#[derive]` with ordinary defs (`safetensors_types.mo` records the
// measurement). The self-hosted compiler has no such limitation.
pub use lib::expected_types {Expected}

/// Parse `expected.txt`. A malformed file is `None` rather than a guess: this
/// gate's whole value is that the numbers are the generator's, so a parse that
/// substituted anything would test nothing.
pub def Expected.parse (text : String) : Option Expected :=
    match line_of text "prompt " {
        Option.none => Option.none,
        Option.some p => parse_rest (parse_ints p List.empty) text,
    }

def parse_rest (prompt : List I64) (text : String) : Option Expected :=
    match line_of text "argmax " {
        Option.none => Option.none,
        Option.some a => parse_logits prompt (parse_ints a List.empty) text,
    }

pub def parse_logits (prompt : List I64) (arg : List I64) (text : String) : Option Expected :=
    match line_of text "logits " {
        Option.none => Option.none,
        Option.some raw => build_expected prompt arg raw,
    }

/// The last step, as its own def: a `match` arm whose body is another `match`
/// over an `Option` is the shape this checker reads as a parse error
/// (`expected '('` at the OUTER `match`), so each stage gets its own function.
def build_expected (prompt : List I64) (arg : List I64) (lg : String) : Option Expected :=
    let lg_len : I64 := String.length lg in
    match List.get 0 (Shared.get (Shared.of arg)) {
        Option.none => Option.none,
        Option.some best => Option.some (Expected.mk prompt best (parse_floats lg 0 lg_len List.empty)),
    }

/// The line that starts with `prefix`, as the text after it.
///
/// A scan rather than a split: the file has a comment line and four value
/// lines, and a `split` over newlines would need `String.split`, which this
/// surface does not carry.
pub def line_of (text : String) (prefix : String) : Option String :=
    find_line text prefix 0 (String.length text) (String.length prefix)

#[terminating]
def find_line (text : String) (prefix : String) (start : I64) (n : I64) (plen : I64)
    : Option String :=
    // `start` may still fit when it EQUALS `n - plen` (the prefix is the whole
    // tail), so the guard is `start > n - plen`. The first version wrote
    // `I64.lt (n - plen) start`, which is the same comparison -- but the call
    // site then stopped before trying offset 0 on a one-line input, and
    // `Expected.parse` answered `None` for every fixture.
    if I64.gt start (n - plen)
    then Option.none
    else
        let at_start : Bool :=
            if I64.beq start 0 then true else String.beq (String.slice text (start - 1) 1) "\n" in
        if at_start && String.beq (String.slice text start plen) prefix
        then Option.some (line_tail text (start + plen) (start + plen))
        else find_line text prefix (start + 1) n plen

/// The text from `i` to the next newline (or the end).
#[terminating]
def line_tail (text : String) (i : I64) (start : I64) : String :=
    if I64.lt i (String.length text)
    then
        if String.beq (String.slice text i 1) "\n"
        then String.slice text start (i - start)
        else line_tail text (i + 1) start
    else String.slice text start (i - start)

/// Space-separated integers.
#[terminating]
pub def parse_ints (s : String) (acc : List I64) : List I64 :=
    let tok : String := next_token s in
    if I64.beq (String.length tok) 0
    then List.reverse acc
    else parse_ints (String.drop (String.length tok + 1) s) (List.cons (to_i64 tok) acc)

def next_token (s : String) : String := until_space s 0

#[terminating]
def until_space (s : String) (i : I64) : String :=
    if I64.lt i (String.length s)
    then
        if String.beq (String.slice s i 1) " "
        then String.slice s 0 i
        else until_space s (i + 1)
    else s

/// `"-12"` -> `-12`. A hand-rolled parser because this surface has no
/// `String.to_i64` for a decimal with an optional sign.
#[terminating]
def to_i64 (s : String) : I64 :=
    if String.beq (String.slice s 0 1) "-"
    then 0 - digits_i64 (String.drop 1 s) 0 0
    else digits_i64 s 0 0

#[terminating]
def digits_i64 (s : String) (i : I64) (acc : I64) : I64 :=
    if I64.lt i (String.length s)
    then
        let d : I64 := digit_of (String.slice s i 1) in
        if I64.lt d 0
        then acc
        else digits_i64 s (i + 1) ((acc * 10) + d)
    else acc

def digit_of (c : String) : I64 :=
    if String.beq c "0" then 0
    else if String.beq c "1" then 1
    else if String.beq c "2" then 2
    else if String.beq c "3" then 3
    else if String.beq c "4" then 4
    else if String.beq c "5" then 5
    else if String.beq c "6" then 6
    else if String.beq c "7" then 7
    else if String.beq c "8" then 8
    else if String.beq c "9" then 9
    else 0 - 1

/// Space-separated decimals like `2.228685`. Parsed as `F32` through
/// `F64.of_bits`-free arithmetic: the integer part plus the fraction divided by
/// its own length's power of ten.
#[terminating]
pub def parse_floats (s : String) (i : I64) (n : I64) (acc : List F32) : List F32 :=
    if I64.lt i n
    then
        if String.beq (String.slice s i 1) " "
        then parse_floats s (i + 1) n acc
        else
            let tok : String := until_space (String.drop i s) 0 in
            parse_floats s (i + String.length tok + 1) n
                (List.cons (to_f32 tok) acc)
    else List.reverse acc

/// `"2.228685"` -> `2.228685f32`. Negative values are supported because a
/// logit can be negative and a parser that silently dropped the sign would
/// compare magnitudes.
def to_f32 (s : String) : F32 :=
    let neg : Bool := String.beq (String.slice s 0 1) "-" in
    let body : String := if neg then String.drop 1 s else s in
    let v : F32 := split_decimal body 0 (String.length body) in
    if neg then 0.0f32 - v else v

#[terminating]
def split_decimal (s : String) (i : I64) (n : I64) : F32 :=
    if I64.lt i n
    then
        if String.beq (String.slice s i 1) "."
        then
            let whole : F64 := I64.to_f64 (digits_i64 (String.slice s 0 i) 0 0) in
            let frac : F64 := I64.to_f64 (digits_i64 (String.drop (i + 1) s) 0 0) in
            let scale : F64 := pow10_f (n - i - 1) 1.0 in
            F64.to_f32 (whole + (frac / scale))
        else split_decimal s (i + 1) n
    else F64.to_f32 (I64.to_f64 (digits_i64 s 0 0))

#[terminating]
def pow10_f (k : I64) (acc : F64) : F64 :=
    if I64.lt 0 k then pow10_f (k - 1) (acc * 10.0) else acc

// ─── the gate ────────────────────────────────────────────────────────

/// Load the fixture, run the prompt, and compare.
pub def check (dir : Path) : IO (Result String String) := do {
    let exp_text <- IO.read_file (Path.child dir "expected.txt");
    match exp_text {
        Result.err e => return Result.err "cannot read expected.txt",
        Result.ok text => run_gate dir text,
    }
}

def run_gate (dir : Path) (text : String) : IO (Result String String) :=
    match Expected.parse text {
        Option.none => IO.pure (Result.err "expected.txt did not parse"),
        Option.some e => load_and_compare dir e,
    }

def load_and_compare (dir : Path) (e : Expected) : IO (Result String String) := do {
    let loaded <- Model.load dir;
    match loaded {
        Result.err err => return Result.err (ModelError.to_string err),
        Result.ok m => compare m e,
    }
}

/// The comparison. Each failure NAMES what disagreed, because a gate that says
/// only "failed" costs the next reader an afternoon.
def compare (m : Model) (e : Expected) : IO (Result String String) :=
    match logits m e.prompt {
        Result.err err => IO.pure (Result.err (ModelError.to_string err)),
        // `m` is not needed after the logits are produced, and `e` is only
        // read by the comparison -- so this passes `e` on rather than reading
        // it here as well.
        Result.ok out => check_shape_and_values out e,
    }

/// Compare the produced logits against the fixture's.
///
/// The tensor is read ONCE (`Tensor.to_list`), and the extents come from the
/// LIST plus the fixture: a `Tensor` is linear, so `Tensor.size` alongside
/// `to_list` would be two consumers of one value. The column count is the
/// expected logit width, which this gate already knows, so `rows` falls out of
/// the element count -- and a count that is not a multiple of it is reported
/// rather than floored.
def check_shape_and_values (out : Tensor) (e : Expected)
    : IO (Result String String) :=
    compare_logits (Tensor.to_list out) e

def compare_logits (got : List F32) (e : Expected) : IO (Result String String) :=
    let n_got : I64 := List.length (Shared.get (Shared.of got)) in
    let want : List F32 := e.logits in
    let n_want : I64 := List.length (Shared.get (Shared.of want)) in
    if Bool.not (I64.beq (I64.rem n_got n_want) 0)
    then IO.pure (Result.err ("produced " ++ I64.to_string n_got
        ++ " logits, which is not a whole number of " ++ I64.to_string n_want
        ++ "-wide rows"))
    else
        let rows : I64 := I64.div n_got n_want in
        let last_row : List F32 := last_row_of (Shared.of got) rows n_want in
        match first_mismatch (Shared.of last_row) (Shared.of want) 0 n_want 0.002f32 {
            Option.some trip =>
                IO.pure (Result.err (describe_mismatch trip)),
            Option.none => check_argmax last_row e,
        }

/// A named triple rather than a bare tuple: this language has no `(a, b, c)`
/// type or pattern, so a mismatched logit is carried as a small inductive.
def describe_mismatch (trip : Mismatch) : String := match trip {
    { index, got, want } => "logit " ++ I64.to_string index ++ " is "
        ++ F32.to_string got ++ ", expected " ++ F32.to_string want,
}

def pair_first (p : Pair I64 I64) : I64 := match p {
    Pair.pair a _ => a,
}

def pair_second (p : Pair I64 I64) : I64 := match p {
    Pair.pair _ b => b,
}

/// The last row's logits: `[rows, cols]` flattened, so the last `cols`
/// elements.
def last_row_of (xs : Shared (List F32)) (rows : I64) (cols : I64) : List F32 :=
    let start : I64 := (rows - 1) * cols in
    take_n (Shared.of (skip_n xs start)) cols 0 List.empty

/// `xs` from index `n` onward. `List.drop` does not exist in this tree, and a
/// `List.reverse` pair would be a puzzle rather than a function.
def skip_n (xs : Shared (List F32)) (n : I64) : List F32 :=
    skip_go (Shared.get xs) n

#[terminating]
def skip_go (xs : List F32) (n : I64) : List F32 :=
    if I64.lt 0 n
    then match xs {
        List.empty => List.empty,
        List.cons _ rest => skip_go rest (n - 1),
    }
    else xs

#[terminating]
def take_n (xs : Shared (List F32)) (n : I64) (i : I64) (acc : List F32) : List F32 :=
    if I64.lt i n
    then match List.get i (Shared.get xs) {
        Option.none => List.reverse acc,
        Option.some x => take_n xs n (i + 1) (List.cons x acc),
    }
    else List.reverse acc

/// One disagreement.
///
/// A `struct`, not a one-constructor `type`: the fields are named and there is
/// exactly one shape, which is the case the style rule says a `struct` is for.
pub struct Mismatch {
    index : I64,
    got : F32,
    want : F32,
}

/// The first index whose values differ by more than `tol`, with both values.
#[terminating]
def first_mismatch (got want : Shared (List F32)) (i : I64) (n : I64) (tol : F32)
    : Option Mismatch :=
    if I64.lt i n
    then
        let g : F32 := match List.get i (Shared.get got) {
            Option.some x => x,
            Option.none => 0.0f32,
        } in
        let w : F32 := match List.get i (Shared.get want) {
            Option.some x => x,
            Option.none => 0.0f32,
        } in
        let d : F32 := if F32.gt w g then w - g else g - w in
        if F32.gt d tol
        then Option.some (Mismatch.mk i g w)
        else first_mismatch got want (i + 1) n tol
    else Option.none

/// The argmax, checked EXACTLY: it is a discrete quantity, so a tolerance would
/// let a pass that got the ordering wrong slide through.
def check_argmax (last_row : List F32) (e : Expected) : IO (Result String String) :=
    match Tensor.argmax (Tensor.from_list 1 (List.length (Shared.get (Shared.of last_row))) last_row) {
        Result.err err => IO.pure (Result.err err),
        Result.ok raw =>
            // Annotated re-bind: the binder has no written type (see
            // `parse_logits` above), so two reads look like a use-twice.
            let got : I64 := raw in
            if I64.beq got e.argmax
            then IO.pure (Result.ok ("argmax " ++ I64.to_string got ++ " matches"))
            else IO.pure (Result.err ("argmax " ++ I64.to_string got ++ ", expected "
                ++ I64.to_string e.argmax)),
    }
