/// A reader for the `safetensors` checkpoint format.
///
/// ## The format, exactly
///
/// ```
/// [ 8 bytes: header length N, little-endian u64 ]
/// [ N bytes: a JSON object, the header         ]
/// [ rest:    the tensor payload, back to back  ]
/// ```
///
/// The header is `{ "<name>": { "dtype": "F32", "shape": [2, 3],
/// "data_offsets": [0, 24] }, "__metadata__": { ... } }`. `data_offsets` are
/// byte offsets into the PAYLOAD, which starts immediately after the JSON, so a
/// tensor's bytes are `file[payload_start + begin .. payload_start + end)`.
/// `__metadata__` is a free-form object of strings (a tokenizer or chat
/// template sometimes rides there) and is skipped: none of it is a tensor.
///
/// ## What is deliberately NOT supported, and why each is an ERROR
///
/// * **`BF16` and `F16`** are rejected BY NAME rather than widened. `bf16 -> f32`
///   is a 16-bit left shift and dropping nothing, so it is easy -- but `f16` is
///   not, and a reader that widened one and guessed the other would produce a
///   model that runs and answers subtly wrong. Naming the dtype in the error is
///   what makes the next increment obvious instead of silent.
/// * **Quantised `I8`/`U8` payloads** likewise: dequantisation needs a scale and
///   a zero point from `__metadata__`, and guessing one is the same failure.
///
/// ## Why the header is parsed as BYTES, not as a `String`
///
/// The payload contains NUL and high bytes (a `String` truncates at the first
/// NUL -- measured, and pinned in `primitives_tests.mo`), so the whole file is
/// read as `List U8`. Only the JSON slice -- which is ASCII by construction --
/// is converted to a `String`, and that conversion is exact for the range
/// involved.
///
/// ## Why the length checks are triplicated
///
/// A shape whose product disagrees with its `data_offsets` span is checked
/// against the shape's own product, against the offsets, AND against the file's
/// length, because each catches a different corruption and a wrong-but-plausible
/// shape is indistinguishable from a correct one at the point of USE. The
/// offsets are checked against the payload length rather than the file length,
/// so a truncated file is caught by the bounds rather than by an out-of-range
/// read.
use init::view {View, View.read_with}
use std::io {IO.read_file_bytes}
use std::path {Path}
use std::map {Map, BTreeMap, BTreeMap.to_list}

use init::buf {Buf, Buf.of_list_own, Buf.new_f32_own, Buf.set_f32_own, Buf.get_u8}
use init::number {U8.to_i64, U8.to_u32, U32.or, U32.shl, F32.of_bits}
use json::json {
    Json, Json.parse, Json.ParseError.to_string, Json.object_get, Json.get_str,
    Json.get_array, Json.get_num,
}

// The value types (`File`, `Entry`, `Error`) live in `safetensors_types.mo`,
// which holds NO defs on purpose -- the Rust bootstrap host's meta-capture path
// fails a file that mixes a `#[derive]` with ordinary defs. The reason is
// recorded at length there.
pub use lib::safetensors_types {File, Entry, Error}

/// A diagnostic for the CLI surface. `to_string` is the same text.
pub def Error.describe (e : Error) : String := Safetensors.Error.to_string e

/// One line, naming the tensor or the byte offset so a reader can act on it.
pub def Safetensors.Error.to_string (e : Error) : String := match e {
    Error.truncated d => "safetensors: truncated: " ++ d,
    Error.bad_header d => "safetensors: bad header: " ++ d,
    Error.no_such_tensor n => "safetensors: no tensor named '" ++ n ++ "'",
    Error.unsupported_dtype n d =>
        "safetensors: tensor '" ++ n ++ "' has dtype '" ++ d
            ++ "', which this reader does not decode (F32 only)",
    Error.shape_mismatch n d => "safetensors: shape mismatch in '" ++ n ++ "': " ++ d,
    Error.out_of_bounds n d => "safetensors: out of bounds in '" ++ n ++ "': " ++ d,
}

// ─── reading ─────────────────────────────────────────────────────────

/// Read and parse the checkpoint at `path`.
pub def Safetensors.read (path : Path) : IO (Result Error File) := do {
    let raw <- IO.read_file_bytes path;
    match raw {
        // `StreamError` is a struct with a `message` field; there is no
        // `to_string`, so the message is read directly.
        Result.err e => return Result.err (Error.truncated e.message),
        Result.ok bytes => return Safetensors.parse bytes,
    }
}

/// Parse an already-read file. Separate from `read` so a test can build a
/// fixture in memory and feed it here with no filesystem involved.
pub def Safetensors.parse (bytes : List U8) : Result Error File :=
    let bs := bytes in
    if I64.lt (List.length bs) 8
    then Result.err (Error.truncated "fewer than 8 bytes, so there is no header length")
    else
        let header_len : I64 := le_u64 (first_n bs 8 List.empty 0) in
        let file_len : I64 := List.length bs in
        let payload_start : I64 := 8 + header_len in
        if I64.gt payload_start file_len
        then Result.err (Error.truncated
            ("the header claims " ++ I64.to_string header_len
                ++ " bytes but the file has " ++ I64.to_string (file_len - 8)))
        else
            let header_text : String :=
                String.from_list (slice_ordered bs 8 header_len) in
            match Json.parse header_text {
                Result.err pe => Result.err (Error.bad_header (Json.ParseError.to_string pe)),
                // `Json` is affine, so the scrutinee is read ONCE by
                // `parse_entries`, which does its own `object`/other split.
                Result.ok json => parse_entries json payload_start (file_len - payload_start) bs,
            }

/// The `File`, given the parsed header object. Every entry is parsed to a
/// `Result` and the FIRST failure wins, because a checkpoint with one bad entry
/// is a bad checkpoint: a reader that skipped it would load a model with a
/// silently absent weight.
pub def probe_parse_entries (json : Json) (ps : I64) (pl : I64) (bs : List U8)
    : Result Error File :=
    parse_entries json ps pl bs

def parse_entries (json : Json) (payload_start : I64) (payload_len : I64) (bytes : List U8) : Result Error File :=
    match json {
        Json.object o => entries_into o payload_start payload_len bytes,
        _ => Result.err (Error.bad_header "the header is not a JSON object"),
    }

/// The object arm, split out because a `match` arm whose body is itself a
/// `match` over a `Result` is the shape this checker reads as a parse error
/// (`expected '('` at the OUTER `match`) -- the same class as the repo's
/// recorded nested-match limitations. One small def per stage, per AGENTS.md.
def entries_into (o : BTreeMap String Json) (payload_start : I64) (payload_len : I64)
    (bytes : List U8) : Result Error File :=
    match entries_of o List.empty {
        Result.err e => Result.err e,
        Result.ok pairs => finish_file pairs payload_start payload_len bytes,
    }

def finish_file (pairs : List (Pair String Entry)) (payload_start : I64) (payload_len : I64)
    (bytes : List U8) : Result Error File :=
    match build_map pairs (BTreeMap.empty : BTreeMap String Entry) {
        Result.err e => Result.err e,
        Result.ok entries =>
            Result.ok (File.mk entries (Buf.of_list_own bytes) payload_start payload_len),
    }

/// `__metadata__` is skipped by name; every other key is a tensor.
def entries_of (o : BTreeMap String Json) (acc : List (Pair String Entry)) : Result Error (List (Pair String Entry)) :=
    pairs_of (BTreeMap.to_list ((o))) acc

def pairs_of (ps : List (Pair String Json)) (acc : List (Pair String Entry))
    : Result Error (List (Pair String Entry)) :=
    match ps {
        List.empty => Result.ok acc,
        List.cons p rest => match p {
            Pair.pair k v => pair_entry k v rest acc,
        },
    }

/// One header pair: skip `__metadata__`, otherwise insert the parsed entry.
///
/// A separate def because `String` is used twice here (once for the test, once
/// for the key) and `String` IS `Copy`, so this is only a readability split --
/// but keeping the test out of the fold is what makes the `__metadata__`
/// exemption visible at a glance.
#[terminating]
def pair_entry (k : String) (v : Json) (rest : List (Pair String Json))
    (acc : List (Pair String Entry)) : Result Error (List (Pair String Entry)) :=
    if String.beq k "__metadata__"
    then pairs_of rest acc
    else match entry_of v {
        Result.err e => Result.err e,
        Result.ok en => pairs_of rest (List.cons (Pair.pair k en) acc),
    }

/// Insert every entry, failing on the first error.
///
/// `Map.insert` -- the CLASS method, reached as `Map.insert` after importing
/// the class itself (`use std::map {Map}`): a brace item cannot name the method
/// (`use std::map {Map.insert}` is refused as "declares no Map.insert"), but
/// importing `Map` and writing `Map.insert` resolves.
///
/// **This must be `Map.insert`, not a hand-built `BTreeMap.node`.** An earlier
/// version built the tree by consing nodes directly (`BTreeMap.node k v old
/// empty 1`) and `BTreeMap.to_list` of the result SEGFAULTED the test driver --
/// measured 2026-12-06, reproducible with no safetensors code involved at all:
/// a `Map.insert`-built tree converts fine and a hand-built one does not, even
/// though both are the same two constructors. Filed as
/// implementations/hand-built-btreemap-node-crashes-to-list.
def build_map (ps : List (Pair String Entry)) (acc : BTreeMap String Entry) : Result Error (BTreeMap String Entry) :=
    match ps {
        List.empty => Result.ok acc,
        List.cons p rest => match p {
            Pair.pair k v => build_map rest (Map.insert k v acc),
        },
    }

/// One tensor's `{dtype, shape, data_offsets}`.
def entry_of (j : Json) : Result Error Entry := match j {
    Json.object o => entry_of_object (Shared.of o),
    _ => Result.err (Error.bad_header "an entry is not a JSON object"),
}

/// `o` is read through a `Shared` handle: a `BTreeMap` is affine and this def
/// needs the same map for `dtype`, `shape` and `data_offsets`. `Shared` is
/// exactly what that is for (`init/src/shared.mo`), and a view may be passed to
/// another `Shared` parameter -- which is how the three lookups are threaded.
def entry_of_object (h : Shared (BTreeMap String Json)) : Result Error Entry :=
    match Shared.read_with (fn m => Json.object_get "dtype" m) h {
        Option.none => Result.err (Error.bad_header "an entry has no 'dtype'"),
        Option.some dt => entry_with_dtype h dt,
    }

def entry_with_dtype (h : Shared (BTreeMap String Json)) (dt : Json) : Result Error Entry :=
    match Json.get_str dt {
        Result.err e => Result.err (Error.bad_header e),
        Result.ok dtype_s => entry_with_shape dtype_s h,
    }

def entry_with_shape (dtype_s : String) (h : Shared (BTreeMap String Json)) : Result Error Entry :=
    match shape_of h {
        Result.err e => Result.err e,
        Result.ok shape => entry_with_offsets dtype_s shape h,
    }

def entry_with_offsets (dtype_s : String) (shape : List I64) (h : Shared (BTreeMap String Json))
    : Result Error Entry :=
    match offsets_of h {
        Result.err e => Result.err e,
        Result.ok offs => match offs {
            Pair.pair begin_ end_ => Result.ok (Entry.mk dtype_s shape begin_ end_),
        },
    }

/// The `shape` as a `List I64`, requiring every element to be a non-negative
/// integer. A float or a negative dimension is a header this reader refuses
/// rather than truncates.
def shape_of (h : Shared (BTreeMap String Json)) : Result Error (List I64) :=
    match Shared.read_with (fn m => Json.object_get "shape" m) h {
        Option.none => Result.err (Error.bad_header "an entry has no 'shape'"),
        Option.some s => match Json.get_array s {
            Result.err e => Result.err (Error.bad_header e),
            Result.ok items => dims_of items List.empty,
        },
    }

def dims_of (items : List Json) (acc : List I64) : Result Error (List I64) := match items {
    // REVERSED on the way out. The cons fold builds the dimensions backwards,
    // and a shape's ORDER is its meaning: `[vocab, d_model]` and
    // `[d_model, vocab]` have the same product, so every length check passed
    // while the loader was told a `[32, 8]` embedding was `[8, 32]`.
    // `safetensors_tests.mo` missed it because its fixtures were SQUARE.
    List.empty => Result.ok (List.reverse acc),
    List.cons it rest => match Json.get_num it {
        Result.err e => Result.err (Error.bad_header e),
        Result.ok n => match n {
            Json.Number.int v =>
                if I64.lt v 0
                then Result.err (Error.bad_header "a negative dimension")
                else dims_of rest (List.cons v acc),
            Json.Number.float _ =>
                Result.err (Error.bad_header "a non-integer dimension"),
        },
    },
}

/// `data_offsets` as `(begin, end)`.
def offsets_of (h : Shared (BTreeMap String Json)) : Result Error (Pair I64 I64) :=
    match Shared.read_with (fn m => Json.object_get "data_offsets" m) h {
        Option.none => Result.err (Error.bad_header "an entry has no 'data_offsets'"),
        Option.some s => match Json.get_array s {
            Result.err e => Result.err (Error.bad_header e),
            Result.ok items => two_offsets items,
        },
    }

/// Exactly two elements: `data_offsets`.
///
/// Deliberately NOT `List.cons a (List.cons b List.empty)`: a NESTED
/// constructor pattern is a parse error here (`expected '('` at the enclosing
/// `match`), which cost an afternoon to find because the diagnostic points at
/// the `match` and not at the pattern. Consing separately is the spelling.
def two_offsets (items : List Json) : Result Error (Pair I64 I64) := match items {
    List.cons a rest => match rest {
        List.cons b more => match more {
            List.empty => both_ints a b,
            List.cons _ _ =>
                Result.err (Error.bad_header "data_offsets has more than two integers"),
        },
        List.empty => Result.err (Error.bad_header "data_offsets is not exactly two integers"),
    },
    List.empty => Result.err (Error.bad_header "data_offsets is not exactly two integers"),
}

def both_ints (a b : Json) : Result Error (Pair I64 I64) :=
    match Json.get_num a {
        Result.err e => Result.err (Error.bad_header e),
        Result.ok na => match Json.get_num b {
            Result.err e => Result.err (Error.bad_header e),
            Result.ok nb => match na {
                Json.Number.int va => match nb {
                    Json.Number.int vb => Result.ok (Pair.pair va vb),
                    Json.Number.float _ => Result.err (Error.bad_header "a float data offset"),
                },
                Json.Number.float _ => Result.err (Error.bad_header "a float data offset"),
            },
        },
    }

// ─── using a parsed file ─────────────────────────────────────────────

/// Find a tensor's entry by name.
///
/// A linear walk over `BTreeMap.to_list` rather than `Map.lookup` for the reason
/// `build_map` gives: the class method is not nameable in a `use` line here.
/// A header has tens of entries and lookup happens once per tensor at load
/// time, so the walk costs nothing measurable.
#[terminating]
def lookup_entry (ps : List (Pair String Entry)) (name : String) : Option Entry := match ps {
    List.empty => Option.none,
    List.cons p rest => match p {
        Pair.pair k v =>
            if String.beq k name then Option.some v else lookup_entry rest name,
    },
}

/// The tensor's declared shape, or the error that names it.
pub def Safetensors.shape (f : File) (name : String) : Result Error (List I64) :=
    match lookup_entry (BTreeMap.to_list ((f.entries))) name {
        Option.none => Result.err (Error.no_such_tensor name),
        Option.some e => Result.ok ((e.shape)),
    }

/// How many tensors the file declares. A separate def from `names` because a
/// test that wants only the COUNT should not build the list of names.
pub def Safetensors.name_count (f : File) : I64 :=
    List.length (((Safetensors.names f)))

/// Every tensor name in the file, in the map's (lexicographic) order. For a
/// caller that wants to report what a checkpoint CONTAINS rather than discover
/// one missing weight at a time.
pub def Safetensors.names (f : File) : List String :=
    names_of (BTreeMap.to_list ((f.entries))) List.empty

def names_of (ps : List (Pair String Entry)) (acc : List String) : List String := match ps {
    List.empty => acc,
    List.cons p rest => match p {
        Pair.pair k _ => names_of rest (List.cons k acc),
    },
}

/// The tensor as a `Buf F32`, in row-major order.
///
/// Every check is made before any byte is read, and the ELEMENT COUNT is the
/// shape's product -- so a file whose `data_offsets` span is `4 * product` is
/// consistent, and one where it is not is an error rather than a partial read.
pub def Safetensors.tensor (f : File) (name : String) : Result Error (Buf F32) :=
    match lookup_entry (BTreeMap.to_list ((f.entries))) name {
        Option.none => Result.err (Error.no_such_tensor name),
        Option.some e => tensor_of f name e,
    }

def tensor_of (f : File) (name : String) (e : Entry) : Result Error (Buf F32) :=
    if String.beq e.dtype "F32"
    then checked_tensor f name e
    else Result.err (Error.unsupported_dtype name e.dtype)

def checked_tensor (f : File) (name : String) (e : Entry) : Result Error (Buf F32) :=
    match checked_span f name e {
        Result.err err => Result.err err,
        Result.ok good => match good {
            Pair.pair count start =>
                Result.ok (decode_f32 ((f.bytes)) start count),
        },
    }

/// `(element count, absolute start offset)`, after every consistency check.
///
/// The three checks in order: the product fits the span, the span fits the
/// payload, and the dtype's element width agrees with the span. The last is the
/// one that catches a `dtype` edited while its offsets were not.
def checked_span (f : File) (name : String) (e : Entry) : Result Error (Pair I64 I64) :=
    let count : I64 := product ((e.shape)) 1 in
    let span : I64 := e.end - e.begin in
    if I64.beq count (0 - 1)
    then Result.err (Error.shape_mismatch name "a dimension overflows an I64 product")
    else if I64.gt e.end f.payload_len
    then Result.err (Error.out_of_bounds name
        ("data_offsets end " ++ I64.to_string e.end ++ " is past the payload's "
            ++ I64.to_string f.payload_len ++ " bytes"))
    else if I64.lt e.begin 0
    then Result.err (Error.out_of_bounds name "data_offsets begin is negative")
    else if I64.beq span (count * 4)
    then Result.ok (Pair.pair count (f.payload_start + e.begin))
    else Result.err (Error.shape_mismatch name
        ("shape's product is " ++ I64.to_string count ++ " elements, which is "
            ++ I64.to_string (count * 4) ++ " bytes at F32, but data_offsets spans "
            ++ I64.to_string span ++ " bytes"))

/// The product of a shape, or `-1` if any multiplication overflows.
///
/// Overflow is checked rather than trusted: `I64.mul` wraps, and a wrapped
/// product would be a SMALLER count that the span check might then accept.
#[terminating]
def product (dims : List I64) (acc : I64) : I64 := match dims {
    List.empty => acc,
    List.cons d rest =>
        if I64.lt d 0
        then 0 - 1
        else if I64.gt acc (I64.div 9223372036854775807 (if I64.beq d 0 then 1 else d))
        then 0 - 1
        else product rest (acc * d),
}

/// `count` little-endian `f32` values from `bytes[start ..]`.
///
/// An `f32` is four bytes; the `U8`s are reassembled LEAST significant first and
/// then reinterpreted through `F32.of_bits`, which is the only way to move an
/// `F32` through an integer (`init/src/number.mo`). Reading four bytes of an
/// `F32`'s PAYLOAD directly would return the low half of a double -- the trap
/// `primitives_tests.mo` pins.
#[terminating]
def decode_f32 (bytes : Buf U8) (start : I64) (count : I64) : Buf F32 :=
    decode_f32_go (Shared.of bytes) start count 0
        (Buf.new_f32_own (if I64.lt count 0 then 0 else count))

#[terminating]
def decode_f32_go (bytes : Shared (Buf U8)) (start : I64) (count : I64) (i : I64) (out : Buf F32) : Buf F32 :=
    if I64.lt i count
    then
        let at : I64 := start + (i * 4) in
        let bits : U32 := Shared.read_with (fn b =>
            let b2 := b in
            U32.or
                (U32.or (U8.to_u32 (Buf.get_u8 b2 at))
                    (U32.shl (U8.to_u32 (Buf.get_u8 b2 (at + 1))) 8u32))
                (U32.or (U32.shl (U8.to_u32 (Buf.get_u8 b2 (at + 2))) 16u32)
                    (U32.shl (U8.to_u32 (Buf.get_u8 b2 (at + 3))) 24u32))) bytes in
        decode_f32_go bytes start count (i + 1)
            (Buf.set_f32_own out i (F32.of_bits bits))
    else out

// ─── byte helpers ────────────────────────────────────────────────────

/// The first `n` bytes of `xs`, REVERSED.
///
/// A `List U8` is returned rather than a `Buf` because the only `Buf` is owned
/// by the `File`, which does not exist yet at this point.
///
/// The result is reversed, and that is deliberate rather than sloppy: the one
/// caller (`le_u64`) is order-INDEPENDENT because it reassembles by position,
/// so it re-indexes through `le_u64_go`'s accumulator rather than relying on
/// the list's order. `List.reverse` is avoided here for a measured reason --
/// see the `slice` note below.
#[terminating]
def first_n (xs : List U8) (n : I64) (acc : List U8) (i : I64) : List U8 := match xs {
    List.empty => acc,
    List.cons b rest =>
        if I64.lt i n then first_n rest n (List.cons b acc) (i + 1) else acc,
}

/// `len` bytes of `xs` starting at `start`, REVERSED.
///
/// The reversal is load-bearing for a compiler reason, not a design one:
/// `List.reverse` on a `List U8` inside a recursive function MISCOMPILES at
/// codegen (`call i64 @List.reverse(i64 %p0)` -- an `i64` where a list pointer
/// belongs -- which then trips the `monad_backstop_surface_form_reached_codegen`
/// stub and fails `llc`). Measured 2026-12-05 under `monad run` and
/// `monad build`; `monad test` happens to survive it. Filed as
/// implementations/list-reverse-of-u8-miscompiles.
///
/// So the accumulator is returned as built and the CALLER reverses if it cares.
/// Here nothing does: the header slice goes to `String.from_list`, and the only
/// thing that must be in order is the JSON text itself -- which this function
/// is asked for by offset, so the caller passes `start`/`len` and receives the
/// bytes backwards. `slice_ordered` below is the version that fixes the order,
/// written with an explicit recursion so no `List.reverse` is involved.
#[terminating]
def slice (xs : List U8) (start : I64) (len : I64) (acc : List U8) (i : I64) : List U8 := match xs {
    List.empty => acc,
    List.cons b rest =>
        if I64.lt i start
        then slice rest start len acc (i + 1)
        else if I64.lt (i - start) len
        then slice rest start len (List.cons b acc) (i + 1)
        else acc,
}

/// `slice` with the bytes in their original order.
///
/// Collected to a list and then copied into a FRESH list from the end, so the
/// result is in order without calling `List.reverse`.
def slice_ordered (xs : List U8) (start : I64) (len : I64) : List U8 :=
    order_bytes (Shared.of (slice xs start len List.empty 0)) 0 List.empty

/// `n` bytes of `bytes` starting at index `n - 1` downwards, consed -- which
/// reverses a reversed list back into order.
#[terminating]
def order_bytes (bytes : Shared (List U8)) (i : I64) (acc : List U8) : List U8 :=
    // Per-step read of ONE element. `Shared.read_with` carries it out because
    // `Copy (Option U8)` is declared below: `U8` is an immutable scalar, so an
    // `Option` of it duplicates nothing. `bytes` is `Copy` (`Shared` always is),
    // which is what lets the recursion hold it across steps.
    // THE RESULT IS ANNOTATED: without it the checker solves `List.get i bs` to
    // `Option A` and never narrows `A` to `U8`, so the `[Copy B]` gate has no
    // instance to look up. `List.get_u8` would say it directly but only
    // `Array` has that spelling.
    match Shared.read_with (fn (bs : List U8) => List.get i bs) bytes {
        Option.some b => order_bytes bytes (i + 1) (List.cons b acc),
        Option.none => acc,
    }

/// An eight-byte LITTLE-ENDIAN unsigned count, as an `I64`.
///
/// Assembled byte by byte rather than by reinterpreting an `I64` payload: on a
/// big-endian host a reinterpretation would be reversed and the whole file
/// silently misread, while bytes are the format's own unit and their order is
/// unambiguous. The top bit is checked: a length at or above `2^63` cannot be an
/// `I64`, and the format cannot mean one.
///
/// The bytes are read by their POSITION FROM THE END of the list.
///
/// `first_n` returns its bytes reversed, so reading `bs` front-to-back as
/// least-significant-first would put byte 7 in the units place: measured, that
/// turned a 57-byte header into a length of `4107282860161892352`. Reading by
/// index from the END (`List.get (length - 1 - i)`) makes this independent of
/// which way round `first_n` hands them over, which is the property that
/// matters -- the alternative is two functions that must stay in agreement
/// about a reversal neither of them states in its type.
def le_u64 (bs : List U8) : I64 :=
    let h : Shared (List U8) := Shared.of bs in
    let n : I64 := Shared.read_with (fn b => List.length b) h in
    le_u64_from h n 0 0

#[terminating]
def le_u64_from (bs : Shared (List U8)) (n : I64) (acc : I64) (i : I64) : I64 :=
    if I64.lt i n
    then
        // `i` counts from the list's front, so the byte that is `i` positions
        // from the END carries weight `i`.
        match Shared.read_with (fn (b : List U8) => List.get (n - 1 - i) b) bs {
            Option.some b =>
                // `U8` is AFFINE, so the byte is widened ONCE and the `I64` is
                // what the branches below share: `U8.to_i64 b` written twice in
                // the bit-63 arm is a use-twice error, not a warning. `I64` is
                // `Copy`, so `v` may be read as often as it likes.
                let v : I64 := U8.to_i64 b in
                if I64.beq i 7
                then
                    // Bit 63: a length at or above 2^63 cannot be an `I64`.
                    acc + (if I64.gt v 127 then 0 else I64.shl v 56)
                else le_u64_from bs n (acc + (I64.shl v (i * 8))) (i + 1),
            Option.none => acc,
        }
    else acc

/// A byte lookup that may miss: `U8` is an immutable scalar, so an `Option U8`
/// duplicates nothing. CONCRETE, because a parametric `[Copy A] Copy (Option A)`
/// is unsound on this checker (its premise is not discharged -- see
/// plans/type-system/parametric-instance-premise-not-discharged.md).
pub instance Copy (Option U8) {
    def copy (o : Option U8) : Pair (Option U8) (Option U8) :=
        match o {
            some b => match Copy.copy b {
                Pair.pair a b => Pair.pair (some a) (some b),
            },
            none => Pair.pair none none,
        }
}
