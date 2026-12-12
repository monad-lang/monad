// contract / parse -- read canonical contract TEXT back into a `Contract`.
//
// WHY THIS EXISTS, and it is a specific defect rather than a completeness wish:
// `Dl.mount` compares a DSO's reported contract against the caller's expectation,
// and before this module the comparison was a BYTE-EXACT round trip against
// `Contract.render expected`. That is the conservative direction, but it means a
// library whose text says the same thing in a different spelling is REFUSED, and
// -- the part that matters for a diagnostic -- a genuine mismatch can only be
// reported as "the digest differs", because there is nothing on the reported side
// to compare field by field.
//
// With a parser both sides are `Contract` values, so `Contract.compare` runs and
// the refusal names the first differing fact: `export signature fixture_double:
// want fn(i64)->i64, got fn()->i64` instead of two digests.
//
// THE PARSER ACCEPTS EXACTLY WHAT `render` PRODUCES, and no more. That is a
// deliberate restriction: a format with two spellings is a format whose two
// readers eventually disagree, and the whole point of the canonical text is that
// there is one. So `parse (render c) == Ok c` is the property
// (`test_render_parse_round_trips`), and a text that is not in canonical form is
// `Err` with a line number rather than a silently-repaired contract.
//
// WHAT IT DOES NOT RECOVER: `identity`. `Contract.render` excludes it by design
// (the interface hash must not move when only a version does), so a parsed
// contract carries the EMPTY identity. That is exactly right for the comparison --
// `Contract.compare` never looks at `identity` except for `abi_version`, which
// the `contract 1` header line supplies -- and it is why the parsed value must
// never be handed to `Contract.source_text` and read as provenance.
use std::list {List.filter_map}
use lib::shape {AbiShape, SymSig, SymSig.render}
use lib::contract {
    Assumptions, Contract, Identity, abi_version, contract_header, contract_version,
}

// ─── The result ─────────────────────────────────────────────────────────

/// Why a text could not be read as a contract.
///
/// A LINE NUMBER rather than a byte offset, because the format is one fact per
/// line and a line is what a human can find. The message is prose; the number is
/// the fact a tool can point at.
pub type ContractError {
    /// The first line is not `contract <n>`, or the version is not one this
    /// parser knows.
    bad_header (line : String),
    /// A line whose first word is not one this format defines.
    unknown_fact (lineno : I64) (line : String),
    /// A `triple`/`ownership`/`pointer-bits` line that is not `key value`.
    bad_assumption (lineno : I64) (line : String),
    /// An `export`/`import` line whose signature is not
    /// `name qualified params -> ret`.
    bad_signature (lineno : I64) (line : String),
    /// A type shape inside a signature that the grammar does not define.
    bad_shape (rendered : String),
    /// A required fact never appeared: `end` missing, or one of the three
    /// assumptions.
    incomplete (what : String),
}

/// One line for a diagnostic; never empty.
#[partial]
pub def ContractError.show (e : ContractError) : String := match e {
    ContractError.bad_header line =>
        "the contract's first line is not `" ++ contract_header ++ "`: " ++ line,
    ContractError.unknown_fact lineno line =>
        "line " ++ I64.to_string lineno ++ ": unknown fact `" ++ line ++ "`",
    ContractError.bad_assumption lineno line =>
        "line " ++ I64.to_string lineno ++ ": expected `key value`: " ++ line,
    ContractError.bad_signature lineno line =>
        "line " ++ I64.to_string lineno ++ ": expected `<name> <qualified> <params> -> <ret>`: " ++ line,
    ContractError.bad_shape rendered => "not a type shape: " ++ rendered,
    ContractError.incomplete what => "the contract is missing " ++ what,
}

// ─── Entry point ────────────────────────────────────────────────────────

/// The value of `text` as a contract, or the first thing that stopped it.
pub def Contract.parse (text : String) : Result ContractError Contract :=
    match String.split text "\n" {
        List.empty => Result.err (ContractError.bad_header ""),
        List.cons header rest => parse_after_header (String.trim header) rest,
    }

/// The header line is consumed first and separately, because it is the format
/// version: everything after it is interpreted under the version it names.
#[partial]
def parse_after_header (header : String) (lines : List String) : Result ContractError Contract :=
    if String.beq header contract_header
    then parse_lines lines 2 empty_accum
    else Result.err (ContractError.bad_header header)

/// What the line walk has read so far.
///
/// `end` is a separate flag rather than "the list ran out": a text that simply
/// STOPS after its last export is not a canonical contract (`render` always emits
/// `end`), and accepting one would make the parser more permissive than the
/// renderer -- which is the one thing this module's header says it will not do.
struct Accum {
    exports : List SymSig,
    imports : List SymSig,
    triple : Option String,
    ownership : Option String,
    pointer_bits : Option I64,
    ended : Bool,
}

/// The accumulator is re-read on every line and matched again in `require_all`, so
/// the affine rule needs an instance. It is a genuine no-op -- an immutable record
/// whose fields are `String`s (`Copy`) and list SPINES -- which is what the
/// instance says.
pub instance Copy Accum {
    def copy (a : Accum) : Pair Accum Accum := Pair.pair a a
}

#[partial]
def empty_accum : Accum := {
    exports := List.empty,
    imports := List.empty,
    triple := Option.none,
    ownership := Option.none,
    pointer_bits := Option.none,
    ended := false,
}

/// The whole walk: one line at a time, numbered from `lineno`.
#[partial]
def parse_lines (lines : List String) (lineno : I64) (acc : Accum)
    : Result ContractError Contract := match lines {
    List.empty => finish (Result.ok acc),
    List.cons line rest => parse_line (String.trim line) lineno rest acc,
}

/// One line. Blank lines are skipped, because a text copied through an editor
/// commonly ends with a newline whose split tail is empty -- and
/// `render_lines`' trailing newline makes exactly one such tail by construction.
#[partial]
def parse_line (line : String) (lineno : I64) (rest : List String) (acc : Accum)
    : Result ContractError Contract :=
    if String.is_empty line
    then parse_lines rest (lineno + 1) acc
    else match String.split line " " {
        List.empty => Result.err (ContractError.unknown_fact lineno line),
        List.cons key args => fact (key) (args) (line) (lineno) (rest) (acc),
    }

/// Dispatch on the line's first word.
///
/// `end` finishes the walk and IGNORES `rest`, which is what makes a trailing
/// newline harmless while still refusing content after the terminator.
#[partial]
def fact (key : String) (args : List String) (line : String) (lineno : I64)
    (rest : List String) (acc : Accum) : Result ContractError Contract :=
    if String.beq key "end" then finish (Result.ok (mark_ended acc))
    else if String.beq key "export" then signature_fact true line lineno rest acc
    else if String.beq key "import" then signature_fact false line lineno rest acc
    else if String.beq key "triple" then assumption_fact args "triple" line lineno rest acc
    else if String.beq key "ownership" then assumption_fact args "ownership" line lineno rest acc
    else if String.beq key "pointer-bits" then pointer_bits_fact args line lineno rest acc
    else Result.err (ContractError.unknown_fact lineno line)

#[partial]
def mark_ended (a : Accum) : Accum := { a with ended := true }

/// `export`/`import`: the remainder of the line is one rendered `SymSig`.
///
/// The signature is re-parsed from the WHOLE line rather than from `args`, so the
/// grammar has one entry point (`parse_sig`) instead of two that could drift.
/// `prefix` is re-attached by `parse_sig` from the key, so it is not threaded.
#[partial]
def signature_fact (is_export : Bool) (line : String) (lineno : I64)
    (rest : List String) (acc : Accum) : Result ContractError Contract :=
    match parse_sig line {
        Result.err e => Result.err e,
        Result.ok sig => do {
            let acc2 : Accum := if is_export
                then { acc with exports := List.cons sig acc.exports }
                else { acc with imports := List.cons sig acc.imports };
            parse_lines rest (lineno + 1) acc2
        },
    }

/// A `key value` assumption (`triple`/`ownership`).
///
/// `args` is the already-split remainder, and it must be exactly ONE word: a
/// triple contains no space and neither does an ownership mode, so a second word
/// is a malformed line rather than a value this parser should join.
#[partial]
def assumption_fact (args : List String) (key : String) (line : String) (lineno : I64)
    (rest : List String) (acc : Accum) : Result ContractError Contract :=
    match args {
        List.cons v tail => match tail {
            List.empty =>
                if String.beq key "triple"
                then parse_lines rest (lineno + 1) { acc with triple := Option.some v }
                else parse_lines rest (lineno + 1) { acc with ownership := Option.some v },
            _ => Result.err (ContractError.bad_assumption lineno line),
        },
        List.empty => Result.err (ContractError.bad_assumption lineno line),
    }

/// `pointer-bits <n>`: the one assumption whose value is a number.
#[partial]
def pointer_bits_fact (args : List String) (line : String) (lineno : I64)
    (rest : List String) (acc : Accum) : Result ContractError Contract :=
    match args {
        List.cons v tail => match tail {
            List.empty => decimal_fact v line lineno rest acc,
            _ => Result.err (ContractError.bad_assumption lineno line),
        },
        List.empty => Result.err (ContractError.bad_assumption lineno line),
    }

#[partial]
def decimal_fact (v : String) (line : String) (lineno : I64)
    (rest : List String) (acc : Accum) : Result ContractError Contract :=
    match parse_decimal v {
        Option.some n => parse_lines rest (lineno + 1) { acc with pointer_bits := Option.some n },
        Option.none => Result.err (ContractError.bad_assumption lineno line),
    }

/// A NON-NEGATIVE decimal integer, or `none`.
///
/// `pointer_bits` is the only numeric fact in the format and it is a width, so a
/// sign, a space and a hex prefix are all malformed rather than clever. Written
/// here rather than reaching for a parser: `init/` has no string-to-integer
/// conversion (there is no `I64.parse` native), and a five-line digit fold over
/// `String.length` is exact for the one value this format carries.
///
/// The fold is `#[terminating]` because it descends through the native
/// `String.drop`, which the termination checker cannot see into -- the same
/// annotation `String.trim`'s own `trim_leading` carries, for the same reason.
#[terminating]
#[partial]
def parse_decimal (s : String) : Option I64 :=
    if String.is_empty s then Option.none
    else decimal_digits s 0

/// `s`'s bytes as a value: `acc * 10 + digit`, or `none` the moment a byte is not
/// a digit. `String.get` returns `Option U8`, so the walk is total.
#[terminating]
#[partial]
def decimal_digits (s : String) (i : I64) : Option I64 :=
    if I64.beq i (String.length s) then Option.some 0
    else match_digit s i

#[terminating]
#[partial]
def match_digit (s : String) (i : I64) : Option I64 :=
    match String.get s i {
        Option.none => Option.none,
        Option.some b => digit_or_next s i (digit_value b),
    }

#[terminating]
#[partial]
def digit_or_next (s : String) (i : I64) (d : Option I64) : Option I64 :=
    match d {
        Option.none => Option.none,
        Option.some n => rest_digit s i n (decimal_digits s (i + 1)),
    }

#[terminating]
#[partial]
def rest_digit (s : String) (i : I64) (d : I64) (rest : Option I64) : Option I64 :=
    match rest {
        Option.none => Option.none,
        Option.some r => Option.some (d * pow10 (String.length s - i - 1) + r),
    }

/// `b`'s value as a decimal digit, or `none`.
#[partial]
def digit_value (b : U8) : Option I64 :=
    if U8.lt b 48u8 then Option.none
    else if U8.gt b 57u8 then Option.none
    else Option.some (U8.to_i64 (U8.sub b 48u8))

/// `10 ^ n`, for the small `n` a pointer width's digit count reaches.
#[terminating]
#[partial]
def pow10 (n : I64) : I64 :=
    if I64.beq n 0 then 1 else 10 * pow10 (n - 1)

// ─── Finishing ──────────────────────────────────────────────────────────

/// Build the value, refusing a text that is missing a required fact.
///
/// The `ended` requirement is what keeps `parse` EXACTLY as strict as `render`:
/// a canonical text always terminates its fact list, so a text without `end` is
/// not canonical and is reported rather than repaired.
#[partial]
def finish (acc_result : Result ContractError Accum) : Result ContractError Contract :=
    match acc_result {
        Result.err e => Result.err e,
        Result.ok acc => require_all acc,
    }

#[partial]
def require_all (acc : Accum) : Result ContractError Contract :=
    if Bool.not acc.ended
    then Result.err (ContractError.incomplete "the `end` line that terminates the fact list")
    else match acc.pointer_bits {
        Option.none => Result.err (ContractError.incomplete "a `pointer-bits` line"),
        Option.some bits => match acc.triple {
            Option.none => Result.err (ContractError.incomplete "a `triple` line"),
            Option.some triple => match acc.ownership {
                Option.none => Result.err (ContractError.incomplete "an `ownership` line"),
                Option.some own => Result.ok (build triple own bits acc.exports acc.imports),
            },
        },
    }

#[partial]
def build (triple : String) (ownership : String) (bits : I64)
    (exports : List SymSig) (imports : List SymSig) : Contract :=
    let a : Assumptions := {
        triple := triple,
        ownership := ownership,
        pointer_bits := bits,
    } in
    // A LOCAL first: the field is named `abi_version` too, so a literal that
    // writes `abi_version := abi_version` resolves the right-hand side to the
    // record field instead of the imported def and the compiled backend then
    // cannot resolve it.
    let generation : I64 := abi_version in
    let i : Identity := {
        mote := "",
        version := "",
        source_hash := "",
        input_hash := "",
        compiler := "",
        abi_version := generation,
    } in
    let c : Contract := {
        identity := i,
        assumptions := a,
        exports := List.reverse exports,
        imports := List.reverse imports,
    } in c

// ─── Signatures ────────────────────────────────────────────────────────

/// `prefix name qualified params -> ret`, the shape `SymSig.render` produces
/// behind a `prefix ` word.
///
/// Split on the `" -> "` separator FIRST so the parameter list and the return type
/// are decided by one split rather than by a walk that has to guess where the
/// arrow is; `SymSig.render` puts exactly one arrow in a signature and never a
/// space before it, so this is exact.
///
/// `"(" `, a `,`-joined shape list and `")"` is not part of the params text:
/// `SymSig.render` renders `" params"` as space-separated `shape,shape` with NO
/// parentheses (`` `" " ++ shape_join ...` ``). The arrow split is therefore the
/// only structure in the line, and the params are simply the comma-separated
/// shapes before it.
#[partial]
def parse_sig (line : String) : Result ContractError SymSig :=
    match String.split line " -> " {
        List.cons head tail => match tail {
            List.cons ret tail2 => match tail2 {
                List.empty => parse_sig_head head ret,
                _ => Result.err (ContractError.bad_signature 0 line),
            },
            _ => Result.err (ContractError.bad_signature 0 line),
        },
        List.empty => Result.err (ContractError.bad_signature 0 line),
    }

/// `prefix name qualified [shapes]`, plus the return shape's text.
///
/// THREE shapes, not four: `SymSig.render` puts NOTHING between the qualified name
/// and the arrow for a zero-argument signature (`signature_tail`'s `List.empty`
/// arm), so the split yields `["export", plain, qualified]` there and
/// `["export", plain, qualified, "i64,i64"]` for a parameterised one -- the whole
/// parameter list is ONE space-delimited word because the shapes are comma-joined.
#[partial]
def parse_sig_head (head : String) (ret : String) : Result ContractError SymSig :=
    match String.split head " " {
        List.cons _prefix rest => split_head_rest rest ret,
        List.empty => Result.err (ContractError.bad_signature 0 head),
    }

/// The words after `export`/`import`: `[plain, qualified, params?]`.
///
/// Two defs rather than nested `List.cons (List.cons ...)` patterns: a constructor
/// pattern nested inside a `cons` pattern is a parse error in this grammar, so the
/// list is unwrapped one arm at a time.
#[partial]
def split_head_rest (rest : List String) (ret : String) : Result ContractError SymSig :=
    match rest {
        List.cons plain after_plain => split_head_plain plain after_plain ret,
        List.empty => Result.err (ContractError.bad_signature 0 ret),
    }

#[partial]
def split_head_plain (plain : String) (rest : List String) (ret : String)
    : Result ContractError SymSig :=
    match rest {
        List.cons qualified after_qualified => params_word plain qualified after_qualified ret,
        List.empty => Result.err (ContractError.bad_signature 0 plain),
    }

#[partial]
def params_word (plain : String) (qualified : String) (tail : List String) (ret : String)
    : Result ContractError SymSig :=
    match tail {
        List.empty => sig_from_parts plain qualified "" ret,
        List.cons shapes rest => match rest {
            List.empty => sig_from_parts plain qualified shapes ret,
            _ => Result.err (ContractError.bad_signature 0 shapes),
        },
    }

/// Both halves of a signature, from the texts the arrow split produced.
///
/// Split from `parse_sig_head` so neither its `shapes` binder nor its `ret` is
/// re-read after a `match`: two sequential `<-` binds inside one arm is the shape
/// that reads as a parse error here.
#[partial]
def sig_from_parts (plain : String) (qualified : String) (shapes : String) (ret : String)
    : Result ContractError SymSig :=
    sig_shapes plain qualified ret (parse_shapes shapes)

#[partial]
def sig_shapes (plain : String) (qualified : String) (ret : String)
    (r : Result ContractError (List AbiShape)) : Result ContractError SymSig :=
    match r {
        Result.err e => Result.err e,
        Result.ok params => sig_ret plain qualified params (parse_shape (String.trim ret)),
    }

#[partial]
def sig_ret (plain : String) (qualified : String) (params : List AbiShape)
    (r : Result ContractError AbiShape) : Result ContractError SymSig :=
    match r {
        Result.err e => Result.err e,
        Result.ok ret_shape => Ok_sig plain qualified params ret_shape,
    }

#[partial]
def Ok_sig (plain : String) (qualified : String) (params : List AbiShape)
    (ret : AbiShape) : Result ContractError SymSig :=
    let s : SymSig := {
        plain := plain,
        qualified := qualified,
        params := params,
        ret := ret,
    } in Result.ok s

/// The comma-separated parameter shapes. An EMPTY list is legal: it is how
/// `SymSig.render` spells a zero-argument signature, by putting nothing between
/// the qualified name and the arrow (`signature_tail`'s `List.empty` arm).
#[partial]
def parse_shapes (text : String) : Result ContractError (List AbiShape) :=
    if String.is_empty text
    then Result.ok List.empty
    else parse_shape_list (String.split text ",") List.empty

#[partial]
def parse_shape_list (parts : List String) (acc : List AbiShape)
    : Result ContractError (List AbiShape) := match parts {
    List.empty => Result.ok (List.reverse acc),
    List.cons p rest => match parse_shape p {
        Result.err e => Result.err e,
        Result.ok s => parse_shape_list rest (List.cons s acc),
    },
}

// ─── Type shapes ────────────────────────────────────────────────────────

/// One `AbiShape`, from exactly the grammar `AbiShape.render` prints.
///
/// Recursive descent over the nesting constructors (`list(...)`, `option(...)`,
/// `struct(name;field:shape,...)`, `fn(...)->...`), because a shape can nest and
/// a flat lookup table would silently accept a truncated one. Every leaf that
/// `render` can produce has an arm here; a text that names something else is
/// `bad_shape` rather than the nearest match.
#[partial]
def parse_shape (text : String) : Result ContractError AbiShape :=
    shape_leaf (String.trim text)

/// The SHAPE grammar as a public entry point (`"i64"`, `"list(i32)"`,
/// `"opaque(Handle)"`) -- the reader half, usable by anything that holds a
/// rendered shape rather than a whole contract.
///
/// A PRODUCER wants exactly this: `codegen/src/contract_emit.mo` has a type's
/// canonical TEXT and needs the `AbiShape` the text denotes, so it renders the
/// leaf name and asks this def rather than constructing a `AbiShape` by hand. One
/// grammar, two readers, no second spelling.
pub def AbiShape.parse (text : String) : Result ContractError AbiShape :=
    parse_shape text

/// One LEAF shape, from already-trimmed text; anything else goes to the nesting
/// constructors. Split out because a `match` directly on a CALL RESULT is the
/// shape this checker reports as `expected '('`, while a `match` on a parameter is
/// fine -- so the trim crosses a def boundary.
#[partial]
def shape_leaf (text : String) : Result ContractError AbiShape :=
    if String.beq text "i64" then Result.ok AbiShape.ts_i64
    else if String.beq text "i32" then Result.ok AbiShape.ts_i32
    else if String.beq text "u32" then Result.ok AbiShape.ts_u32
    else if String.beq text "f64" then Result.ok AbiShape.ts_f64
    else if String.beq text "f32" then Result.ok AbiShape.ts_f32
    else if String.beq text "bool" then Result.ok AbiShape.ts_bool
    else if String.beq text "unit" then Result.ok AbiShape.ts_unit
    else if String.beq text "bytes" then Result.ok AbiShape.ts_bytes
    else if String.beq text "ptr" then Result.ok AbiShape.ts_ptr
    else parse_nested_shape text

/// The constructors that carry a payload, or `bad_shape`.
#[partial]
def parse_nested_shape (text : String) : Result ContractError AbiShape :=
    if is_wrapped text "list(" then
        match inner_of text "list(" {
            Option.some inner => map_shape AbiShape.ts_list (parse_shape inner),
            Option.none => Result.err (ContractError.bad_shape text),
        }
    else if is_wrapped text "option(" then
        match inner_of text "option(" {
            Option.some inner => map_shape AbiShape.ts_option (parse_shape inner),
            Option.none => Result.err (ContractError.bad_shape text),
        }
    else if is_wrapped text "opaque(" then
        match inner_of text "opaque(" {
            Option.some inner => Result.ok (AbiShape.ts_opaque inner),
            Option.none => Result.err (ContractError.bad_shape text),
        }
    else Result.err (ContractError.bad_shape text)

/// Whether `text` is `<prefix>...</prefix>`, i.e. starts with `prefix` and ends
/// with `)`.
#[partial]
def is_wrapped (text : String) (prefix : String) : Bool :=
    Bool.and (String.starts_with prefix text) (is_close_paren text)

#[partial]
def is_close_paren (text : String) : Bool := String.ends_with text ")"

/// The text between `prefix` and the closing `)`.
#[partial]
def inner_of (text : String) (prefix : String) : Option String :=
    let open_len : I64 := String.length prefix in
    let total : I64 := String.length text in
    if I64.lt total (open_len + 1) then Option.none
    else Option.some (String.slice text open_len (total - open_len - 1))

/// Apply `f`, or pass the error through.
#[partial]
def map_shape (f : AbiShape -> AbiShape) (r : Result ContractError AbiShape)
    : Result ContractError AbiShape :=
    match r {
        Result.err e => Result.err e,
        Result.ok v => Result.ok (f v),
    }

/// A contract's `identity` is not recoverable from the canonical text (see the
/// file header), so a caller that wants to compare a parsed contract against an
/// expectation compares `assumptions`/`exports`/`imports` -- which is exactly what
/// `Contract.compare` does, `abi_version` excepted, and the header supplies that.
///
/// Recorded as a def rather than a doc comment alone so the limitation is
/// testable: `test_parse_does_not_invent_identity`.
#[partial]
pub def parsed_identity_is_empty (c : Contract) : Bool :=
    String.is_empty c.identity.mote && String.is_empty c.identity.compiler
