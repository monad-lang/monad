/// Wire-layer tests: real `lean4export` lines, decoded into kernel values.
///
/// ## Why the fixtures are inline, and short
///
/// Each case is a VERBATIM line from the Lean Kernel Arena's own corpus, trimmed
/// to the node under test. Two reasons not to reach for a real export file: a
/// test that reads one depends on the machine having the arena checkout, and an
/// `IO.read_file` of a real export trips
/// `implementations/compiled-read-file-second-chunk` in the compiled backend --
/// which would make this file pass interpreted and fail compiled, the worst kind
/// of divergence.
///
/// ## What these pin
///
/// The three things that are SILENT when wrong:
///
///   1. the `in`/`il` sentinel at index 0 (a name prefix, and `Level.zero`),
///   2. `ie` index 0 being a REAL node rather than a sentinel,
///   3. `mdata` being transparent -- it decodes to the inner expression, not to
///      a metadata node the kernel cannot type.
///
/// Plus the direction that must never be permissive: a reference to an
/// undefined index is an error, never a default.
///
/// `#[test]` defs return `Bool` (see `std/src/process_tests.mo`), so each case
/// is one expression rather than an `IO` block.
use std::list {}
use std::map {BTreeMap}
use json::json {Json}
use lib::wire::lex {parse_line, WireError}
use lib::wire::parse {
    Tables, Tables.empty, decode_name, decode_level, decode_expr, expr_at,
    name_at, level_at, object_of
}
use lib::kernel::level {Level}
use lib::kernel::name {Name, Name.to_string}
use lib::kernel::expr {Expr, Literal, Literal.literal_nat}

/// Decode a single-line fixture into a `Tables`. `Result`-unwrapping that
/// cannot fail: every fixture here is well-formed, so a decode error is a
/// decoder bug, and it surfaces as the test's `false` rather than a trap.
def tables_of (line : String) (idx : I64) (is_expr : Bool) : Option Tables :=
    match parse_line line {
        Result.err _ => Option.none,
        Result.ok j =>
            match object_of "line" j {
                Result.err _ => Option.none,
                Result.ok o => pick_decoder is_expr o idx,
            },
    }

/// The `if` lives in its own def: an `if` whose branches are `match`es is the
/// shape the checker cannot resolve here, so the branch is chosen first and the
/// `match` stays a plain expression.
def pick_decoder (is_expr : Bool) (o : BTreeMap String Json) (idx : I64) : Option Tables :=
    if is_expr
    then decoded_name (decode_expr o Tables.empty idx)
    else decoded_name (decode_name o Tables.empty idx)

def decoded_name (r : Result WireError Tables) : Option Tables :=
    match r {
        Result.ok t => Option.some t,
        Result.err _ => Option.none,
    }

// ─── Lexing ──────────────────────────────────────────────────────────

/// A `meta` header is a JSON object, so it lexes -- the CLI skips it by key,
/// not by refusing to parse it.
#[test]
def lexes_a_meta_line : Bool :=
    match parse_line "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}" {
        Result.ok _ => true,
        Result.err _ => false,
    }

/// A non-object line is not a declaration. Rejecting it is what keeps a
/// truncated or mis-split stream from being read as silence.
#[test]
def rejects_a_non_object_line : Bool :=
    match parse_line "[1,2]" {
        Result.err _ => true,
        Result.ok _ => false,
    }

// ─── Names ───────────────────────────────────────────────────────────

/// `{"in":1,"str":{"pre":0,"str":"FalseTy"}}`: prefix 0 is `anonymous`, so this
/// is the single-component name `FalseTy`.
#[test]
def decodes_a_root_name : Bool :=
    match tables_of "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"FalseTy\"}}" 1i64 false {
        Option.none => false,
        Option.some t =>
            match name_at 1i64 t {
                Result.err _ => false,
                Result.ok n => String.beq (Name.to_string n) "FalseTy",
            },
    }

/// `{"in":19,"num":{"i":0,"pre":18}}` under a defined prefix: the numeric
/// component is `Name.num`, rendered `.0`.
#[test]
def decodes_a_numeric_component : Bool :=
    match tables_of "{\"in\":18,\"str\":{\"pre\":0,\"str\":\"P\"}}" 18i64 false {
        Option.none => false,
        Option.some t1 =>
            match parse_line "{\"in\":19,\"num\":{\"i\":0,\"pre\":18}}" {
                Result.err _ => false,
                Result.ok j =>
                    match object_of "line" j {
                        Result.err _ => false,
                        Result.ok o =>
                            match decode_name o t1 19i64 {
                                Result.err _ => false,
                                Result.ok t2 =>
                                    match name_at 19i64 t2 {
                                        Result.err _ => false,
                                        Result.ok n => String.beq (Name.to_string n) "P.0",
                                    },
                            },
                    },
            },
    }

// ─── Levels ──────────────────────────────────────────────────────────

/// `{"il":2,"succ":0}`: level reference 0 is the ZERO SENTINEL, never defined.
/// Decoding it as a missing entry would decline every export.
#[test]
def decodes_succ_of_zero : Bool :=
    match parse_line "{\"il\":2,\"succ\":0}" {
        Result.err _ => false,
        Result.ok j =>
            match object_of "line" j {
                Result.err _ => false,
                Result.ok o =>
                    match decode_level o Tables.empty 2i64 {
                        Result.err _ => false,
                        Result.ok t =>
                            match level_at 2i64 t {
                                Result.err _ => false,
                                Result.ok l =>
                                    match l {
                                        level_succ level_zero => true,
                                        _ => false,
                                    },
                            },
                    },
            },
    }

// ─── Expressions ─────────────────────────────────────────────────────

/// `{"ie":0,"sort":0}`: expression index 0 is a REAL node. This is the
/// asymmetry with `in`/`il`, and treating it as a sentinel would silently drop
/// the head of every term that starts at 0.
#[test]
def decodes_expr_at_index_zero : Bool :=
    match tables_of "{\"ie\":0,\"sort\":0}" 0i64 true {
        Option.none => false,
        Option.some t =>
            match expr_at 0i64 t {
                Result.err _ => false,
                Result.ok e =>
                    match e {
                        expr_sort level_zero => true,
                        _ => false,
                    },
            },
    }

/// `{"bvar":0,"ie":1}`: the kind key precedes `ie`, and JSON key order carries
/// no meaning, so the decoder must find `ie` wherever it is.
#[test]
def decodes_bvar_with_reordered_keys : Bool :=
    match tables_of "{\"bvar\":0,\"ie\":1}" 1i64 true {
        Option.none => false,
        Option.some t =>
            match expr_at 1i64 t {
                Result.err _ => false,
                Result.ok e =>
                    match e {
                        expr_var i => I64.beq i 0i64,
                        _ => false,
                    },
            },
    }

/// `{"ie":516,"natVal":"8"}`: the numeral is a DECIMAL STRING and is kept
/// verbatim, because `Nat` literals exceed 2^64 and a truncation is a wrong
/// term rather than a slow one.
#[test]
def decodes_nat_val_as_digits : Bool :=
    match tables_of "{\"ie\":516,\"natVal\":\"8\"}" 516i64 true {
        Option.none => false,
        Option.some t =>
            match expr_at 516i64 t {
                Result.err _ => false,
                Result.ok e =>
                    match e {
                        expr_lit l =>
                            match l {
                                literal_nat d => String.beq d "8",
                                literal_str _ => false,
                            },
                        _ => false,
                    },
            },
    }

/// `{"ie":68278,"strVal":""}` -- `lean4export` writes a string literal as a
/// BARE STRING, and this decoder required the nested `{"strVal":{"strVal":...}}`
/// form, so no string literal ever decoded.
///
/// The failure mode is why this needs its own test: the `advance` step that
/// stores expression definitions DISCARDS a decode error (`Result.err _ => t`),
/// so the literal was simply absent and the error appeared one line LATER as
/// `expr index N is not defined` when the next `def`'s `value` referred to it.
/// One missing literal therefore read as a corrupt export, and it silently
/// declined all 18 `str-lit`/`init`/`perf` arena tests.
///
/// Both spellings are accepted -- the bare string is what upstream writes, the
/// nested object is an older revision -- so this pins both.
#[test]
def decodes_str_val_as_a_bare_string : Bool :=
    match tables_of "{\"ie\":68278,\"strVal\":\"\"}" 68278i64 true {
        Option.none => false,
        Option.some t =>
            match expr_at 68278i64 t {
                Result.err _ => false,
                Result.ok e =>
                    match e {
                        expr_lit l =>
                            match l {
                                literal_str v => String.beq v "",
                                literal_nat _ => false,
                            },
                        _ => false,
                    },
            },
    }

/// The nested spelling still decodes, so the fix is not a swap that breaks the
/// other format.
#[test]
def decodes_str_val_as_a_nested_object : Bool :=
    match tables_of "{\"ie\":68278,\"strVal\":{\"strVal\":\"hi\"}}" 68278i64 true {
        Option.none => false,
        Option.some t =>
            match expr_at 68278i64 t {
                Result.err _ => false,
                Result.ok e =>
                    match e {
                        expr_lit l =>
                            match l {
                                literal_str v => String.beq v "hi",
                                literal_nat _ => false,
                            },
                        _ => false,
                    },
            },
    }

/// `mdata` is TRANSPARENT: the node stored at its index is the INNER
/// expression. A checker that kept metadata would have a node it cannot type,
/// and one that REJECTED it would fail every real export.
#[test]
def mdata_is_transparent : Bool :=
    match tables_of "{\"ie\":0,\"sort\":0}" 0i64 true {
        Option.none => false,
        Option.some t1 =>
            match parse_line "{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":{\"source\":\"x\"}}}" {
                Result.err _ => false,
                Result.ok j =>
                    match object_of "line" j {
                        Result.err _ => false,
                        Result.ok o =>
                            match decode_expr o t1 1i64 {
                                Result.err _ => false,
                                Result.ok t2 =>
                                    match expr_at 1i64 t2 {
                                        Result.err _ => false,
                                        Result.ok e =>
                                            match e {
                                                expr_sort level_zero => true,
                                                _ => false,
                                            },
                                    },
                            },
                    },
            },
    }

/// An undefined expression index is an ERROR, never a default. This is the
/// direction that must not be permissive: a silently invented node is an
/// accepted term that was never checked.
#[test]
def undefined_expr_index_errors : Bool :=
    match parse_line "{\"ie\":3,\"const\":{\"name\":1,\"us\":[]}}" {
        Result.err _ => false,
        Result.ok j =>
            match object_of "line" j {
                Result.err _ => false,
                Result.ok o =>
                    match decode_expr o Tables.empty 3i64 {
                        Result.err _ => true,
                        Result.ok _ => false,
                    },
            },
    }
