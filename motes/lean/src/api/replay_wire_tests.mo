/// Tests for the wire REPLAY path: a whole NDJSON stream into declarations.
///
/// `wire_tests.mo` and `decl_tests.mo` cover one line at a time. This file
/// covers the thing neither can: the ORDER of a stream, which is what makes the
/// interning tables resolvable at all. A declaration's `type`/`value` are
/// indices defined on EARLIER lines, so a replay that classified before
/// advancing would see an empty table and report a corrupt export.
///
/// The fixtures are minimal but real-shaped: a name, a level, an expression,
/// then a declaration that refers to all three. Everything goes through
/// `replay_groups`, because that is the entry point `main.mo` actually calls;
/// the flat `replay_lines` is not on any command's path and is left to the
/// command-level tests.
use std::list {}
use lib::api::replay_wire {
    replay_groups, Grouped, looks_like_ndjson, WireLine, wire_data, wire_decls
}
use lib::wire::parse {Tables, Tables.empty}
use lib::kernel::env {ConstantInfo, ConstantInfo.name_of}
use lib::kernel::name {Name, Name.to_string}

/// A stream in the shape `lean4export` writes: the meta header, one name, one
/// level, one expression, then an axiom naming them.
def axiom_stream : List String :=
    List.cons "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}"
        (List.cons "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"myAx\"}}"
            (List.cons "{\"il\":1,\"succ\":0}"
                (List.cons "{\"ie\":0,\"sort\":1}"
                    (List.cons "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}" List.empty))))

/// The whole stream replays to exactly one declaration, and it is the axiom.
/// This is the test that fails if `advance` runs after `kind_of`: the axiom's
/// `name` 1 and `type` 0 would both be unresolved.
#[test]
def replays_a_stream_to_one_declaration : Bool :=
    match (replay_groups axiom_stream Tables.empty List.empty 1i64) {
        Result.err _ => false,
        Result.ok gs => one_group_named gs "myAx",
    }

def one_group_named (gs : List Grouped) (expected : String) : Bool :=
    match gs {
        List.cons g rest =>
            if List.is_empty rest then one_named g.group expected else false,
        List.empty => false,
    }

def one_named (ds : List ConstantInfo) (expected : String) : Bool :=
    match ds {
        List.cons d rest =>
            if List.is_empty rest
            then String.beq (Name.to_string (ConstantInfo.name_of d)) expected
            else false,
        List.empty => false,
    }

/// A stream with NO declarations replays cleanly to an empty list. The `meta`
/// header alone must not be an error: the arena always sends one.
#[test]
def a_meta_only_stream_is_clean : Bool :=
    let only_meta : List String := List.cons
        "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}"
        List.empty in
    match (replay_groups only_meta Tables.empty List.empty 1i64) {
        Result.err _ => false,
        Result.ok gs => List.is_empty gs,
    }

/// An index that no earlier line defined is a DECLINE with a line number, never
/// a silent skip. Skipping would turn a truncated export into an accepted one.
#[test]
def an_unresolved_index_declines_with_a_line_number : Bool :=
    let truncated : List String := List.cons
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":7,\"type\":0}}" List.empty in
    match (replay_groups truncated Tables.empty List.empty 1i64) {
        Result.err msg => String.contains msg "line 1",
        Result.ok _ => false,
    }

// ─── Format detection ────────────────────────────────────────────────

/// NDJSON opens with `{`. The s-expression dialect never does, so the first
/// non-blank byte decides -- which is what lets `main.mo` serve both.
#[test]
def detects_ndjson_by_the_opening_brace : Bool :=
    looks_like_ndjson axiom_stream

/// An s-expression stream is NOT detected as NDJSON.
#[test]
def does_not_mistake_sexpr_for_ndjson : Bool :=
    let sexpr : List String := List.cons "((axiom (Name.str anonymous myAx)))" List.empty in
    Bool.not (looks_like_ndjson sexpr)

/// Blank lines before the first real one are skipped by the detector too, or a
/// leading newline would misreport the format.
#[test]
def detects_past_leading_blank_lines : Bool :=
    let padded : List String := List.cons "" (List.cons "   " axiom_stream) in
    looks_like_ndjson padded

// ─── A blank line mid-stream is DATA, not an error ───────────────────

/// A blank line between two declarations must neither fail nor consume a line
/// number the error messages depend on.
///
/// Skipping a blank line is a `Step` arm rather than an `if` above the walker's
/// `match`, because an `if` there puts every self call one merge deeper -- the
/// shape measured to lose the tail-call rewrite (see `replay_wire.mo`'s module
/// doc). This test is what keeps the behaviour when the shape has to change.
#[test]
def skips_a_blank_line_between_declarations : Bool :=
    let stream : List String :=
        List.cons "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"ax1\"}}"
            (List.cons "{\"ie\":0,\"sort\":0}"
                (List.cons "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}"
                    (List.cons ""
                        (List.cons "{\"ie\":1,\"sort\":0}"
                            (List.cons "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":1}}"
                                List.empty))))) in
    match (replay_groups stream Tables.empty List.empty 1i64) {
        Result.err _ => false,
        Result.ok gs => two_groups gs,
    }

def two_groups (gs : List Grouped) : Bool :=
    match gs {
        List.cons a rest =>
            match rest {
                List.cons b tail => List.is_empty tail && one_named a.group "ax1" && one_named b.group "ax1",
                List.empty => false,
            },
        List.empty => false,
    }

// ─── LONG STREAMS (the stack-overflow regression) ────────────────────

/// `n` copies of one line. A real export is 6.5 M lines of interning data.
#[terminating]
def repeat_line (n : I64) (line : String) (acc : List String) : List String :=
    if I64.beq n 0i64 then acc else repeat_line (I64.sub n 1i64) line (List.cons line acc)

/// The line count at which the OLD replay provably died on a default 32 MB
/// thread stack, measured on `perf/magma-string-n4`'s own export: `head -123436`
/// still SIGSEGV'd while `head -123000` returned. 150,000 is past it with margin.
def LONG_STREAM_LINES : I64 := 150000i64

/// One line that parses to a JSON object with no recognised key: `kind_of` says
/// `decl_none`, so it is DATA and `advance` finds nothing to intern. It still
/// traverses the whole per-line decode chain (parse -> object -> kind ->
/// advance), which is what makes it a regression fixture -- and it is the
/// cheapest line that does, because it never builds a table entry (~2 s at
/// 150,000 lines against ~16 s for an interned `{ie:0}` sort line).
def CHEAP_LINE : String := "{}"

/// 150,000 lines replay to no declarations and do NOT overflow the stack.
///
/// This is the regression test for the six arena crashes (`init`, `std`,
/// `perf/grind-ring-5`, `perf/magma-string-n4`, `perf/magma-string-pair-n9`,
/// `perf/shared-subterm`): all six died, five by SIGSEGV and one by SIGKILL,
/// with the C stack exhausted. The replay used to fold through a MUTUAL chain
/// (`replay_groups` -> `replay_group_one` -> ... -> `replay_groups`), and
/// `codegen/tco.mo` rewrites only SELF tail calls, so every line cost a native
/// frame; 32 MB divided by 123,400 lines is a ~260-byte frame.
///
/// The test goes through the REAL decoder on purpose. The same mutual chain
/// written with small synthetic frames survives 150,000 iterations on the same
/// stack (measured), so a stand-in would sit green while the real path died: the
/// frame SIZE is what puts the crash at 123,400 lines rather than at 20 M.
#[test]
def replays_a_long_stream_without_overflowing_the_stack : Bool :=
    let lines : List String := repeat_line LONG_STREAM_LINES CHEAP_LINE List.empty in
    match (replay_groups lines Tables.empty List.empty 1i64) {
        Result.err _ => false,
        Result.ok gs => List.is_empty gs,
    }

/// The same length of BLANK lines: the other `Step` arm, and the one the old
/// shape skipped through a separate `if` that did not advance any table.
#[test]
def replays_a_long_blank_stream_without_overflowing_the_stack : Bool :=
    let lines : List String := repeat_line LONG_STREAM_LINES "" List.empty in
    match (replay_groups lines Tables.empty List.empty 1i64) {
        Result.err _ => false,
        Result.ok gs => List.is_empty gs,
    }

// ─── Declaration ORDER ───────────────────────────────────────────────

/// An `inductive` line expands to `types ++ ctors ++ recs`, and the replay must
/// preserve that ORDER. The accumulator is reversed once at the end, so a group
/// has to be prepended reversed; appending it forward reverses the group
/// internally, which puts the recursor before the type former its type mentions
/// and makes the kernel reject with `unknown constant`.
///
/// This is a regression test for exactly that: the real
/// `tests/corner-cases/proof-param-swap.ndjson` decoded in the wrong order and
/// the replay rejected its own first declaration.
#[test]
def preserves_declaration_order_within_a_group : Bool :=
    match (replay_groups inductive_stream Tables.empty List.empty 1i64) {
        Result.err _ => false,
        Result.ok gs => one_group_in_order gs,
    }

def one_group_in_order (gs : List Grouped) : Bool :=
    match gs {
        List.cons g rest =>
            if List.is_empty rest then names_are g.group else false,
        List.empty => false,
    }

/// The type former first, then its constructor, then its recursor.
def names_are (ds : List ConstantInfo) : Bool :=
    match ds {
        List.cons a rest =>
            match rest {
                List.cons b rest2 =>
                    match rest2 {
                        List.cons c tail =>
                            if List.is_empty tail
                            then is_named a "MyI" && is_named b "MyI.mk" && is_named c "MyI.rec"
                            else false,
                        List.empty => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }

def is_named (d : ConstantInfo) (expected : String) : Bool :=
    String.beq (Name.to_string (ConstantInfo.name_of d)) expected

/// A minimal `inductive` stream: three names and two expressions, then a block
/// with one type former, one constructor and one recursor.
def inductive_stream : List String :=
    List.cons "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"MyI\"}}"
        (List.cons "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"MyI.mk\"}}"
            (List.cons "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"MyI.rec\"}}"
                (List.cons "{\"ie\":0,\"sort\":0}"
                    (List.cons "{\"ie\":1,\"sort\":0}"
                        (List.cons inductive_block List.empty)))))

def inductive_block : String :=
    "{\"inductive\":{\"types\":[{\"all\":[1],\"ctors\":[2],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}],\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":0}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[],\"name\":3,\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[],\"type\":1}]}}"
