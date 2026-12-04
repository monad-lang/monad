/// Replaying a `lean4export` NDJSON stream: the wire half of `main.mo`.
///
/// ## Why this is a separate module from `main.mo`'s decode path
///
/// The mote serves TWO formats and they are not interchangeable:
///
///   * `codec/{sexpr,decl}.mo` reads what OUR exporter writes
///     (`lean/Export.lean`), driven by `scripts/check-lean-arena.sh`;
///   * `wire/{lex,parse,decl}.mo` reads what UPSTREAM `lean4export` writes,
///     which is what the external Lean Kernel Arena feeds a checker.
///
/// Keeping the second path here rather than interleaving it into `main.mo` is
/// what lets the two be tested apart: this module has no dependency on
/// `codec/`, so a bug in one cannot be masked by the other.
///
/// ## The state machine
///
/// NDJSON is NOT one declaration per line. A declaration's `type`/`value` are
/// indices into tables that earlier lines build up, so a replay must fold the
/// WHOLE stream -- names, levels and expressions included -- in order, and only
/// then hand over the declarations it accumulated. That is why this returns
/// `List ConstantInfo` rather than decoding line by line.
///
/// ## Declines versus rejections
///
/// A line this module cannot decode is a problem with the EXPORT, not a verdict
/// about the kernel: an unterminated line, an index out of range, a shape the
/// format does not define. So the failure type is a `String` describing the
/// problem, and `main.mo` maps it to exit 2 (declined) rather than 1 (rejected).
/// Reporting a decoder bug as a rejection would be the kernel claiming to have
/// judged something it never read.
///
/// ## ONE self-recursive walker per entry point (the shape is load-bearing)
///
/// This module used to fold a stream through a MUTUAL chain -- `replay_lines`
/// -> `replay_one` -> `replay_json` -> `replay_classified` -> `replay_kind` ->
/// `replay_after` -> `replay_lines`, one function per step for readability.
/// That shape is a native stack overflow on a big export, and it went unnoticed
/// because the arena's committed fixtures are small:
///
///   * `codegen/tco.mo` rewrites a SELF tail call into a loop back-edge, and
///     deliberately does NOT rewrite mutual tail recursion (`emit.mo` records
///     why: real LLVM `musttail` is required, and a call result always flows
///     through a `phi`+merge in this backend, never a bare `ret <call>`);
///   * so the chain cost one native frame PER LINE against the 32 MB thread
///     stack `runtime/src/platform_posix.c` reserves. Six arena tests died that
///     way -- `init`, `std`, `perf/grind-ring-5`, `perf/magma-string-n4`,
///     `perf/magma-string-pair-n9`, `perf/shared-subterm`, five SIGSEGV and one
///     SIGKILL -- and always inside whatever unrelated function happened to be
///     called next (`GC_clear_stack_inner`, `parsec.combinators::alt_fold_try`),
///     which is why they read as GC or parser crashes and why raising the stack
///     limit, the GC heap, or disabling collection never moved them.
///
/// The remedy is the one the codegen's own note prescribes: RESTRUCTURE to
/// self-recursion. Each entry point below is ONE self-recursive walker whose
/// self calls all sit in the arms of a single `match` at depth two, with the
/// per-line work delegated to the NON-recursive `decide_line`. Both halves are
/// measured, not assumed (`monad-lean` itself must run under a small stack):
///
///   * the same 300,000-iteration fold completes in a 1 MB stack in this shape,
///     and segfaults there when the fold is reached through a helper that calls
///     back (a mutual `walk`/`act_on` pair);
///   * TWO nested `match` levels above a self call already lose the rewrite --
///     a walker whose arm is `match ... { ... => match ... { ... => walk ... } }`
///     crashed at 300,000 iterations where the flattened form did not.
///
/// So: keep `decide_line` non-recursive, do not introduce a helper that calls
/// the walker back, and do not deepen the nesting between a walker and its own
/// self call. Blank-line skipping is a `Step` arm rather than an `if` for the
/// same reason: an `if` above the `match` puts every self call one merge
/// deeper, which is exactly the shape that was measured to fail.
///
/// Depends on `wire/` and the kernel types.
use std::list {}
use std::map {BTreeMap}
use json::json {Json, Json.Number, Json.object_get, Json.get_num_i64}
use lib::wire::lex {parse_line, WireError}
use lib::wire::parse {
    Tables, Tables.empty, decode_name, decode_level, decode_expr, object_of
}
use lib::wire::decl {kind_of, decode_decl_json, DeclKind}
use lib::kernel::env {ConstantInfo}

/// What one line did to the state.
pub type WireLine {
    /// Not a declaration: a name/level/expr definition (already applied), the
    /// `meta` header, a blank line, or a line with no recognised key.
    wire_data,
    /// A declaration. `List` because one `inductive` line declares a whole
    /// mutual block.
    wire_decls (ds : List ConstantInfo),
}

/// What one RECORD's worth of declarations: what a single `inductive` line
/// declared, or a single declaration from any other line.
///
/// The boundary is load-bearing and must survive to the kernel. A mutual block's
/// members are `all`owed to see each other because the EXPORT put them in one
/// record, and `kernel/wf.mo`'s `check_block_agreement` is what stops a record
/// from combining types that each claim to be alone -- `bugs/inductive-split-all`
/// is exactly that (two types in one record, each with `all = [itself]`). Flatten
/// the groups and the kernel can no longer tell a real block from a forged one.
pub struct Grouped {
    group : List ConstantInfo,
}

pub instance Copy Grouped {
    def copy (g : Grouped) : Pair Grouped Grouped := Pair.pair g g
}

/// A group, built in its own declared-return-type def rather than as a bare
/// struct literal in argument position (that shape is known to compile to
/// garbage self-hosted).
def group_of (ds : List ConstantInfo) : Grouped :=
    { group := ds }

/// The outcome of ONE line, as a value the walker matches on.
///
/// This type is what keeps the walker self-recursive. Every other arrangement
/// either calls the walker back through a helper (a mutual chain, no TCO) or
/// nests another `match` above the self call (also no TCO). Both were measured
/// to segfault where this shape does not -- see the module doc's list.
///
/// `step_decls` carries the tables UNCHANGED: a declaration's indices are all
/// defined by earlier lines, and `advance` must never run for a declaration
/// line, or a later line could resolve against a table the export never built.
type Step {
    /// A blank line or a name/level/expr definition: the tables went in.
    step_data (t : Tables),
    /// A declaration, with the tables it was decoded against.
    step_decls (group : List ConstantInfo) (t : Tables),
    /// The stream cannot be read past this line. Carries the rendered message,
    /// not a `WireError`, so the walker never builds a `Result` to discard.
    step_stop (msg : String),
}

/// Replay a whole stream, in file order, keeping each RECORD's declarations
/// together. This is the entry point the kernel path uses: it needs the record
/// boundaries that `replay_lines` flattens away.
///
/// `#[terminating]`: the list shrinks on every step, which the checker cannot
/// see through the `Step` indirection.
#[terminating]
pub def replay_groups (lines : List String) (t : Tables) (acc : List Grouped) (line_no : I64) : Result String
    (List Grouped) :=
    match lines {
        List.empty => Result.ok (List.reverse acc),
        List.cons line rest =>
            match (decide_line line t line_no) {
                Step.step_stop msg => Result.err msg,
                Step.step_data t2 => replay_groups rest t2 acc (I64.add line_no 1i64),
                Step.step_decls ds t2 =>
                    replay_groups rest t2 (List.cons (group_of ds) acc) (I64.add line_no 1i64),
            },
    }

/// Replay a whole stream into a FLAT list of declarations, in declaration order.
///
/// A declaration group is PREPENDED REVERSED, because the accumulator is
/// reversed once at the end. Appending it forward instead reverses each group's
/// internal order too -- and since a group is `types ++ ctors ++ recs`, that puts
/// a recursor BEFORE the type former its type mentions. The kernel then rejects
/// with `unknown constant`, which looks like an unsound export rather than a
/// decoder ordering bug.
///
/// This was a real failure: `tests/corner-cases/proof-param-swap.ndjson` decoded
/// `[LALProofParameterSwap.rec, .mk, LALProofParameterSwap]` and the replay
/// rejected its own first declaration.
#[terminating]
pub def replay_lines (lines : List String) (t : Tables) (acc : List ConstantInfo) (line_no : I64) : Result String
    (List ConstantInfo) :=
    match lines {
        List.empty => Result.ok (List.reverse acc),
        List.cons line rest =>
            match (decide_line line t line_no) {
                Step.step_stop msg => Result.err msg,
                Step.step_data t2 => replay_lines rest t2 acc (I64.add line_no 1i64),
                Step.step_decls ds t2 =>
                    replay_lines rest t2 (List.append (List.reverse ds) acc) (I64.add line_no 1i64),
            },
    }

/// `"line N: what"` -- the prefix every decline carries, so a corrupt export
/// points at the line rather than at the declaration that happened to contain it.
def line_msg (line_no : I64) (what : String) : String :=
    String.concat "line " (String.concat (I64.to_string line_no) (String.concat ": " what))

// ─── One line, decided (never recursive: see the module doc) ─────────

/// Classify and decode ONE line against the real tables.
///
/// Three things must not be separated here:
///
///   * a blank line is DATA, not an error and not a skipped frame: reporting it
///     would reject an exporter that spaces its output out. Folding it into the
///     walker's `match` (rather than an `if` above it) is also what keeps every
///     self call in a single nested `match`.
///   * the KIND is decided by which key is present (`kind_of`), which needs no
///     tables;
///   * the DECODE needs the tables a previous line built, so it has to run
///     against `t`, never `Tables.empty`.
///
/// A decode failure on a declaration is an ERROR, not "not a declaration": the
/// key said it was one, so a failure means a reference did not resolve, and
/// treating it as data would silently drop the declaration -- an accepted export
/// that was never checked.
def decide_line (line : String) (t : Tables) (line_no : I64) : Step :=
    match (String.is_empty (String.trim line)) {
        true => Step.step_data t,
        false => decide_parse line t line_no,
    }

def decide_parse (line : String) (t : Tables) (line_no : I64) : Step :=
    match (parse_line line) {
        Result.err e => Step.step_stop (line_msg line_no (WireError.to_string e)),
        Result.ok j => decide_json j t line_no,
    }

def decide_json (j : Json) (t : Tables) (line_no : I64) : Step :=
    match (object_of "line" j) {
        Result.err e => Step.step_stop (line_msg line_no (WireError.to_string e)),
        Result.ok o => decide_kind (kind_of o) o t line_no,
    }

/// The kind decides everything that follows: a line with no declaration key is
/// interning data and only needs `advance`, and everything else is a declaration
/// whose indices must be resolved against the CURRENT tables (not advanced ones).
def decide_kind (k : DeclKind) (o : BTreeMap String Json) (t : Tables) (line_no : I64) : Step :=
    match k {
        decl_none => Step.step_data (advance o t),
        _ => decide_decl o t line_no,
    }

def decide_decl (o : BTreeMap String Json) (t : Tables) (line_no : I64) : Step :=
    match (decode_decl_json o t) {
        Result.err e => Step.step_stop (line_msg line_no (WireError.to_string e)),
        Result.ok ds => Step.step_decls ds t,
    }

/// Advance the tables for a non-declaration line.
///
/// This runs `decode_decl_json` first in `decide_decl`, against the REAL tables:
/// a declaration whose indices are all defined classifies and decodes; the kind
/// is decided by which KEY is present either way, so classification never depends
/// on the decode succeeding.
def advance (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (Json.object_get "in" o) {
        Option.some v => advance_name (int_of v) o t,
        Option.none => advance_no_name o t,
    }

def advance_no_name (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (Json.object_get "il" o) {
        Option.some v => advance_level (int_of v) o t,
        Option.none => advance_no_level o t,
    }

def advance_no_level (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (Json.object_get "ie" o) {
        Option.some v => advance_expr (int_of v) o t,
        Option.none => t,
    }

/// A bad interning line leaves the tables as they were rather than failing the
/// whole stream: the next line that REFERENCES the index is what reports it,
/// which is the same place a truncated export points at.
def advance_name (idx : I64) (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (decode_name o t idx) {
        Result.ok t2 => t2,
        Result.err _ => t,
    }

def advance_level (idx : I64) (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (decode_level o t idx) {
        Result.ok t2 => t2,
        Result.err _ => t,
    }

def advance_expr (idx : I64) (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (decode_expr o t idx) {
        Result.ok t2 => t2,
        Result.err _ => t,
    }

def int_of (v : Json) : I64 :=
    match (Json.get_num_i64 (Result.ok (num_of v))) {
        Result.ok n => n,
        Result.err _ => 0i64,
    }

def num_of (v : Json) : Json.Number :=
    match v {
        Json.num n => n,
        Json.null => Json.Number.int 0i64,
        Json.str _ => Json.Number.int 0i64,
        Json.bool _ => Json.Number.int 0i64,
        Json.array _ => Json.Number.int 0i64,
        Json.object _ => Json.Number.int 0i64,
    }

/// Is this stream NDJSON or s-expression? Decided from the first line that has
/// any content, because the two formats are unambiguous at that byte: a JSON
/// object opens with `{`, and the s-expression dialect never does.
///
/// Returns `true` for NDJSON. An empty or whitespace-only stream answers `true`
/// and then decodes to no declarations, which is the right verdict either way.
pub def looks_like_ndjson (lines : List String) : Bool :=
    match lines {
        List.empty => true,
        List.cons line rest =>
            let trimmed : String := String.trim line in
            if String.is_empty trimmed then looks_like_ndjson rest else opens_brace trimmed,
    }

#[terminating]
def opens_brace (s : String) : Bool :=
    match (String.get s 0i64) {
        Option.none => true,
        Option.some b => U8.beq b 123u8,
    }
