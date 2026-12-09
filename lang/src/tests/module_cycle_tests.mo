/// Module-cycle REJECTION, tested on the PURE loader.
///
/// `load_modules_from_sources` is the supplied-source entry: `/try` and
/// `monad eval`'s source path go through `Eval.run_sources` into it, and it
/// runs no IO, so it is the only loader a wasm target can reach. It is
/// therefore also the only one testable as plain Monad code -- the IO loader
/// (`load_modules_from_main`) is covered by the Rust host's
/// `module_cycle_integration_test.rs`, which can write real files.
///
/// Both compilers reject a cycle, so this is the reference's own regression
/// test for the rule. It drives the real function, not a copy of the logic:
/// the check lives in `load_sources_go`'s `stack`, and a test that reimplemented
/// the graph walk would keep passing if that check were deleted.
///
/// The distinction that matters, and that these tests pin from both sides:
///
///   * a module reached TWICE by ordinary DAG sharing is NOT a cycle
///     (`test_diamond_sharing_is_not_a_cycle`), because `seen` is flat and
///     order-free and only the ancestor `stack` can prove self-use;
///   * a module that uses ITSELF, directly or through another module, IS.
use lang::module {
    load_modules_from_sources, make_module_info, make_module_source, try_parse_decls_str_s,
    ModuleInfo, ModuleSource,
}
use lang::surface {DeclS}
use lang::types {Identifier, ModulePath}

/// `mote::name` as a two-segment `ModulePath`, the shape `use mote::name`
/// resolves to (`ModulePath.mk`, not a string split -- there is no
/// `module_path_of`, and the existing tests all build paths this way).
def mp (mote : String) (name : String) : ModulePath :=
    let mote_id : Identifier := Identifier.id mote in
    let name_id : Identifier := Identifier.id name in
    let segments : List Identifier := List.cons mote_id (List.cons name_id List.empty) in
    ModulePath.mk segments

/// One in-memory module at `mote::name`.
def source (mote : String) (name : String) (body : String) : ModuleSource :=
    let path : ModulePath := mp mote name in
    let file : Path := Path.unsafe (String.concat "/" (String.concat name ".mo")) in
    make_module_source path mote file body

/// A module that exists only so `reject` can answer it.
def main_info (mote : String) (name : String) : ModuleInfo :=
    let path : ModulePath := mp mote name in
    let file : Path := Path.unsafe (String.concat "/" (String.concat name ".mo")) in
    let no_decls : List DeclS := List.empty in
    make_module_info path file no_decls

/// A `main` module whose body is given, so its own `use` lines seed the walk
/// exactly as they would in a real run.
def entry (mote : String) (name : String) (body : String) : ModuleInfo :=
    let path : ModulePath := mp mote name in
    let file : Path := Path.unsafe "/entry.mo" in
    match try_parse_decls_str_s body {
        Option.some decls => make_module_info path file decls,
        Option.none => main_info mote name,
    }

/// Nothing is rejected by path; the cycle rule is what must fire.
def reject_none (p : ModulePath) : Option String :=
    let _ := p in
    Option.none

/// Reject EVERY module with a fixed message: the caller's own policy, which
/// must reach the caller verbatim rather than being relabelled a cycle.
def reject_all (p : ModulePath) : Option String :=
    let _ := p in
    Option.some "nope"

/// The `use` text for `mote::name`: `lib::` when it is the same mote, because
/// that is the mote's self-reference (AGENTS.md, "Motes").
def uses (mote : String) (target : String) (names : String) : String :=
    String.concat "use "
        (String.concat mote
            (String.concat "::"
                (String.concat target (String.concat " {" (String.concat names "}")))))

// --- Direct self-cycle -------------------------------------------------

#[test]
def test_a_module_using_itself_is_rejected : Bool :=
    // `selfref` uses `selfref`: the shortest possible cycle.
    let body : String := String.concat (uses "cyclefx" "selfref" "S.n") "\n\npub def S.n : I64 := 1\n" in
    let sources : List ModuleSource := List.cons (source "cyclefx" "selfref" body) List.empty in
    let m : ModuleInfo := entry "cyclefx" "entry" (uses "cyclefx" "selfref" "S.n") in
    match load_modules_from_sources m List.empty sources reject_none {
        Result.err e => String.contains e "module cycle",
        Result.ok _ => false,
    }

// --- Two-module cycle --------------------------------------------------

#[test]
def test_a_two_module_cycle_is_rejected : Bool :=
    // `a` uses `b`, `b` uses `a`.
    let a_body : String := String.concat (uses "cyclefx" "b" "B.bump") "\n\npub def A.n : I64 := B.bump\n" in
    let b_body : String := String.concat (uses "cyclefx" "a" "A.n") "\n\npub def B.bump : I64 := A.n\n" in
    let sources : List ModuleSource :=
        List.cons (source "cyclefx" "a" a_body)
            (List.cons (source "cyclefx" "b" b_body) List.empty) in
    let m : ModuleInfo := entry "cyclefx" "entry" (uses "cyclefx" "a" "A.n") in
    match load_modules_from_sources m List.empty sources reject_none {
        Result.err e => String.contains e "module cycle",
        Result.ok _ => false,
    }

// --- The guard against over-strictness ---------------------------------

#[test]
def test_diamond_sharing_is_not_a_cycle : Bool :=
    // `top` uses `left` and `right`; both use `shared`. `shared` is reached
    // TWICE and uses nothing, so this is a diamond, not a cycle. A naive
    // "already seen => cycle" check fails exactly here.
    let shared : String := "pub def S.n : I64 := 7\n" in
    let left : String := String.concat (uses "cyclefx" "shared" "S.n") "\n\npub def L.n : I64 := S.n\n" in
    let right : String := String.concat (uses "cyclefx" "shared" "S.n") "\n\npub def R.n : I64 := S.n\n" in
    let top_body : String :=
        String.concat (uses "cyclefx" "left" "L.n")
            (String.concat "\n" (String.concat (uses "cyclefx" "right" "R.n")
                "\n\npub def T.n : I64 := L.n + R.n\n")) in
    let sources : List ModuleSource :=
        List.cons (source "cyclefx" "shared" shared)
            (List.cons (source "cyclefx" "left" left)
                (List.cons (source "cyclefx" "right" right)
                    (List.cons (source "cyclefx" "top" top_body) List.empty))) in
    let m : ModuleInfo := entry "cyclefx" "entry" (uses "cyclefx" "top" "T.n") in
    match load_modules_from_sources m List.empty sources reject_none {
        // A diamond is NOT a cycle: `Result.ok` is the pass. This assertion was
        // inverted, which is how the worklist bug that broke the /try prelude
        // (`shared -> copy -> shared`) shipped green -- a test asserting
        // "rejected" for a legal graph locks the bug in.
        Result.err _ => false,
        Result.ok _ => true,
    }

// --- The guard against exponential blowup ------------------------------

/// `mote::l<layer>s<slot>`: one module of a lattice.
def lattice_name (l : I64) (s : I64) : String :=
    String.concat "l" (String.concat (I64.to_string l) (String.concat "s" (I64.to_string s)))

/// The `use` lines from one module to every module of `layer`, newest last.
#[partial]
def lattice_uses (mote : String) (layer : I64) (s : I64) (width : I64) (acc : String) : String :=
    if Bool.not (I64.lt s width)
    then acc
    else lattice_uses mote layer (s + 1) width
        (String.concat acc (String.concat (uses mote (lattice_name layer s) "N.n") "\n"))

/// A lattice module: it imports every module of the next layer, or (on the
/// last layer) nothing.
#[partial]
def lattice_body (mote : String) (layer : I64) (layers : I64) (width : I64) : String :=
    if Bool.not (I64.lt (layer + 1) layers)
    then "pub def N.n : I64 := 1\n"
    else String.concat (lattice_uses mote (layer + 1) 0 width "") "pub def N.n : I64 := 1\n"

#[partial]
def lattice_row (mote : String) (layer : I64) (layers : I64) (width : I64) (s : I64)
    (acc : List ModuleSource) : List ModuleSource :=
    if Bool.not (I64.lt s width)
    then acc
    else lattice_row mote layer layers width (s + 1)
        (List.cons (source mote (lattice_name layer s) (lattice_body mote layer layers width)) acc)

#[partial]
def lattice_sources (mote : String) (layer : I64) (layers : I64) (width : I64)
    (acc : List ModuleSource) : List ModuleSource :=
    if Bool.not (I64.lt layer layers)
    then acc
    else lattice_sources mote (layer + 1) layers width (lattice_row mote layer layers width 0 acc)

/// A DENSE DAG, not a cycle: `layers` layers of `width` modules, every module
/// importing every module of the next layer. `layers*width` modules but
/// `width^(layers-1)` distinct paths from the first to the last.
///
/// This is the shape that made the cycle check unusable on the real corpus.
/// It is a plain depth-first search, so it must visit each MODULE once -- the
/// answer here is `ok`, and the only way to get it quickly is a memo of
/// already-explored modules. Without one the walk enumerates PATHS instead:
/// at 10 layers x 6 wide that is 6^9 (~10 million) descents over 60 modules,
/// each paying a linear `find_module_info` and a full `use` re-extraction,
/// which does not finish. A smaller lattice cannot tell the two apart, so this
/// is also the regression test for the memo.
#[test]
def test_a_dense_lattice_is_not_a_cycle : Bool :=
    let mote : String := "latticefx" in
    let layers : I64 := 10 in
    let width : I64 := 6 in
    let sources : List ModuleSource := lattice_sources mote 0 layers width List.empty in
    let m : ModuleInfo := entry mote "entry" (uses mote (lattice_name 0 0) "N.n") in
    match load_modules_from_sources m List.empty sources reject_none {
        Result.err e => String.contains e "unresolved",
        Result.ok _ => true,
    }

// --- `reject` still wins, and is not confused with a cycle --------------

#[test]
def test_a_rejected_module_is_not_reported_as_a_cycle : Bool :=
    // The `reject` callback is the caller's own policy. Its message must come
    // through verbatim, not be relabelled as a cycle.
    let body : String := "pub def S.n : I64 := 1\n" in
    let sources : List ModuleSource := List.cons (source "cyclefx" "ok" body) List.empty in
    let m : ModuleInfo := entry "cyclefx" "entry" (uses "cyclefx" "ok" "S.n") in
    match load_modules_from_sources m List.empty sources reject_all {
        Result.err e => String.beq e "nope",
        Result.ok _ => false,
    }
