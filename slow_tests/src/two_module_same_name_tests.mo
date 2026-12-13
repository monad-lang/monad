/// Two modules, one bare name: same-named DEFS, TYPES and CONSTRUCTORS all
/// coexist, and every reference resolves to its own module's declaration.
///
/// This is the shape the corpus is full of (`list_contains` declared in both
/// `lang::module` and `string`, a `Shape` in two motes) and the one
/// qualification exists to make safe: each declaration is emitted under a
/// unique `module::name`, so two modules may use the same bare name as long
/// as every REFERENCE is unambiguous.
///
/// The regression pinned here is not acceptance but SPELLING. A module's own
/// signature says `Shape`; qualification renames the declaration to
/// `pair::alpha::Shape`. `unify`'s rigid-variable comparison
/// (`same_ctor_name` -> `same_constructor_ref`) matched last DOTTED
/// segments, and `pair::alpha::Shape`'s dot sits inside the MODULE half, so
/// its tail is `alpha::Shape` and never `Shape`. One type therefore compared
/// unequal to itself: a caller annotating a parameter with the qualified
/// spelling was rejected with
///
/// ```text
/// error: type mismatch: expected pair::alpha::Shape, found Shape
/// ```
///
/// against a callee whose own annotation was the bare one -- for a program
/// `monad check` accepts and `monad-rs check` accepts too. `same_type_ref`
/// compares what the two spellings RESOLVE to instead, which answers for
/// both.
///
/// These EXECUTE a compiled binary rather than asserting on IR text. A
/// spelling mismatch is a typecheck-stage rejection, but the same-name shapes
/// also carry the constructor-tag hazard
/// `codegen_ctor_tag_collision_fails_fast_tests.mo` documents (a bare key
/// shared across modules), and only running catches a wrong-layout read.
use std::test {Test.write_fixture}
open IO {println}
use std::process {exec_cmd, process_id}
use std::path {Path}
use codegen::test::e2e_harness {compile_path_run_expect}

// --- Module sources ------------------------------------------------------
//
// Each fixture is its own def so a module's text can be read and edited
// without one long literal line: a `++` chain keeps every line short, and
// `pair_case` only ever concatenates.

/// An `entry` module: `uses`, then `defs`, then a `main` whose body is
/// `body`. An exit code of `0` from that body means the case passed, so the
/// assertion is a RUNNING binary rather than IR text.
def entry_program (uses : String) (defs : String) (body : String) : String :=
    uses ++ "\n" ++ defs
        ++ "def main (args : List String) : IO I64 := do {\n" ++ body ++ "}\n"

// --- Case 1: two same-named DEFS ----------------------------------------

/// Two same-named DEFS, each module reading its OWN bare. A leaked bare-name
/// slot would make one module answer the other's value, so the exit code
/// pins both: `10` and `100` must stay distinct, and their sum is `110`.
#[test]
def test_same_named_def_in_two_modules_keeps_each_value : IO Bool :=
    pair_case "def_two_modules" defs_alpha defs_beta
        (entry_program
            "use pair::alpha {from_alpha}\nuse pair::beta {from_beta}\n" ""
            "    return (if from_alpha + from_beta == 110 then 0 else 1)\n")

def defs_alpha : String :=
    "pub def shared : I64 := 10\n\npub def from_alpha : I64 := shared\n"

def defs_beta : String :=
    "pub def shared : I64 := 100\n\npub def from_beta : I64 := shared\n"

// --- Case 2: qualified and bare TYPES -----------------------------------

/// The TYPES half, and the pin for the spelling bug: the callee takes its own
/// `Shape`, the CALLER annotates with the qualified spelling. Before
/// `same_type_ref` this was `type mismatch: expected pair::alpha::Shape,
/// found Shape`.
///
/// The sibling module deliberately declares a DIFFERENT type name here.
/// Two modules declaring the SAME type name is a separate, pre-existing
/// limitation (`find_inductive_by_type_head_or_scan`'s own doc comment in
/// `lang/src/typecheck/infer.mo` records it: a bare `Shape` in a
/// whole-program scope cannot be told from the other module's), so mixing it
/// in would make this test fail for a reason it is not about.
#[test]
def test_qualified_and_bare_type_spellings_are_one_type : IO Bool :=
    pair_case "qualified_bare_type" type_shape_src type_other_src
        (entry_program type_entry_uses type_entry_defs type_entry_body)

def type_shape_src : String :=
    "pub type Shape { dot, ring (r : I64) }\n\n"
        ++ "pub def alpha_ring : Shape := Shape.ring 11\n\n"
        ++ "pub def alpha_get (s : Shape) : I64 :=\n"
        ++ "    match s {\n        Shape.ring r => r,\n        Shape.dot => 0,\n    }\n"

def type_other_src : String :=
    "pub type Other { box, wire (n : I64) }\n\n"
        ++ "pub def beta_wire : Other := Other.wire 3\n\n"
        ++ "pub def beta_get (s : Other) : I64 :=\n"
        ++ "    match s {\n        Other.wire n => n,\n        Other.box => 0,\n    }\n"

def type_entry_uses : String :=
    "use pair::alpha {alpha_ring, alpha_get}\nuse pair::beta {beta_wire, beta_get}\n"

/// The qualified spelling of the type the callee calls `Shape`.
def type_entry_defs : String :=
    "def tag (s : pair::alpha::Shape) : I64 := 7\n\n"

def type_entry_body : String :=
    "    let a := alpha_get alpha_ring;\n"
        ++ "    let b := beta_get beta_wire;\n"
        ++ "    let q := tag alpha_ring;\n"
        ++ "    return (if a == 11 && b == 3 && q == 7 then 0 else 1)\n"

// --- Case 3: same-named CONSTRUCTORS ------------------------------------

/// Same-named CONSTRUCTORS in two modules at DIFFERENT arities, each matched
/// by its own qualified arm. The tag map keys a constructor three ways and
/// `ctor_short_alias` strips the module path, so this is the shape where a
/// wrong tag surfaces -- which is why it runs.
#[test]
def test_same_named_ctor_in_two_modules_matches_its_own_arm : IO Bool :=
    pair_case "same_named_ctor" tick_src status_src
        (entry_program ctor_uses "" ctor_body)

def tick_src : String :=
    "pub type Tick { waiting, exited (code : I64), killed }\n\n"
        ++ "pub def tick_code (t : Tick) : I64 :=\n"
        ++ "    match t {\n        Tick.exited c => c,\n        _ => 0 - 1,\n    }\n"

def status_src : String :=
    "pub type Status { running, exited (code : I64) (note : String), killed }\n\n"
        ++ "pub def status_code (s : Status) : I64 :=\n"
        ++ "    match s {\n        Status.exited c _ => c,\n        _ => 0 - 2,\n    }\n"

def ctor_uses : String :=
    "use pair::alpha {Tick, tick_code}\nuse pair::beta {Status, status_code}\n"

/// 40 + 1 == 41; a swapped tag would answer 40 or a negative sentinel.
def ctor_body : String :=
    "    let a := tick_code (Tick.exited 40);\n"
        ++ "    let b := status_code (Status.exited 1 \"n\");\n"
        ++ "    return (if a + b == 41 then 0 else 1)\n"

// --- Case 4: both axes at once ------------------------------------------

/// Same-named DEFS and CONSTRUCTORS at once -- the two axes that DO work
/// together, and the shape a real program has. A single-axis probe can mask a
/// cross-contamination between them (a def's key and a constructor's key are
/// separate tables), so this reaches both from one `main`.
#[test]
def test_same_named_defs_and_ctors_together : IO Bool :=
    pair_case "defs_and_ctors" both_alpha both_beta
        (entry_program both_uses "" both_body)

def both_alpha : String :=
    "pub def shared : I64 := 10\n\npub def from_alpha : I64 := shared\n\n"
        ++ "pub type Tick { waiting, exited (code : I64), killed }\n\n"
        ++ "pub def tick_code (t : Tick) : I64 :=\n"
        ++ "    match t {\n        Tick.exited c => c,\n        _ => 0 - 1,\n    }\n"

def both_beta : String :=
    "pub def shared : I64 := 100\n\npub def from_beta : I64 := shared\n\n"
        ++ "pub type Status { running, exited (code : I64) (note : String), killed }\n\n"
        ++ "pub def status_code (s : Status) : I64 :=\n"
        ++ "    match s {\n        Status.exited c _ => c,\n        _ => 0 - 2,\n    }\n"

def both_uses : String :=
    "use pair::alpha {from_alpha, Tick, tick_code}\n"
        ++ "use pair::beta {from_beta, Status, status_code}\n"

/// 40 + 1 + 10 + 100 == 151
def both_body : String :=
    "    let a := tick_code (Tick.exited 40);\n"
        ++ "    let b := status_code (Status.exited 1 \"n\");\n"
        ++ "    let sum := I64.add (I64.add a b) (I64.add from_alpha from_beta);\n"
        ++ "    return (if sum == 151 then 0 else 1)\n"

// --- The two-module fixture harness -------------------------------------

/// Write `alpha` and `beta` as two modules of one mote, write `entry` as that
/// mote's own `run` target, and run it.
///
/// Two real files rather than one source string, because the point is two
/// MODULES: the `pair::<name>` `use` paths resolve through the loader's
/// `<mote>/src/<module>.mo` convention, so `pair/src/alpha.mo` is
/// `pair::alpha` and `pair/src/beta.mo` is `pair::beta`.
///
/// The entry lives INSIDE the mote (`pair/src/run.mo`, named by the
/// manifest's `[[bin]]`) and not beside it: a target outside the mote
/// directory cannot resolve `pair::alpha`, because the loader walks from the
/// target's own directory and the mote's `src/` is only reachable from
/// within it. Measured both ways -- the outside-the-mote spelling reports
/// `unresolved module pair::alpha: no file provides it`.
///
/// The dir carries `process_id` like every other fixture here: the sweeps run
/// sharded, so a shared path would let a sibling run's leftover module
/// satisfy a lookup this run never wrote.
#[partial]
def pair_case (basename : String) (alpha_src : String) (beta_src : String)
    (entry_src : String) : IO Bool := do {
    let root := "/tmp/monad_pair_" ++ I64.to_string process_id ++ "_" ++ basename;
    let src_dir := root ++ "/pair/src";
    let _mk <- exec_cmd "mkdir" ["-p", src_dir];
    let _wm <- Test.write_fixture (Path.path (root ++ "/pair/mote.toml")) pair_manifest;
    let _w1 <- Test.write_fixture (Path.path (src_dir ++ "/alpha.mo")) alpha_src;
    let _w2 <- Test.write_fixture (Path.path (src_dir ++ "/beta.mo")) beta_src;
    let entry_path := src_dir ++ "/run.mo";
    let _w3 <- Test.write_fixture (Path.path entry_path) entry_src;
    let ran <- compile_path_run_expect entry_path basename 0;
    let _cleaned <- exec_cmd "rm" ["-rf", root];
    return ran
}

def pair_manifest : String :=
    "[mote]\nname = \"pair\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n"
        ++ "[[bin]]\nname = \"run\"\npath = \"src/run.mo\"\n"
