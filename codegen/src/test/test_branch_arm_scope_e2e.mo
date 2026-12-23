/// Regression tests for the if-arm binding leak in `build_db_if_blocks`
/// (`codegen/src/emit.mo`).
///
/// `ctx_lookup_local` is name-keyed and the two arms of an `if` used to be
/// compiled from one shared `locals` list: the else arm started from the
/// ctx the then arm left behind, so a name the then arm bound (a
/// shadowing bind) resolved inside the else arm to the THEN arm's slot --
/// a temp defined in a block the else arm is not dominated by, and `llc`
/// rejected the whole module ("Instruction does not dominate all uses!").
/// `build_match_case_block` already closed the identical leak for match
/// arms with `ctx_restore_locals`; these tests pin the if-arm half.
///
/// Like `test_closure_capture_e2e.mo`, these drive real source through
/// the full pipeline (`compile_source_run_expect`: load -> compile ->
/// emit -> llc/clang -> run), because the bug only exists between the
/// desugared term and the emitted IR -- a hand-built AST would not reach
/// it. Pre-fix both tests fail at the `llc` stage; post-fix they also
/// pin the VALUE (the else arm must read the enclosing binding, not the
/// then arm's temp).
open IO {println}
use lib::test::e2e_harness {compile_source_run_expect}

/// A self-recursive loop whose then-arm rebinds the destination
/// parameter under the same name -- the shape the kernel walks need
/// (the walk recogniser requires the back-edge argument to be the bare
/// same-named variable, so an owned destination cannot be threaded
/// without shadowing). Expect 0 + 1 + 1 + 1 = 3.
#[test]
def test_shadowing_bind_in_recursive_loop : IO Bool :=
    let source :=
        "#[terminating]\n" ++
        "def loop (dst : I64) (i : I64) (n : I64) : IO I64 :=\n" ++
        "    if I64.lt i n\n" ++
        "    then do {\n" ++
        "        let dst <- IO.pure (I64.add dst 1);\n" ++
        "        loop dst (I64.add i 1) n\n" ++
        "    }\n" ++
        "    else IO.pure dst\n" ++
        "\n" ++
        "def main (args : List String) : IO I64 := do {\n" ++
        "    let r <- loop 0 0 3;\n" ++
        "    return r\n" ++
        "}\n"
    in
    compile_source_run_expect source "test_shadowing_bind_in_recursive_loop" 3

/// The non-recursive half: the else arm reads the ENCLOSING binding
/// `x` while the then arm binds its own `x`. Expect 99 + 7 = 106 -- the
/// else arm must see the parameter 7, not the then arm's 99.
#[test]
def test_else_arm_reads_enclosing_binding : IO Bool :=
    let source :=
        "def pick (x : I64) (c : Bool) : IO I64 :=\n" ++
        "    if c\n" ++
        "    then do {\n" ++
        "        let x <- IO.pure 99;\n" ++
        "        IO.pure x\n" ++
        "    }\n" ++
        "    else IO.pure x\n" ++
        "\n" ++
        "def main (args : List String) : IO I64 := do {\n" ++
        "    let a <- pick 7 true;\n" ++
        "    let b <- pick 7 false;\n" ++
        "    return (I64.add a b)\n" ++
        "}\n"
    in
    compile_source_run_expect source "test_else_arm_reads_enclosing_binding" 106
