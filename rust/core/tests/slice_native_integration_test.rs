//! End-to-end test for `init/src/view.mo`'s indexed `Slice` in the Rust
//! bootstrap host.
//!
//! The compiled backend is pinned by `init/src/view_tests.mo` and
//! `codegen/src/test/view_ir_tests.mo`; this is the interpreter half of the
//! same nine natives (`of_list`/`length`/`get`/`set`/`split`/`free` and
//! their runtime-checked `get_at`/`set_at`/`split_at` twins). It runs real
//! Monad source through `eval_core_program`, so the wrappers (including
//! `Nat.to_i64` and the index arithmetic they hand the natives) execute as
//! written.
//!
//! The `Fits i n` proof (`Lt i n`) `Slice.get`/`set`/`split` carry is
//! discharged by the SELF-HOSTED checker only; the host leaves the implicit meta unsolved
//! (accepted, unused) and calls the in-bounds natives directly -- which is
//! exactly the second-priority contract (the host must accept the
//! compiler-source surface, not mirror its rules).

use monad_core::eval_core_program;
use monad_core::term::ModulePath;

fn run(source: &str) -> monad_core::core_value::Value {
  let path = ModulePath::top("'slice_e2e_test");
  eval_core_program(&path, source).unwrap_or_else(|e| panic!("eval_core_program failed: {e}"))
}

fn as_i64(v: &monad_core::core_value::Value) -> i64 {
  match v {
    monad_core::core_value::Value::Lit(monad_core::core_ir::IrLit::Num(n, _)) => *n,
    other => panic!("expected an int literal, got {other:?}"),
  }
}

/// Read, write, split, and free: `of_list` builds a `Slice 3`, the STATIC
/// `set` overwrites index 1, the STATIC `split 2` gives halves of 2 and 1,
/// and the answers are summed so one exit value covers every operation.
/// The literal indices are exactly what the self-hosted checker discharges;
/// this test proves the host accepts and runs them too.
const SLICE_ROUNDTRIP: &str = r#"
use init::view {Slice}

def read_mid (s : Slice 3 I64) : I64 :=
    match Slice.get s 1 {
        Pair.pair v s1 => let _ := Slice.free s1 in v,
    }

def halve (xs : List I64) : I64 :=
    match Slice.of_list xs 4 {
        Result.ok s => match Slice.split s 2 {
            Pair.pair l r => match Slice.length l {
                Pair.pair llen l1 =>
                    let _l := Slice.free l1 in
                    let _r := Slice.free r in
                    llen,
            },
        },
        Result.err _e => 0 - 5,
    }

def run (xs : List I64) : I64 :=
    match Slice.of_list xs 3 {
        Result.ok s => read_mid (Slice.set s 1 99),
        Result.err _e => 0 - 4,
    }

def main : I64 :=
    let a : List I64 := [1, 2, 3] in
    let b : List I64 := [1, 2, 3, 4] in
    I64.add (run a) (halve b)
"#;

#[test]
fn slice_read_write_roundtrip() {
  // The set wrote 99 over index 1; `read_mid` reads index 1 back. The
  // static split's left half is 2 long.
  assert_eq!(as_i64(&run(SLICE_ROUNDTRIP)), 101);
}

/// A length mismatch is `Result.err` carrying the actual length, and the
/// out-of-range read through the RUNTIME form (`get_at`) is `Result.err`
/// carrying the handle (never a lost slice). Both errors are turned into
/// distinct negative answers so a wrong arm cannot pass as the right one.
const SLICE_ERRORS: &str = r#"
use init::view {Slice}

def run (xs : List I64) : I64 :=
    match Slice.of_list xs 2 {
        Result.ok s => let _ := Slice.free s in 0 - 1,
        Result.err e => match Slice.of_list [7, 8] 2 {
            Result.ok s => match Slice.get_at s 5 {
                Result.ok p => match p {
                    Pair.pair _v s1 => let _ := Slice.free s1 in 0 - 2,
                },
                Result.err s1 => let _ := Slice.free s1 in e.actual,
            },
            Result.err _e2 => 0 - 3,
        },
    }

def main : I64 := run [1, 2, 3]
"#;

#[test]
fn slice_reports_a_length_mismatch_and_keeps_the_handle() {
  // `[1, 2, 3]` against index 2 is a mismatch with actual = 3.
  assert_eq!(as_i64(&run(SLICE_ERRORS)), 3);
}
