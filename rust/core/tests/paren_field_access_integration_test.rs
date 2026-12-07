//! `(expr).field` -- a field access on a PARENTHESIZED receiver.
//!
//! `p.x` on a plain variable parses as one dotted `NameRef::Np` path and
//! lowers to a field-access chain. Every OTHER receiver takes the ordinary
//! infix route: `.` is a precedence-12 right-associative operator, so
//! `(mk a a).x` parses as `App(App(Var(Op(".")), receiver), x)` and used to
//! fail to lower with
//!
//!   infix operator (.) has no entry in the lowering pass's infix table
//!
//! The reference compiler accepts these spellings, so the host must too
//! (AGENTS.md: the self-hosted answer is the authority). These tests pin the
//! VALUES, not just the verdict: a field access that lowers but reads the
//! wrong field would type-check perfectly.
//!
//! They run the full pipeline (check -> lower -> evaluate) through
//! `eval_core_program`, which evaluates `main`, so each fixture is a whole
//! small program ending in `def main`. That is what makes a lowering-only
//! mistake unable to pass.

use monad_core::eval_core_program;
use monad_core::term::ModulePath;

fn run(source: &str) -> monad_core::core_value::Value {
  let path = ModulePath::top("'paren_field_e2e_test");
  eval_core_program(&path, source).unwrap_or_else(|e| panic!("eval_core_program failed: {e}"))
}

fn main_i64(source: &str) -> i64 {
  let v = run(source);
  match &v {
    monad_core::core_value::Value::Lit(monad_core::core_ir::IrLit::Num(n, _)) => *n,
    other => panic!("expected `main` to yield an int literal, got {other:?}"),
  }
}

const PRELUDE: &str = r#"
struct Pt { x : I64, y : I64 }
def mk (a : I64) (b : I64) : Pt := { x := a, y := b }
"#;

/// A call result as the receiver, reading the FIRST field. The two fields hold
/// DISTINCT values (`3`, `7`) in every fixture below, which is what makes a
/// wrong-field read visible instead of coincidentally correct.
#[test]
fn paren_receiver_reads_the_named_field() {
  let src = format!("{PRELUDE}\ndef main : I64 := (mk 3 7).x\n");
  assert_eq!(main_i64(&src), 3);
}

/// The same receiver reading the OTHER field. Together with the test above this
/// proves the field NAME is used, not its position.
#[test]
fn paren_receiver_reads_the_second_field() {
  let src = format!("{PRELUDE}\ndef main : I64 := (mk 3 7).y\n");
  assert_eq!(main_i64(&src), 7);
}

/// A parenthesized binder used as the receiver (`(p).x`): the simplest form of
/// the bug, and the one that surfaced first in `motes/weaver`'s
/// `assess_tests.mo`.
#[test]
fn paren_wrapped_binder_reads_its_field() {
  let src = format!(
    "{PRELUDE}\ndef got (p : Pt) : I64 := (p).x\n\
     def main : I64 := got (mk 5 6)\n"
  );
  assert_eq!(main_i64(&src), 5);
}

/// Nested parentheses around the receiver, via a call: `((mk 3 7)).y`.
#[test]
fn doubly_parenthesized_receiver_reads_its_field() {
  let src = format!("{PRELUDE}\ndef main : I64 := ((mk 3 7)).y\n");
  assert_eq!(main_i64(&src), 7);
}

/// A CHAIN off a parenthesized receiver (`(mk_outer 9).inner.v`): the
/// right-hand side is a dotted name, so it must lower to a nested
/// field-access chain rather than a single hop.
#[test]
fn paren_receiver_supports_a_field_chain() {
  let src = r#"
struct Inner { v : I64 }
struct Outer { inner : Inner }
def mk_inner (n : I64) : Inner := { v := n }
def mk_outer (n : I64) : Outer := { inner := mk_inner n }
def main : I64 := (mk_outer 9).inner.v
"#;
  assert_eq!(main_i64(src), 9);
}

/// The plain-variable form must keep working -- it takes the OTHER lowering
/// path (`NameRef::Np`), and the new arm must not shadow it.
#[test]
fn plain_variable_field_access_still_works() {
  let src = format!(
    "{PRELUDE}\ndef got (p : Pt) : I64 := p.x\n\
     def main : I64 := got (mk 4 8)\n"
  );
  assert_eq!(main_i64(&src), 4);
}
