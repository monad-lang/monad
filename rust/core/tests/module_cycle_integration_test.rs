//! A module CYCLE is an ERROR in both compilers.
//!
//! This file asserted the OPPOSITE until cycles were made illegal. The history
//! matters, because "tolerate the cycle" looked reasonable and was not:
//!
//! `motes/json` used to be a genuine 2-cycle -- `json.mo` used `lib::parser`
//! for `Parser.parse`, and `json/parser.mo` used `json::json` for the
//! `Json`/`Json.Number` values it builds. The reference compiler skipped the
//! closing edge ("Circular dependency - skip to avoid infinite loop") and the
//! Rust host was brought into line with it, which is why
//! `scripts/check-corpus.sh` went from 287 errors to 0 by *allowing* the cycle.
//!
//! But a skip is not a check. The module whose edge was skipped is type-checked
//! against a PARTIALLY-BUILT dependency, so a name it needs from the other
//! side can resolve to nothing and surface later as an unrelated `unknown
//! variable`. The cycle was the defect; `json` now shares its value types
//! through `types.mo`, a leaf both sides depend on, so there is no cycle to
//! tolerate and both compilers reject one.
//!
//! `check_files` is the entry point CI's corpus sweep uses, so that is what
//! these tests drive. Each writes real modules to a temporary directory:
//! cycles are a fact about FILES, and a source string in memory cannot express
//! one.

use monad_core::check_files;
use monad_core::diag::render_diagnostic;
use std::path::{Path, PathBuf};

/// A scratch MOTE. The manifest is what makes `lib::` mean anything: it is the
/// mote's self-reference (AGENTS.md, "Motes"), rewritten to the mote-qualified
/// path at load time. Without one, `use lib::b` is reported as
/// `module not found: lib.b` -- which is exactly how the first version of
/// these fixtures failed, and it would have looked like a cycle bug.
fn scratch_dir(name: &str) -> PathBuf {
  let root = std::env::temp_dir().join(format!("monad_cycle_{}_{name}", std::process::id()));
  let _ = std::fs::remove_dir_all(&root);
  // `<root>/cyclefx/src/`, not `<root>/src/`: a `use` resolves against
  // `<search base>/<mote>/src/<module>.mo` (`ModulePath::resolve_file_path`),
  // and the search base is the entry file's parent. Laying the fixture out as
  // a bare `src/` makes `cyclefx.b` unresolvable even though `b.mo` exists --
  // the same layout `motes/json` uses (`motes/json/src/...`), one level down.
  let src = root.join("cyclefx").join("src");
  std::fs::create_dir_all(&src).expect("create scratch dir");
  std::fs::write(
    root.join("cyclefx").join("mote.toml"),
    "[mote]\nname = \"cyclefx\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[lib]\npath = \"src/lib.mo\"\n",
  )
  .expect("write mote.toml");
  src
}

fn write_module(dir: &Path, name: &str, body: &str) {
  std::fs::write(dir.join(format!("{name}.mo")), body).expect("write module");
}

/// Every diagnostic reported for any file, as one string per file, so a
/// failing assertion names what actually went wrong instead of just "1 != 0".
fn problems(dir: &Path, entry: &str) -> Vec<String> {
  // `dir` IS the mote's `src/` directory (see `scratch_dir`), so the mote's
  // OWN root is two levels up. It must be passed explicitly: `check_files`
  // derives its search base from the entry file's parent, which for an
  // absolute path is `<root>/cyclefx/src` -- and `cyclefx/src/cyclefx/b.mo`
  // is not where `b.mo` lives. The extra path supplies `<root>`, which is
  // what `ModulePath::resolve_file_path` expects.
  let mote_root = dir
    .parent()
    .and_then(Path::parent)
    .expect("mote root above src")
    .to_path_buf();
  check_files(vec![dir.join(entry)], vec![mote_root])
    .expect("check_files must return a report")
    .iter()
    .filter(|r| !r.diagnostics.is_empty())
    .map(|r| {
      format!(
        "{}: {}",
        r.path.display(),
        r.diagnostics
          .iter()
          .map(|d| render_diagnostic(d, None, false))
          .collect::<Vec<_>>()
          .join("; ")
      )
    })
    .collect()
}

/// `a` uses `b`, `b` uses `a`: rejected, and the message says so.
#[test]
fn test_module_cycle_is_rejected() {
  let dir = scratch_dir("two_module");
  write_module(
    &dir,
    "a",
    "use lib::b {B.bump}\n\npub def A.base : I64 := 1\n\npub def A.total : I64 := B.bump A.base\n",
  );
  write_module(
    &dir,
    "b",
    "use lib::a {A.base}\n\npub def B.bump (n : I64) : I64 := n + A.base\n",
  );
  let failures = problems(&dir, "a.mo");
  assert!(
    failures.iter().any(|f| f.contains("module cycle")),
    "a module cycle must be reported as one; got: {failures:?}"
  );
}

/// Entering from a hub that imports both members must not change the verdict:
/// the cycle is a property of the reachable graph, not of the entry point.
#[test]
fn test_module_cycle_is_rejected_from_a_hub() {
  let dir = scratch_dir("hub");
  write_module(
    &dir,
    "a",
    "use lib::b {B.bump}\n\npub def A.total : I64 := B.bump\n",
  );
  write_module(
    &dir,
    "b",
    "use lib::a {A.total}\n\npub def B.bump : I64 := A.total\n",
  );
  write_module(
    &dir,
    "hub",
    "pub use lib::a {A.total}\npub use lib::b {B.bump}\n",
  );
  let failures = problems(&dir, "hub.mo");
  assert!(
    failures.iter().any(|f| f.contains("module cycle")),
    "a cycle entered from a hub must still be rejected; got: {failures:?}"
  );
}

/// The guard that keeps this from being too strict: ordinary DAG SHARING is
/// not a cycle. `top` uses `left` and `right`, and both use `shared`; nothing
/// uses itself, so this must check clean.
///
/// This is the case a naive "already seen => cycle" check breaks, because
/// `shared` is legitimately reached twice.
#[test]
fn test_shared_dependency_is_not_a_cycle() {
  let dir = scratch_dir("diamond");
  write_module(&dir, "shared", "pub def S.n : I64 := 7\n");
  write_module(
    &dir,
    "left",
    "use lib::shared {S.n}\n\npub def L.n : I64 := S.n\n",
  );
  write_module(
    &dir,
    "right",
    "use lib::shared {S.n}\n\npub def R.n : I64 := S.n\n",
  );
  write_module(
    &dir,
    "top",
    "use lib::left {L.n}\nuse lib::right {R.n}\n\npub def T.n : I64 := L.n + R.n\n",
  );
  let failures = problems(&dir, "top.mo");
  assert!(
    failures.is_empty(),
    "a diamond dependency is not a cycle and must check; got: {failures:?}"
  );
}

/// A genuine error in a module is still reported, so rejection did not become
/// "stop checking the bodies".
#[test]
fn test_a_real_error_is_still_reported() {
  let dir = scratch_dir("real_error");
  write_module(
    &dir,
    "a",
    "/// `undefined_name` resolves to nothing.\npub def A.total : I64 := undefined_name\n",
  );
  let failures = problems(&dir, "a.mo");
  assert!(
    failures.iter().any(|f| f.contains("undefined_name")),
    "an unknown name must still be an error; got: {failures:?}"
  );
}
