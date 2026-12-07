//! A module CYCLE must type-check, because the reference compiler accepts one.
//!
//! `lang/src/module.mo`'s `extract_all_dependencies_go` skips a module that is
//! already on its `visiting` stack and carries on, so `monad check` accepts a
//! genuine `a` using `b` using `a`. The Rust host used to fail it with
//! "module cycle detected". That divergence is not academic: `motes/json` is
//! exactly that shape -- `json.mo` uses `lib::parser` for `Parser.parse`, and
//! `json/parser.mo` uses `json::json` for the `Json`/`Json.Number` values it
//! builds -- so `scripts/check-corpus.sh` reported 287 errors across the
//! corpus, all of them that one cycle.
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
  let results =
    check_files(vec![dir.join(entry)], vec![mote_root]).expect("check_files must return a report");
  results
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

/// `a` uses `b`, `b` uses `a`. Both must check: the back-edge resolves against
/// `a`'s already-parsed form, exactly as the reference's `visiting`-stack skip
/// leaves it.
#[test]
fn test_module_cycle_checks_like_the_reference() {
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
    failures.is_empty(),
    "a module cycle must check like the reference; got: {failures:?}"
  );
}

/// The cycle may also be entered from a hub that imports both members, which is
/// how `motes/json` is laid out (`lib.mo` re-exports `json.parser` and
/// `json.json`). Entering from either member must not change the verdict.
#[test]
fn test_module_cycle_checks_from_a_hub() {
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
    failures.is_empty(),
    "a cycle entered from a hub must check; got: {failures:?}"
  );
}

/// The allowance must not become a hole: a genuine error in a cycle member is
/// still reported. This is the guard that keeps the fix from being "stop
/// checking cycles".
#[test]
fn test_a_cycle_member_with_a_real_error_still_fails() {
  let dir = scratch_dir("error_in_cycle");
  write_module(
    &dir,
    "a",
    "use lib::b {B.bump}\n\npub def A.total : I64 := B.bump\n",
  );
  write_module(
    &dir,
    "b",
    "use lib::a {A.total}\n\n/// `undefined_name` resolves to nothing, so this member is broken even\n/// though the cycle itself is legal.\npub def B.bump : I64 := undefined_name\n",
  );
  // Check the BROKEN member, not its partner. Neither compiler surfaces a
  // dependency's body error while checking a file that merely imports it --
  // `monad check a.mo` reports 0 errors here too, because `b`'s bodies are not
  // re-type-checked as part of `a`'s check. Asserting on `a.mo` would have
  // asserted something the reference does not do either, which is how this
  // test failed its first time.
  let failures = problems(&dir, "b.mo");
  assert!(
    failures.iter().any(|f| f.contains("undefined_name")),
    "an unknown name inside a cycle member must still be an error; got: {failures:?}"
  );
  // ...and the partner must still check clean, so the error is `b`'s own and
  // not a cycle artefact.
  assert!(
    problems(&dir, "a.mo").is_empty(),
    "the cycle itself must not add errors to the healthy member"
  );
}
