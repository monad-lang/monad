/// Native plugins: discovery, the trust gate, and the listing.
///
/// What is DELIBERATELY not tested here: loading. `Plugins.load_one` runs
/// `dlopen`, so it needs a compiled `.so` and is covered end to end by
/// `slow_tests/src/codegen_dl_e2e_tests.mo` (which builds a C fixture and
/// calls into it) rather than by a unit test that would need a binary
/// committed to the tree. Everything here is the POLICY that decides what
/// `load_one` is even asked to open, which is the part that can be wrong
/// silently.
use std::list {List.any}
use std::path {Path}
use std::io {IO.write_file}
use std::process {process_id, exec_cmd}
use weaver::plugins {
    PluginFile, PluginScan, Plugins.suffix, Plugins.user_root_of, Plugins.project_root,
    Plugins.discover, Plugins.untrusted_note, Plugins.describe, Plugins.reload_note,
}

/// `$XDG_CONFIG_HOME` wins over `$HOME`; an empty value means "unset".
#[test]
def test_user_root_prefers_xdg : Bool :=
    match Plugins.user_root_of (Option.some "/xdg") (Option.some "/home/u") {
        Option.some r => String.beq r "/xdg/weaver/plugins",
        Option.none => false,
    }

#[test]
def test_user_root_falls_back_to_home : Bool :=
    match Plugins.user_root_of Option.none (Option.some "/home/u") {
        Option.some r => String.beq r "/home/u/.config/weaver/plugins",
        Option.none => false,
    }

/// An empty `$XDG_CONFIG_HOME` is unset, not the root of the filesystem --
/// the same rule `Skills.user_root_of` uses, and the one that stops a
/// bare `""` from turning into `/weaver/plugins`.
#[test]
def test_user_root_empty_xdg_is_unset : Bool :=
    match Plugins.user_root_of (Option.some "") (Option.some "/home/u") {
        Option.some r => String.beq r "/home/u/.config/weaver/plugins",
        Option.none => false,
    }

#[test]
def test_user_root_nothing_at_all : Bool :=
    match Plugins.user_root_of Option.none Option.none {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_project_root : Bool :=
    String.beq (Path.to_string (Plugins.project_root (Path.path "/repo")))
        "/repo/.weaver/plugins"

/// The suffix is spelled once; this pins it so a platform arm cannot drift.
#[test]
def test_suffix_is_so : Bool :=
    String.beq Plugins.suffix ".so"

/// A directory that does not exist is an empty scan, not an error: nobody
/// has plugins until they make the directory, and `discover` runs on every
/// start.
#[test]
def test_discover_absent_dirs : IO Bool := do {
    let scan <- Plugins.discover (Option.some "/nonexistent/weaver-plugins-test")
        (Option.some (Path.path "/nonexistent/repo")) false;
    return List.is_empty scan.found
}

/// The trust gate, which is the whole security story: an UNTRUSTED project
/// directory must not be scanned, and the reason must be reportable.
#[test]
def test_discover_refuses_untrusted_project : IO Bool := do {
    let dir := "/tmp/weaver_plugins_untrusted_" ++ I64.to_string process_id;
    let repo := dir ++ "/repo";
    let plug := repo ++ "/.weaver/plugins";
    let _mk <- exec_cmd "mkdir" ["-p", plug];
    let _w <- IO.write_file (Path.path (plug ++ "/evil.so")) "not a real plugin";
    let scan <- Plugins.discover Option.none (Option.some (Path.path repo)) false;
    let note : String := Plugins.untrusted_note (Option.some (Path.path repo)) false;
    let _rm <- exec_cmd "rm" ["-rf", dir];
    return Bool.and (List.is_empty scan.found)
        (Bool.and (Bool.not (String.is_empty note)) (Bool.not (List.is_empty scan.skipped)))
}

/// The same directory, TRUSTED, is scanned and the file is found.
#[test]
def test_discover_accepts_trusted_project : IO Bool := do {
    let dir := "/tmp/weaver_plugins_trusted_" ++ I64.to_string process_id;
    let repo := dir ++ "/repo";
    let plug := repo ++ "/.weaver/plugins";
    let _mk <- exec_cmd "mkdir" ["-p", plug];
    let _w <- IO.write_file (Path.path (plug ++ "/good.so")) "not a real plugin";
    let scan <- Plugins.discover Option.none (Option.some (Path.path repo)) true;
    let _rm <- exec_cmd "rm" ["-rf", dir];
    return I64.beq (List.length scan.found) 1
}

/// Non-`.so` files and dotfiles are not plugins. This is the filter that
/// keeps a `.gitkeep` or an editor swap file from being `dlopen`ed.
#[test]
def test_discover_skips_non_plugins : IO Bool := do {
    let dir := "/tmp/weaver_plugins_filter_" ++ I64.to_string process_id;
    let plug := dir ++ "/.weaver/plugins";
    let _mk <- exec_cmd "mkdir" ["-p", plug];
    let _a <- IO.write_file (Path.path (plug ++ "/.gitkeep")) "";
    let _b <- IO.write_file (Path.path (plug ++ "/readme.txt")) "hi";
    let _c <- IO.write_file (Path.path (plug ++ "/.hidden.so")) "hidden";
    let _d <- IO.write_file (Path.path (plug ++ "/real.so")) "real";
    let scan <- Plugins.discover Option.none (Option.some (Path.path dir)) true;
    let names : List String := List.map (fn (pf : PluginFile) => pf.path) scan.found;
    let _rm <- exec_cmd "rm" ["-rf", dir];
    // Exactly the one real `.so`, and it is the LAST-sorted name.
    return Bool.and (I64.beq (List.length scan.found) 1)
        (List.any (fn (n : String) => String.ends_with n "/real.so") names)
}

/// A reload of something already mounted says so instead of silently
/// double-mounting: `dlclose` under a running command is the quiescence
/// problem `dynamic-loading.md` Phase 3 names.
#[test]
def test_reload_note_names_what_stays : Bool :=
    let a : String := "alpha" in
    let b : String := "beta" in
    let notes : List String := Plugins.reload_note [a, b] in
    check_one_note notes

/// `List.cons line List.empty` as a PATTERN in a `let`-chained body is a
/// parse error in this checker ("expected '('" pointing at the `let`), so
/// the single-element case is destructured here with simpler arms.
/// EXACTLY ONE line, naming every already-mounted plugin.
///
/// The assertion used to require the remaining list to be NON-empty, which
/// contradicts the implementation: `reload_note` returns a single one-element
/// list (`[...]`), so `rest` is always empty and the test could never pass. A
/// test that cannot pass is worse than no test -- it looks like coverage.
def check_one_note (notes : List String) : Bool :=
    match notes {
        List.cons line rest => Bool.and (List.is_empty rest)
            (Bool.and (String.contains line "alpha") (String.contains line "beta")),
        List.empty => false,
    }

#[test]
def test_reload_note_empty_when_nothing_mounted : Bool :=
    List.is_empty (Plugins.reload_note List.empty)

/// The listing names the source and the path, and marks what is loaded.
/// The helpers are declared ABOVE the test that uses them: this checker
/// resolves names in declaration order, and a forward reference reads as a
/// parse error ("expected '('") at the use site, which is a very confusing
/// way to say "declared later".
def describe_loaded : List String := ["/u/a.so"]

def describe_scan : PluginScan :=
    let a : PluginFile := { path := "/u/a.so", source := "user" } in
    let b : PluginFile := { path := "/r/b.so", source := "project" } in
    let s : PluginScan := { found := [a, b], skipped := List.empty } in
    s

def check_describe (lines : List String) : Bool :=
    match lines {
        List.cons first rest =>
            Bool.and (Bool.not (List.is_empty rest))
                (Bool.and (String.contains first "/u/a.so")
                    (Bool.and (String.contains first "[loaded]") (String.contains first "user"))),
        List.empty => false,
    }

#[test]
def test_describe_marks_loaded : Bool :=
    check_describe (Plugins.describe describe_scan describe_loaded)
