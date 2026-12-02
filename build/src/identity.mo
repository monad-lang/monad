/// The compiler's own identity, as a cache key ingredient.
///
/// This is the input that is easiest to get wrong and worst to get wrong.
/// A cache key that does not pin WHICH COMPILER produced a result will
/// hand back a stale answer the first time the compiler changes, and
/// "the compiler changed" is the normal state of this repository.

use std::sha256 {Sha256.hash}
use sys::sys {Sys.readlink}
use build::hash {Build.file_digest_with, Build.probe_digest_tool, DigestTool}

/// The absolute path of the running binary, or `none` where the procfs
/// entry does not exist -- Darwin has no `/proc` at all.
///
/// `none` is a real answer and not a failure: the caller's job is to turn
/// it into "the cache is off", never into a weaker key.
///
/// `/proc/self/exe` is legible as `self` only because THIS is the process
/// reading it: `Sys.readlink` is a `readlink(2)` inside the compiler, so
/// `self` is the compiler. The previous implementation spawned
/// `readlink -f /proc/<pid>/exe` through a shell, which is exactly why it
/// had to spell the pid out -- under `Proc.capture` the SHELL resolves
/// `self`, and would have reported its own path instead. Reading it
/// natively drops that subprocess from every compiler invocation, and
/// `readlink -f`'s symlink resolution with it: `/proc/self/exe` is
/// already absolute and final, so `-f` had nothing left to resolve.
///
/// `Sys.readlink` is `readlink(2)` -- UNRESOLVED -- so for a deleted or
/// replaced executable it answers `/path/to/exe (deleted)` where `-f` used
/// to fail the resolve. That is not a weakened key: the path is only ever
/// an ARGUMENT to the digest, never a key component, and the shell open of
/// `"... (deleted)"` fails, which `compiler_digest_with` turns into the
/// same "cache disabled" answer `-f` produced. Stated here because it is
/// the one respect in which this is not a pure refactor.
#[partial]
pub def Build.compiler_exe_path : IO (Option String) := do {
    let r <- Sys.readlink "/proc/self/exe";
    match r {
        Result.ok path =>
            // Trim once into a named binding: `path` is an affine binder and
            // the trimmed form is what both the empty check and the caller
            // use, so reading it twice would be two uses of one binder.
            let trimmed : String := String.trim path in
            if String.is_empty trimmed
            then return Option.none
            else return (Option.some trimmed),
        // Every errno here means the same thing to the cache: no identity,
        // therefore no cache. ENOENT is the Darwin answer (no procfs at
        // all) and EACCES a hardened kernel; neither is worth telling
        // apart, because the caller cannot act on the difference.
        Result.err _ => return Option.none
    }
}

/// The digest of the compiler binary that is running right now.
///
/// `Result.err` means the cache MUST be disabled. There is deliberately
/// no fallback -- not to a timestamp, and not to `build_commit`, which is
/// the obvious wrong choice sitting right there: it is a git revision
/// baked in at LINK time (`-DMONAD_BUILD_COMMIT`, runtime/src/runtime.c;
/// `option_env!` for the Rust host), so editing `lang/` and rebuilding
/// produces a binary reporting the SAME revision, because the commit has
/// not moved -- only the working tree has. That is precisely the
/// development loop, so a key built on it would serve stale results
/// exactly when it matters most. `build_commit` keeps its real job,
/// stamping a revision into linked output (`llvm/src/link.mo`'s
/// `build_commit_define`), and stays out of the cache key.
///
/// "Only cache safe and expensive work" applied to its own prerequisite:
/// where safety is unavailable, the answer is no cache.
#[partial]
pub def Build.compiler_digest_with (tool : DigestTool) : IO (Result String String) := do {
    let p <- Build.compiler_exe_path;
    match p {
        Option.none => return (err Build.no_exe_path_error),
        Option.some path => Build.file_digest_with tool path
    }
}

def Build.no_exe_path_error : String :=
    "cannot identify the running compiler: /proc/<pid>/exe is unreadable (no procfs -- Darwin, or a sandbox). The build cache is DISABLED rather than keyed on build_commit, which is a link-time git revision and would not change when an uncommitted compiler edit is rebuilt."

/// Probe a digest tool, then digest the running binary.
#[partial]
pub def Build.compiler_digest : IO (Result String String) := do {
    let t <- Build.probe_digest_tool;
    match t {
        err m => return (err m),
        ok tool => Build.compiler_digest_with tool
    }
}

// ─── The link stamp, as a cache-key ingredient ───
//
// `monad build` links with `-DMONAD_BUILD_COMMIT`, and `llvm/src/link.mo`'s
// `build_commit_define` takes that value from `$MONAD_BUILD_COMMIT` when it
// is set, falling back to the compiler's own baked revision. The ENV
// override is the half the compiler digest cannot see: the same binary,
// same sources, same flags, linked with two different values, produces two
// different binaries -- so an artifact cached under one stamp must not be
// served under the other.
//
// When the variable is unset the ingredient is unchanged, because the fall
// back is the running compiler, whose digest is already in the key. That
// keeps every existing store entry valid.

/// `$MONAD_BUILD_COMMIT`, trimmed, or `""`.
#[partial]
def Build.build_commit_override : IO String := do {
    let v <- IO.get_env "MONAD_BUILD_COMMIT";
    match v {
        Option.none => return "",
        Option.some s => return (String.trim s)
    }
}

/// The compiler identity a CACHE KEY is built from: the running binary's
/// digest, folded with `$MONAD_BUILD_COMMIT` when that is set.
///
/// `compiler_digest_with` stays what its own comment says it is -- the
/// binary's bytes -- and this is the key-facing composition, so nothing
/// that merely wants to identify the compiler gets the stamp folded in by
/// accident.
///
/// `$MONAD_FEATURES` is folded the same way: it changes which `#[cfg]`
/// declarations load (`lang/src/cfg.mo`), so a feature-on build must not
/// be served a feature-off artifact. Manifest `[features]` defaults need
/// nothing here: the manifests are already in the closure digest.
#[partial]
pub def Build.compiler_key_with (tool : DigestTool) : IO (Result String String) := do {
    let stamp <- Build.build_commit_override;
    let features <- Build.features_override;
    let ownership <- Build.ownership_override;
    let optimization <- Build.opt_override;
    let gpu <- Build.gpu_override;
    let d <- Build.compiler_digest_with tool;
    match d {
        err e => return (err e),
        ok h =>
            return
                (ok
                    (Build.fold_key_stamp
                        (Build.fold_key_stamp
                            (Build.fold_key_stamp
                                (Build.fold_key_stamp
                                    (Build.fold_key_stamp h stamp) features)
                                ownership)
                            optimization)
                        gpu))
    }
}

/// `h` unchanged for an empty stamp, so an unset variable keeps every
/// existing store entry valid.
pub def Build.fold_key_stamp (h : String) (stamp : String) : String :=
    if String.is_empty stamp then h else Sha256.hash (String.concat h (String.concat "\n" stamp))

/// `$MONAD_FEATURES`, trimmed and tagged, or `""`. The tag keeps a feature
/// list from ever hashing like a `MONAD_BUILD_COMMIT` value.
#[partial]
def Build.features_override : IO String := do {
    let v <- IO.get_env "MONAD_FEATURES";
    match v {
        Option.none => return "",
        Option.some s =>
            let t : String := String.trim s in
            if String.is_empty t then return "" else return (String.concat "features=" t)
    }
}

/// `$MONAD_GPU_CHIP`, trimmed and tagged, or `""`. A GPU build links a
/// different kernel object (PTX plus the driver shim) than the same sources
/// built for the CPU, so the store must not serve one for the other. The tag
/// keeps it from hashing like a commit, a feature list or an ownership mode.
///
/// The explicit `monad build --gpu-chip` flag is folded by `input_hash`
/// instead (its caller has the value); `gc` and `store verify` recompute
/// keys from the environment, so a store shared across invocations should
/// export this variable rather than rely on the flag.
def Build.gpu_override : IO String := do {
    let v <- IO.get_env "MONAD_GPU_CHIP";
    match v {
        Option.none => return "",
        Option.some s =>
            let t : String := String.trim s in
            if String.is_empty t then return "" else return (String.concat "gpu=" t)
    }
}

/// The same tag for an EXPLICIT chip (the flag), or `""`.
pub def Build.gpu_stamp (chip : Option String) : String := match chip {
    Option.none => "",
    Option.some c =>
        let t : String := String.trim c in
        if String.is_empty t then "" else String.concat "gpu=" t,
}

/// `$MONAD_OWNERSHIP`, trimmed and tagged, or `""`. Ownership mode changes
/// which allocations are `malloc`-backed and which drop calls are emitted,
/// so an artifact built with it must never be served to (or from) a default
/// build. The tag keeps it from hashing like a commit or feature list.
#[partial]
def Build.ownership_override : IO String := do {
    let v <- IO.get_env "MONAD_OWNERSHIP";
    match v {
        Option.none => return "",
        Option.some s =>
            let t : String := String.trim s in
            if String.is_empty t || String.beq t "0" then return "" else return (String.concat "ownership=" t)
    }
}

/// `$MONAD_OPT_LEVEL`, trimmed and tagged, or `""`. The optimization level
/// changes the generated object and the runtime object, so an artifact built
/// at one level must not be served for another. Unset keeps every existing
/// store entry valid (the default level is part of the compiler digest).
def Build.opt_override : IO String := do {
    let v <- IO.get_env "MONAD_OPT_LEVEL";
    match v {
        Option.none => return "",
        Option.some s =>
            let t : String := String.trim s in
            if String.is_empty t then return "" else return (String.concat "opt=" t)
    }
}
