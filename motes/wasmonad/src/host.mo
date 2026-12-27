/// The host capability surface: default-deny, and the two profiles'
/// known function imports.
///
/// A module's imports are its entire interface to the host, so this list IS
/// the security policy. An import the chosen config does not name is a link
/// error, never a silent stub. There is no filesystem, network or process
/// capability in Phase 3-5; only stdio, a seeded clock/random and exit.
use std::list {}

pub type WvHostConfig {
    /// Resolve nothing (the library default).
    wv_host_deny,
    /// `wasi_snapshot_preview1`: stdio, args/environ, a seeded clock/random,
    /// and `proc_exit`.
    wv_host_wasi (argv : List String) (stdin : List U8) (seed : I64),
    /// The web profile's `monad` imports (stdio and a clock).
    wv_host_web (argv : List String) (stdin : List U8) (seed : I64),
}

/// The default-deny config.
pub def wv_host_default : WvHostConfig := WvHostConfig.wv_host_deny

def wv_in_list (name : String) (names : List String) : Bool :=
    match names {
        List.empty => false,
        List.cons x rest => if String.beq x name then true else wv_in_list name rest,
    }

def wv_wasi_names : List String := [
    "fd_write", "fd_read", "fd_close", "fd_fdstat_get", "fd_seek", "proc_exit",
    "clock_time_get", "random_get", "args_sizes_get", "args_get",
    "environ_sizes_get", "environ_get", "sched_yield",
]

def wv_web_names : List String := [
    "write_stdout", "write_stderr", "read_stdin", "now_ms",
]

/// Consume-and-return variant of the query below: the caller threads the
/// config through so its binder is used once (the affine rule).
/// `WvHostConfig` carries lists, so it is not `Copy`.
pub def wv_host_known_own (cfg : WvHostConfig) (module_name : String) (field_name : String)
    : Pair Bool WvHostConfig :=
    match cfg {
        WvHostConfig.wv_host_deny => Pair.pair false WvHostConfig.wv_host_deny,
        WvHostConfig.wv_host_wasi argv stdin seed =>
            Pair.pair
                (Bool.and (String.beq module_name "wasi_snapshot_preview1")
                    (wv_in_list field_name wv_wasi_names))
                (WvHostConfig.wv_host_wasi argv stdin seed),
        WvHostConfig.wv_host_web argv stdin seed =>
            Pair.pair
                (Bool.and (String.beq module_name "monad") (wv_in_list field_name wv_web_names))
                (WvHostConfig.wv_host_web argv stdin seed),
    }

/// Does `cfg` offer `module_name`.`field_name`? Default-deny: anything not
/// listed above, or any module other than the profile's, is refused.
pub def wv_host_known (cfg : WvHostConfig) (module_name : String) (field_name : String)
    : Bool :=
    match wv_host_known_own cfg module_name field_name {
        Pair.pair known _rest => known,
    }

/// The host's observable state, threaded through execution. Output is
/// buffered (so execution stays pure and deterministic); the binary writes it
/// once at the end. Input is supplied up front. The clock and random are
/// seeded rather than read from the OS.
pub struct WvHostModel {
    stdout : List U8,
    stderr : List U8,
    stdin : List U8,
    stdin_pos : I64,
    clock_ns : I64,
    random_state : I64,
    argv : List String,
}

pub def wv_host_model (cfg : WvHostConfig) : WvHostModel :=
    match cfg {
        WvHostConfig.wv_host_deny =>
            let h : WvHostModel :=
                { stdout := List.empty, stderr := List.empty, stdin := List.empty,
                    stdin_pos := 0i64, clock_ns := 0i64, random_state := 1i64,
                    argv := List.empty } in
            h,
        WvHostConfig.wv_host_wasi argv stdin seed =>
            let h : WvHostModel :=
                { stdout := List.empty, stderr := List.empty, stdin := stdin,
                    stdin_pos := 0i64, clock_ns := seed, random_state := seed,
                    argv := argv } in
            h,
        WvHostConfig.wv_host_web argv stdin seed =>
            let h : WvHostModel :=
                { stdout := List.empty, stderr := List.empty, stdin := stdin,
                    stdin_pos := 0i64, clock_ns := seed, random_state := seed,
                    argv := argv } in
            h,
    }

/// The buffered stdout, in write order.
pub def WvHostModel.stdout_bytes (h : WvHostModel) : List U8 :=
    List.reverse h.stdout

pub def WvHostModel.stderr_bytes (h : WvHostModel) : List U8 :=
    List.reverse h.stderr
