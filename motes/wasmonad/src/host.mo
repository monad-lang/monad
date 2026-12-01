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

#[terminating]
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

/// Does `cfg` offer `module_name`.`field_name`? Default-deny: anything not
/// listed above, or any module other than the profile's, is refused.
pub def wv_host_known (cfg : WvHostConfig) (module_name : String) (field_name : String)
    : Bool :=
    match cfg {
        WvHostConfig.wv_host_deny => false,
        WvHostConfig.wv_host_wasi _ _ _ =>
            Bool.and (String.beq module_name "wasi_snapshot_preview1")
                (wv_in_list field_name wv_wasi_names),
        WvHostConfig.wv_host_web _ _ _ =>
            Bool.and (String.beq module_name "monad") (wv_in_list field_name wv_web_names),
    }
