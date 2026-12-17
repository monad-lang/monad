/// Terminal control: exactly one native, `term_ctl`, an I64-in/I64-out
/// dispatch on the terminal (the `proc_read`/`proc_wait` merge pattern --
/// one entry point, one flag argument). Everything a caller builds on top
/// (ANSI strings, layouts, widgets) stays pure Monad in the user-facing
/// mote (`motes/tui`), so a compiled program's terminal behavior is
/// inspectable by reading one file.
///
/// Why this lives in the core floor rather than in `motes/tui`, where it
/// started: `term_ctl` is a `#[native]`, and a native is a claim about the
/// compiler's own runtime -- `codegen/src/natives.mo` names the
/// `monad_term_ctl` symbol and `runtime/src/platform_posix.c` defines it.
/// That table is shared by every program the compiler builds, so only the
/// motes that own it (`init`, `std`, `sys`, and the compiler itself) may
/// declare a `#[native]`; a library mote reaching the runtime must go
/// through one of them. `sys` is the honest owner for a POSIX terminal
/// call -- `sys/lib.mo` already listed `term` as a planned floor module.
///
/// The RawIO/IO split AGENTS.md documents: the native is declared at the
/// `RawIO` level and a caller's wrappers build the user-facing `IO` type
/// with `IO.mk`, keeping the C/Rust side a raw payload producer.
///
/// WIRED in both backends: `codegen/src/natives.mo` (`native_runtime_fn_name`
/// plus its `runtime_declarations` entry), `runtime/src/platform_posix.c`
/// (the C), and `rust/core/src/core_native.rs` (the interpreter).

/// The one terminal-control native. `op`:
///   0 -- enter cbreak mode on stdin (1 on success; 0 when stdin is not
///        a tty, degrading instead of failing so tests never need a pty)
///   1 -- restore the terminal mode op 0 replaced (same result encoding)
///   2 -- the terminal size packed as `rows * 65536 + cols`; ioctl
///        TIOCGWINSZ on stdin then stdout, then the `COLUMNS`/`LINES`
///        environment variables, then 24x80
///   3 -- wait for stdin to become readable for up to `arg`
///        milliseconds (1 readable, 0 timed out, -1 error; readable at
///        EOF too -- pair with a read that returns "" to detect
///        closure; a NEGATIVE `arg` blocks indefinitely, poll(2)'s own
///        convention, which is how an app opts out of ticks). This is
///        the tick source: an app asks for input with a timeout, and
///        the timeout is the frame clock.
/// Any other op yields -1. `arg` is ignored by ops 0-2.
///
/// `pub` (not `priv`) so a mote outside `sys` can call it, and NOT
/// `pub use`d from `sys/lib.mo`: it is a runtime primitive, not part of
/// the `Sys` surface an application is meant to build on.
#[native "term_ctl"]
pub def term_ctl (op : I64) (arg : I64) : RawIO I64
