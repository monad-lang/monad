/// The native floor: four flag-multiplexed syscall families (`sys_int`,
/// `sys_str`, `sys_stat` and the `sys_dir_*` trio). Everything above them
/// is pure Monad, so the C stays syscall-shaped and the parsing is testable.
///
/// Payloads are `String`/`I64` only, by design: `ByteBuf` lives in `std`,
/// and `sys` may depend on `init` alone. A call that would naturally fill an
/// out-parameter therefore returns its fields packed as text and the Monad
/// side splits them.
///
/// Failure is `-errno` in the `I64` shape and `Result.err errno` in the
/// `String` shapes; `SysError.of_errno` (`errno.mo`) maps it.
///
/// Package-private rather than `priv` on purpose: `priv` is module-only, and
/// the wrappers in `sys/src/sys.mo` are a different module. `lib.mo` does
/// NOT glob this file, so nothing here is reachable from outside `sys`.
///
/// WIRED in both backends: `rust/core/src/core_native.rs` (the interpreter's
/// `exec_native` arms), `runtime/src/platform_posix.c` (the C), and
/// `codegen/src/natives.mo` (`native_runtime_fn_name` plus the
/// `runtime_declarations` entry, which is an EXPLICIT list -- a `mk_decl`
/// binding that is not named there is dead). `wasm_os_only_natives` gates
/// all six on wasm.

/// Integer syscalls. `op` selects the call; unused arguments are 0.
///   0 getpid    1 getppid   2 getuid    3 geteuid
///   4 kill(pid, signal)    5 getpriority(who)
///   6 setpriority(who, prio)
///   7 sysconf(a: 0 CLK_TCK, 1 PAGESIZE, 2 NPROCESSORS_ONLN)
#[native "sys_int"]
def sys_int (op : I64) (a : I64) (b : I64) : RawIO I64

/// String-shaped syscalls. `arg` is a path, a uname field name or a
/// variable name.
///   0 readlink(path)           -- the target, not resolved
///   1 uname(field)             -- "sysname" | "release" | "machine" | "nodename"
///   2 getenv(name)
///   3 read_small(path)         -- open/read-to-EOF/close, for /proc and /sys
///                                 files, which stat() as size 0
/// `Result.err errno` on failure.
#[native "sys_str"]
def sys_str (op : I64) (arg : String) : RawIO (Result I64 String)

/// `stat` fields packed as space-separated decimal words:
///   0 stat(path)     -> "mode size mtime"
///   1 lstat(path)    -> the same, without following a symlink
///   2 statvfs(path)  -> "bsize frsize blocks bfree bavail files ffree"
/// `Result.err errno` on failure; `not_found` is a missing path, which is
/// exactly what `file_exists`/`is_dir` turn into `false`.
#[native "sys_stat"]
def sys_stat (op : I64) (path : String) : RawIO (Result I64 String)

/// A directory stream. Compiled, the value IS the `DIR*`; interpreted, it
/// is a slot in the evaluator's directory registry -- the same opaque-word
/// trick `FdStream` and `Child` use, but `#[opaque]`: unlike those two, the
/// witness here is unreferenceable, so source cannot forge a handle that
/// `sys_dir_close` would hand to `closedir`. Close it on every path that
/// opened it; an open stream holds a descriptor.
#[opaque]
pub type Dir {
    dir_witness
}

/// A `Dir` is an opaque DESCRIPTOR: the value IS the open stream, so
/// duplicating it names the SAME one. That is the category `FdStream`,
/// `Child`, `ByteBuf` and `Channel` are already in (`std/src/stream.mo`,
/// `std/src/process.mo`, `init/src/bytebuf.mo`), and it is what makes
/// `Sys.list_dir`'s "iterate, then close" expressible: those are two uses of
/// one binder, and under memory-rules M1 that needs the handle to be `Copy`.
/// The close CONSUMES the stream at run time; a stale copy is not readable.
pub instance Copy Dir {
    def copy (d : Dir) : Pair Dir Dir := Pair.pair d d
}

/// `opendir(path)`; the ok payload is the stream.
#[native "sys_dir_open"]
def sys_dir_open (path : String) : RawIO (Result I64 Dir)

/// The next entry name. The OK PAYLOAD IS EMPTY at the end of the stream --
/// POSIX never yields an empty name -- so `Sys.list_dir`'s loop stops on it
/// rather than on an errno that cannot exist. `.` and `..` never appear.
#[native "sys_dir_next"]
def sys_dir_next (d : Dir) : RawIO (Result I64 String)

/// `closedir`; `0` or `-errno`, the `I64` shape `sys_int` uses.
#[native "sys_dir_close"]
def sys_dir_close (d : Dir) : RawIO I64
