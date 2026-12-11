/// The /proc process parsers: pure functions over captured text, plus the thin
/// readers that fetch it.
///
/// Layering, from `plans/library-ideas/system.md`: `sys` owns the natives and
/// answers packed strings; THIS module owns the /proc grammar and answers
/// typed values; `mon` draws them. Every parser here is
/// `String -> Result ParseError T` with no IO, so the tests run over checked-in
/// fixtures and say nothing about the machine CI happens to use.
///
/// `/proc/<pid>/stat` is the reason this module exists. Its second field,
/// `comm`, is parenthesised and may itself contain spaces AND parentheses --
/// `(Web Content)`, `(a ) (b)` -- so splitting on spaces puts every later field
/// at the wrong index. The parser locates `comm` by the LAST `)` on the line
/// and reads the rest positionally from there.

use sys::sys {Sys.list_dir, Sys.read_small, Sys.pid, SysError}
use sys::text {Text.parse_i64}
use system::text {Field, Split.byte_at, Split.field, Split.key_value, Split.line_end, Split.trim_right}

/// Why a parse failed. `field` names the /proc field so a caller reporting an
/// error says which one, rather than "malformed stat".
pub struct ParseError {
    what : String
}

/// `Copy`: an error value is a pointer, and callers hold one while reporting
/// it. Same reasoning as `system::text`'s `Field`.
pub instance Copy ParseError {
    def copy (e : ParseError) : Pair ParseError ParseError := Pair.pair e e
}

def parse_error (what : String) : ParseError :=
    let e : ParseError := { what := what } in
    e

// ─── Pid ─────────────────────────────────────────────────────────────

/// A process id. A newtype, not a bare `I64`, so a function taking a pid
/// cannot be handed a ppid, an fd or a signal number.
///
/// `Copy` because a pid is a number: every reader duplicates it, which is
/// exactly what the affine rule asks a value type to license.
pub struct Pid {
    value : I64
}

pub instance Copy Pid {
    def copy (p : Pid) : Pair Pid Pid := Pair.pair p p
}

#[terminating]
def all_digits (s : String) (i : I64) : Bool :=
    let n : I64 := String.length s in
    if I64.lt i n
    then
        let b : I64 := Split.byte_at s i in
        // '0' is 48 and '9' is 57.
        if Bool.and (Bool.not (I64.lt b 48)) (I64.lt b 58)
        then all_digits s (i + 1)
        else false
    else true

/// A pid from text: non-empty and all ASCII digits, so `-1` and `self` are
/// rejected rather than misread.
pub def Pid.of_string (s : String) : Result ParseError Pid :=
    if String.is_empty s
    then Result.err (parse_error "pid: empty")
    else
        if Bool.not (all_digits s 0)
        then Result.err (parse_error "pid: not a number")
        else
            match Text.parse_i64 s {
                Result.ok v => Result.ok (mk_pid v),
                Result.err _ => Result.err (parse_error "pid: out of range"),
            }

def mk_pid (v : I64) : Pid :=
    let p : Pid := { value := v } in
    p

pub def Pid.to_i64 (p : Pid) : I64 := p.value

/// The pid of the running process, through the floor.
pub def Pid.self : IO Pid := do {
    let v <- Sys.pid;
    return (mk_pid v)
}

// ─── ProcStat ────────────────────────────────────────────────────────

/// `/proc/<pid>/stat`, the fields a monitor draws.
///
/// The field numbers are proc(5)'s 1-based ones; the comment on each says
/// which, so a reader can check them against the man page instead of counting
/// commas.
pub struct ProcStat {
    /// (1) pid.
    pid : Pid,
    /// (2) comm, WITHOUT its surrounding parentheses.
    comm : String,
    /// (3) state: R, S, D, Z, T, t, W, X, or I. A kernel thread has no more
    /// than this and `comm` in brackets; `/proc/<pid>/stat` still reports it.
    state : String,
    /// (4) ppid. The tree is built from this.
    ppid : Pid,
    /// (14) utime in clock ticks. CPU% needs this and `stime` against elapsed
    /// ticks.
    utime : I64,
    /// (15) stime in clock ticks.
    stime : I64,
    /// (16) cutime in clock ticks -- children that have been reaped.
    cutime : I64,
    /// (17) cstime in clock ticks.
    cstime : I64,
    /// (18) priority, the raw kernel value (a real-time process reads -2..-100
    /// here and a normal one 1..40, which is why `nice` is the column a
    /// monitor shows).
    priority : I64,
    /// (19) nice, in the ordinary -20..19 range.
    nice : I64,
    /// (20) num_threads.
    threads : I64,
    /// (22) starttime, in clock ticks since boot. Together with `pid` this
    /// identifies a PROCESS rather than a pid: a recycled pid has a different
    /// starttime, which is how `Sample.delta` refuses to subtract two
    /// different processes.
    starttime : I64,
    /// (23) vsize in bytes.
    vsize : I64,
    /// (24) rss in PAGES, not bytes; multiply by the page size to display.
    rss : I64
}

/// `Copy`: a stat record is an immutable value, and a view reads many of its
/// fields. Without the instance every second read is an affine over-use.
pub instance Copy ProcStat {
    def copy (s : ProcStat) : Pair ProcStat ProcStat := Pair.pair s s
}

/// Parse one `/proc/<pid>/stat` line.
///
/// The shape: `pid (comm) state ppid ...`. `comm` may contain spaces and
/// parentheses, so the field split starts from the LAST `)` on the line --
/// which is why this cannot be a plain field walk. Everything after that
/// `)` is space-separated, so the cursor resumes after it and field *n* of
/// proc(5) is read by counting from the state.
pub def ProcStat.parse (line : String) : Result ParseError ProcStat :=
    // `close`/`open` are RESERVED keywords: naming a local either one cascades
    // into a misleading `expected '('` at the NEXT declaration (AGENTS.md).
    let paren_close : I64 := String.find_last line ")" in
    if I64.lt paren_close 0
    then Result.err (parse_error "stat: no closing paren for comm")
    else
        // The comm opens at the FIRST '(' on the line, not the last " (":
        // a hostile comm can CONTAIN " (" -- `(a ) (b)` does -- so searching
        // for the later pattern lands inside the comm and yields "b". The pid
        // prefix before the first '(' never contains one, so first-paren to
        // last-paren is exactly the delimited field.
        let paren_open : I64 := first_paren line in
        if I64.lt paren_open 0
        then Result.err (parse_error "stat: no opening paren for comm")
        else
            // Trim the pid: the text before `(` is `<pid> `, WITH the
            // separating space, and `Pid.of_string` rejects a non-digit.
            let pid_text : String := Split.trim_right (String.slice line 0 paren_open) in
            // `comm` is the text BETWEEN the parentheses: it starts just
            // past the `(` and ends just before the `)`, so its length is
            // the distance between the two indices minus one. `+ 2` / `- 2`
            // drops the name's first character AND leaves the cursor one byte
            // before the space after `)`, so `Split.field` then reads a one-char
            // field there and every later field shifts by a whole slot.
            let comm : String := String.slice line (paren_open + 1) (paren_close - paren_open - 1) in
            let rest : I64 := paren_close + 1 in
            match Pid.of_string pid_text {
                Result.err e => Result.err e,
                Result.ok pid => ProcStat.parse_fields line rest pid comm,
            }

/// The fields after `comm`, read positionally from the cursor past the
/// closing paren. `state` is (3), so the offsets below are proc(5)'s numbers
/// minus three.
///
/// Written as a `do` block over `Monad (Result E)` (`init/src/prelude.mo`
/// declares the instance) rather than a nest of `match`es: the eleven numeric
/// fields each have to fail on their own, and the nested-match spelling was
/// most of a screen of pyramid whose deepest line was 277 characters wide.
/// The `do` form says the same thing once per field.
///
/// `let f := Split.field line at` and then `f.next` rather than threading the
/// cursor by hand: the same binding is re-read, which is legal because
/// `Field` is `Copy` (see its instance in `text.mo`).
def ProcStat.parse_fields (line : String) (at : I64) (pid : Pid) (comm : String) : Result ParseError ProcStat := do {
    // (3) state, then the ten fields between it and `utime`.
    let f_state := Split.field line at;
    let f_ppid := Split.field line f_state.next;
    let f_pgrp := Split.field line f_ppid.next;
    let f_session := Split.field line f_pgrp.next;
    let f_tty := Split.field line f_session.next;
    let f_tpgid := Split.field line f_tty.next;
    let f_flags := Split.field line f_tpgid.next;
    let f_minflt := Split.field line f_flags.next;
    let f_cminflt := Split.field line f_minflt.next;
    let f_majflt := Split.field line f_cminflt.next;
    let f_cmajflt := Split.field line f_majflt.next;
    // (14)-(24): every field this record keeps, in proc(5) order.
    let f_utime := Split.field line f_cmajflt.next;
    let f_stime := Split.field line f_utime.next;
    let f_cutime := Split.field line f_stime.next;
    let f_cstime := Split.field line f_cutime.next;
    let f_priority := Split.field line f_cstime.next;
    let f_nice := Split.field line f_priority.next;
    let f_threads := Split.field line f_nice.next;
    let f_itreal := Split.field line f_threads.next;
    let f_starttime := Split.field line f_itreal.next;
    let f_vsize := Split.field line f_starttime.next;
    let f_rss := Split.field line f_vsize.next;
    let ppid_v <- num "ppid" f_ppid.text;
    let utime_v <- num "utime" f_utime.text;
    let stime_v <- num "stime" f_stime.text;
    let cutime_v <- num "cutime" f_cutime.text;
    let cstime_v <- num "cstime" f_cstime.text;
    let priority_v <- num "priority" f_priority.text;
    let nice_v <- num "nice" f_nice.text;
    let threads_v <- num "threads" f_threads.text;
    let starttime_v <- num "starttime" f_starttime.text;
    let vsize_v <- num "vsize" f_vsize.text;
    let rss_v <- num "rss" f_rss.text;
    // Annotated: a bare struct literal in return position is the documented
    // miscompile (AGENTS.md "Gotchas").
    let s : ProcStat := {
        pid := pid,
        comm := comm,
        state := f_state.text,
        ppid := mk_pid ppid_v,
        utime := utime_v,
        stime := stime_v,
        cutime := cutime_v,
        cstime := cstime_v,
        priority := priority_v,
        nice := nice_v,
        threads := threads_v,
        starttime := starttime_v,
        vsize := vsize_v,
        rss := rss_v
    };
    return s
}

/// The index of the first '(' in `line`, or -1.
///
/// `String.byte_index_of` is the byte-offset search, which is what `slice`
/// wants; -1 is `find_last`'s "not found" convention, so the caller's one
/// check covers both searches.
def first_paren (line : String) : I64 :=
    match String.byte_index_of line "(" {
        Option.some i => i,
        Option.none => 0 - 1,
    }

def num (which : String) (s : String) : Result ParseError I64 :=
    match Text.parse_i64 s {
        Result.ok v => Result.ok v,
        Result.err _ => Result.err (parse_error ("stat: " ++ which ++ " is not a number")),
    }

/// Total CPU ticks: user plus system. The children's ticks are deliberately
/// EXCLUDED, because a tree view that adds them double-counts a process whose
/// child also appears as a row.
pub def ProcStat.total_ticks (s : ProcStat) : I64 := I64.add s.utime s.stime

/// Resident memory in bytes, from the page count.
pub def ProcStat.rss_bytes (s : ProcStat) (page_size : I64) : I64 := I64.mul s.rss page_size

/// A kernel thread reads `I` as its state and has no user-space mapping. Tagged
/// rather than dropped, so a caller can hide it behind a toggle instead of
/// silently reporting a smaller process count than the kernel does.
pub def ProcStat.is_kernel_thread (s : ProcStat) : Bool :=
    String.beq s.state "I"

pub def ProcStat.is_zombie (s : ProcStat) : Bool :=
    String.beq s.state "Z"

// ─── Comm ────────────────────────────────────────────────────────────

/// The best name available for a process.
///
/// `stat`'s `comm` is truncated to 15 bytes by the kernel, and `cmdline` --
/// which carries the full argv -- is NUL separated, which this floor's `String`
/// cannot hold past the first terminator (`system::text`'s header records the
/// measurement). So the fallback is `comm` itself, and the type keeps the two
/// apart so a caller can show a truncated name honestly.
pub type Comm {
    /// The full argv was available.
    argv (text : String),
    /// Only `comm` was: 15 bytes at most, and the process may have been
    /// renamed. For a kernel thread, `comm` is in brackets.
    fallback (text : String)
}

pub instance Copy Comm {
    def copy (c : Comm) : Pair Comm Comm := Pair.pair c c
}

pub def Comm.text (c : Comm) : String :=
    match c {
        Comm.argv t => t,
        Comm.fallback t => t
    }

/// Is this only the truncated `comm`? A view dims it when so.
pub def Comm.is_fallback (c : Comm) : Bool :=
    match c {
        Comm.argv _ => false,
        Comm.fallback _ => true
    }

// ─── ProcStatus ──────────────────────────────────────────────────────

/// The parts of `/proc/<pid>/status` a process table draws.
///
/// Every field is an `Option`, because a value can legitimately be absent:
/// `VmLck` and friends are missing without CONFIG_MMU accounting, and
/// `CapEff` is omitted for a kernel thread. A missing field is not an error.
pub struct ProcStatus {
    name : Option String,
    state : Option String,
    /// The real uid -- the FIRST of the four numbers, which is what a "user"
    /// column shows.
    uid : Option I64,
    gid : Option I64,
    /// `VmRSS` in bytes (the file reports kB; the parser multiplies).
    vm_rss : Option I64,
    /// `VmSize` in bytes.
    vm_size : Option I64,
    threads : Option I64
}

pub instance Copy ProcStatus {
    def copy (s : ProcStatus) : Pair ProcStatus ProcStatus := Pair.pair s s
}

/// An empty status record, the starting point for a fold over the lines.
pub def ProcStatus.empty : ProcStatus := {
    name := Option.none,
    state := Option.none,
    uid := Option.none,
    gid := Option.none,
    vm_rss := Option.none,
    vm_size := Option.none,
    threads := Option.none
}

/// Parse a whole `/proc/<pid>/status` file.
///
/// A fold over `Key:<tab>value` lines rather than a positional read: the file
/// has fifty-odd keys, they are not all present on every kernel, and their
/// ORDER is not a contract. One unparsable numeric value leaves that field
/// `none` instead of failing the whole record -- a table with one dash in it
/// is more useful than no row.
pub def ProcStatus.parse (text : String) : Result ParseError ProcStatus :=
    ProcStatus.fold_lines text 0 ProcStatus.empty

#[terminating]
def ProcStatus.fold_lines (text : String) (at : I64) (acc : ProcStatus) : Result ParseError ProcStatus :=
    let n : I64 := String.length text in
    if Bool.not (I64.lt at n)
    then Result.ok acc
    else
        let stop : I64 := Split.line_end text at in
        let next : I64 := stop + 1 in
        match Split.key_value text at {
            Option.none => ProcStatus.fold_lines text next acc,
            Option.some kv =>
                match kv {
                    Pair.pair k v => ProcStatus.fold_lines text next (ProcStatus.set acc k v),
                },
        }

/// Fold one `Key`/`value` pair in.
///
/// The keys this module keeps are matched exhaustively; everything else is
/// ignored, which is what makes the file's fifty other keys free.
def ProcStatus.set (acc : ProcStatus) (k : String) (v : String) : ProcStatus :=
    if String.beq k "Name"
    then { acc with name := Option.some v }
    else
        if String.beq k "State"
        then { acc with state := Option.some v }
        else
            if String.beq k "Uid"
            then { acc with uid := first_word_num v }
            else
                if String.beq k "Gid"
                then { acc with gid := first_word_num v }
                else
                    if String.beq k "VmRSS"
                    then { acc with vm_rss := kb_to_bytes v }
                    else
                        if String.beq k "VmSize"
                        then { acc with vm_size := kb_to_bytes v }
                        else
                            if String.beq k "Threads"
                            then { acc with threads := first_word_num v }
                            else acc

/// The first space-separated number in `v`.
///
/// `Uid:` carries four (`real effective saved fs`), and the "user" a monitor
/// shows is the real one; `VmRSS:` carries the number and a `kB` unit.
def first_word_num (v : String) : Option I64 :=
    let f : Field := Split.field v 0 in
    match Text.parse_i64 f.text {
        Result.ok n => Option.some n,
        Result.err _ => Option.none,
    }

/// `VmRSS`/`VmSize` report kB. Multiply by 1024 ONCE, here, so no caller has
/// to remember. `first_word_num` has already dropped the `kB` unit.
def kb_to_bytes (v : String) : Option I64 :=
    match first_word_num v {
        Option.none => Option.none,
        Option.some kb => Option.some (I64.mul kb 1024),
    }

// ─── Process ─────────────────────────────────────────────────────────

/// One process, as a table row.
///
/// `stat` is mandatory (it is the file the pid came from) and `status` is
/// optional, because reading it is a second file open that a caller may skip
/// when it only needs the cheap columns.
pub struct Process {
    pid : Pid,
    stat : ProcStat,
    status : Option ProcStatus
}

pub instance Copy Process {
    def copy (p : Process) : Pair Process Process := Pair.pair p p
}

pub def Process.name (p : Process) : Comm :=
    Comm.fallback p.stat.comm

// ─── The impure readers ──────────────────────────────────────────────

/// `/proc`, where every pid directory lives on the first backend.
def proc_root : String := "/proc"

/// `Sys.read_small` answers the file's text; a read failure becomes a
/// `ParseError` naming the path, since a caller has no use for the distinction
/// between "gone" and "unreadable" -- both mean "skip this pid".
pub def read_proc_file (path : String) : IO (Result ParseError String) := do {
    let r <- Sys.read_small path;
    return (file_result path r)
}

def file_result (path : String) (r : Result SysError String) : Result ParseError String :=
    match r {
        Result.ok text => Result.ok text,
        Result.err e => Result.err (parse_error ("read " ++ path ++ ": " ++ e.op)),
    }

/// A pid directory's name, if it is one.
def dir_pid (name : String) : Option Pid :=
    match Pid.of_string name {
        Result.ok p => Option.some p,
        Result.err _ => Option.none,
    }

/// Every live pid, sorted ascending.
///
/// Sorted HERE rather than left in readdir order: the order is
/// filesystem-dependent, so a compiled binary and the interpreter would
/// disagree, and `Sys.list_dir`'s own sort is on the bare names (so `10` sorts
/// before `9`); this one is numeric.
pub def Proc.pids : IO (Result ParseError (List Pid)) := do {
    let r <- Sys.list_dir proc_root;
    return (pids_of r)
}

def pids_of (r : Result SysError (List String)) : Result ParseError (List Pid) :=
    match r {
        Result.ok names => Result.ok (sort_pids (pids_in names)),
        Result.err e => Result.err (parse_error ("list /proc: " ++ e.op)),
    }

/// The pid directories among `names`, dropping `/proc`'s non-numeric entries
/// (`self`, `thread-self`, `net`, `sys`, ...).
///
/// Hand-written rather than `List.filter_map`: this stdlib has `List.filter`
/// and `List.map` but no `filter_map`, and one recursion over a few hundred
/// names is clearer than the pair.
#[partial]
def pids_in (names : List String) : List Pid :=
    match names {
        List.empty => List.empty,
        List.cons n rest =>
            match dir_pid n {
                Option.some p => List.cons p (pids_in rest),
                Option.none => pids_in rest,
            },
    }

/// Insertion sort over pids: `n` is a few hundred, it is already nearly sorted
/// because readdir returns them in inode order, and the comparison is an `I64`.
#[partial]
def sort_pids (xs : List Pid) : List Pid :=
    match xs {
        List.empty => List.empty,
        List.cons x rest => insert_pid x (sort_pids rest),
    }

#[partial]
def insert_pid (x : Pid) (sorted : List Pid) : List Pid :=
    match sorted {
        List.empty => List.cons x List.empty,
        List.cons y rest =>
            if I64.lt x.value y.value
            then List.cons x (List.cons y rest)
            else List.cons y (insert_pid x rest),
    }

/// Read one process's `stat`, and its `status` when asked.
///
/// A pid that vanished between the listing and this read answers
/// `Result.err`: that is the ordinary race (`no_such_process` in the floor's
/// terms), and a sampler skips it silently.
pub def Proc.read (pid : Pid) (with_status : Bool) : IO (Result ParseError Process) := do {
    let stat_r <- read_proc_file (stat_path pid);
    match stat_r {
        Result.err e => return (Result.err e),
        Result.ok text =>
            match ProcStat.parse text {
                Result.err e => return (Result.err e),
                Result.ok stat => do {
                    let status <- read_status pid with_status;
                    return (Result.ok (mk_process pid stat status))
                },
            },
    }
}

def mk_process (pid : Pid) (stat : ProcStat) (status : Option ProcStatus) : Process :=
    let p : Process := { pid := pid, stat := stat, status := status } in
    p

/// `status` is a second file; `false` skips it entirely, which is what makes
/// the cheap column set cheap.
pub def read_status (pid : Pid) (wanted : Bool) : IO (Option ProcStatus) := do {
    if wanted
    then do {
        let r <- read_proc_file (status_path pid);
        match r {
            Result.err _ => return Option.none,
            Result.ok text =>
                match ProcStatus.parse text {
                    Result.ok st => return (Option.some st),
                    Result.err _ => return Option.none,
                },
        }
    }
    else return Option.none
}

def stat_path (pid : Pid) : String :=
    String.concat_list [proc_root, "/", I64.to_string pid.value, "/stat"]

def status_path (pid : Pid) : String :=
    String.concat_list [proc_root, "/", I64.to_string pid.value, "/status"]

/// Every process, in pid order.
///
/// One `read` per pid: about 500 file opens per sample, which the plan's probe
/// measured. A pid that disappears mid-walk is dropped rather than failing the
/// sample -- a monitor that refuses to draw because one short-lived process
/// exited would be useless.
pub def Proc.list (with_status : Bool) : IO (Result ParseError (List Process)) := do {
    let pids_r <- Proc.pids;
    match pids_r {
        Result.err e => return (Result.err e),
        Result.ok pids => do {
            let procs <- read_each pids with_status List.empty;
            return (Result.ok procs)
        },
    }
}

#[terminating]
def read_each (pids : List Pid) (with_status : Bool) (acc : List Process) : IO (List Process) :=
    match pids {
        List.empty => IO.pure (List.reverse acc),
        List.cons p rest => do {
            let r <- Proc.read p with_status;
            match r {
                Result.ok proc => read_each rest with_status (List.cons proc acc),
                Result.err _ => read_each rest with_status acc,
            }
        },
    }
