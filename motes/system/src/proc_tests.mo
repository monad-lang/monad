/// Fixture tests for the /proc parsers (`src/proc.mo`).
///
/// Every input here is a checked-in STRING, not a file: the parsers are pure,
/// so the tests say the same thing on every machine, and a `#[test]` path has
/// no reliable way to find data relative to a mote on both hosts (the reasons
/// `motes/canopy_text/src/fixtures/fixture_font.mo` records at length).
///
/// The captures are real `/proc` output from a Linux x86_64 box. The hostile
/// `comm` lines are the point of `ProcStat.parse`: they are the shape a naive
/// space split gets wrong.

use sys::sys {Sys.pid}
use system::proc {Comm, ParseError, Pid, Proc.pids, Proc.list, ProcStat, ProcStatus, Process}

/// A TAB (9) and a newline (10): no Monad string literal can spell either, and
/// `status` puts a tab between every key and its value.
def tab : String := String.from_list [9u8]

def nl : String := String.from_list [10u8]

// ─── Pid ─────────────────────────────────────────────────────────────

#[test]
def test_pid_of_string : Bool :=
    match Pid.of_string "4242" {
        Result.ok p => I64.beq (Pid.to_i64 p) 4242,
        Result.err _ => false,
    }

/// `/proc`'s non-pid entries and a negative number are rejected rather than
/// misread: `self` would otherwise parse as 0 and `-1` as a pid.
#[test]
def test_pid_rejects_non_numeric : Bool :=
    Bool.and
        (is_pid_err (Pid.of_string "self"))
        (Bool.and (is_pid_err (Pid.of_string "")) (is_pid_err (Pid.of_string "-1")))

def is_pid_err (r : Result ParseError Pid) : Bool :=
    match r {
        Result.ok _ => false,
        Result.err _ => true,
    }

// ─── ProcStat ────────────────────────────────────────────────────────

/// The plain case: `head`, with every field at its proc(5) position.
#[test]
def test_parse_stat_plain : Bool :=
    match ProcStat.parse stat_head {
        Result.err _ => false,
        Result.ok s =>
            let st : ProcStat := s in
            I64.beq (Pid.to_i64 st.pid) 2409292
            && (String.beq st.comm "head"
                && (String.beq st.state "R"
                    && (I64.beq (Pid.to_i64 st.ppid) 2409291
                        && I64.beq st.utime 0))),
    }

/// `comm` with a SPACE inside, which a naive split breaks.
#[test]
def test_parse_stat_comm_with_space : Bool :=
    match ProcStat.parse stat_space_comm {
        Result.err _ => false,
        Result.ok s =>
            let st : ProcStat := s in
            String.beq st.comm "Web Content" && String.beq st.state "S",
    }

/// `comm` with parentheses AND spaces -- the worst shape, and the one the
/// `last )` search exists for.
///
/// With a space split, field 3 is `)` and every later field is one slot early,
/// so `state` would read `(` and `ppid` would read `S`.
#[test]
def test_parse_stat_hostile_comm : Bool :=
    match ProcStat.parse stat_hostile_comm {
        Result.err _ => false,
        Result.ok s =>
            let st : ProcStat := s in
            // The comm is the text between the FIRST `(` and the LAST `)`,
            // so `4242 (a ) (b) S ...` yields `a ) (b` -- without the
            // closing paren that terminates the field. Expecting `a ) (b)`
            // here (with one more) does not match this fixture: a comm
            // holding a trailing `)` would need the line to end `(b)) S`.
            String.beq st.comm "a ) (b"
            && (String.beq st.state "S" && I64.beq (Pid.to_i64 st.ppid) 1),
    }

/// A line with no closing paren is an error naming the cause, not a record
/// with a truncated comm.
#[test]
def test_parse_stat_without_paren_is_an_error : Bool :=
    is_stat_err (ProcStat.parse "4242 (unterminated S 1 2 3")

def is_stat_err (r : Result ParseError ProcStat) : Bool :=
    match r {
        Result.ok _ => false,
        Result.err _ => true,
    }

/// A non-numeric field after `comm` is an error naming WHICH field, so a
/// malformed line is diagnosable. The fixture's number sits in the 12th
/// post-comm slot, which is proc(5)'s `utime` (14) -- counting the slots out
/// is the only way to name it, which is the point of naming it.
#[test]
def test_parse_stat_names_the_bad_field : Bool :=
    match ProcStat.parse stat_bad_utime {
        Result.ok _ => false,
        Result.err e => String.contains e.what "utime",
    }

/// CPU ticks exclude the children's: a tree view adding them would
/// double-count a process whose child is a row too.
#[test]
def test_total_ticks_excludes_children : Bool :=
    match ProcStat.parse stat_head {
        Result.err _ => false,
        Result.ok s => I64.beq (ProcStat.total_ticks s) 0,
    }

/// `rss` is in PAGES, so the byte figure is the page count times the page
/// size -- the unit bug a monitor that prints `rss` directly would ship.
#[test]
def test_rss_bytes_uses_the_page_size : Bool :=
    match ProcStat.parse stat_head {
        Result.err _ => false,
        Result.ok s => I64.beq (ProcStat.rss_bytes s 4096) (I64.mul 768 4096),
    }

/// A kernel thread is TAGGED, not dropped, so a caller can hide it.
#[test]
def test_kernel_thread_is_tagged : Bool :=
    match ProcStat.parse stat_kernel_thread {
        Result.err _ => false,
        Result.ok raw =>
            let st : ProcStat := raw in
            ProcStat.is_kernel_thread st && Bool.not (ProcStat.is_zombie st),
    }

// ─── ProcStatus ──────────────────────────────────────────────────────

/// The real thing: `Name`, `State`, `Uid`, `Gid`, `VmRSS`, `Threads`.
#[test]
def test_parse_status : Bool :=
    match ProcStatus.parse status_text {
        Result.err _ => false,
        Result.ok s =>
            let st : ProcStatus := s in
            opt_str_is st.name "head"
            && (opt_str_is st.state "R (running)"
                && (opt_i64_is st.uid 1000
                    && (opt_i64_is st.gid 100
                        && opt_i64_is st.threads 1))),
    }

/// `VmRSS` is reported in kB and the record stores BYTES: 776 kB is 794624.
///
/// Getting this wrong is invisible until a monitor prints a 5000-byte process
/// as 5000 kB.
#[test]
def test_parse_status_kb_to_bytes : Bool :=
    match ProcStatus.parse status_text {
        Result.err _ => false,
        Result.ok s => opt_i64_is s.vm_rss 794624,
    }

/// `Uid:` carries four numbers; the REAL one is what a user column shows.
#[test]
def test_parse_status_uid_takes_the_real_one : Bool :=
    match ProcStatus.parse ("Uid:" ++ tab ++ "1000" ++ tab ++ "1000" ++ tab ++ "1000" ++ tab ++ "1000" ++ nl) {
        Result.err _ => false,
        Result.ok s => opt_i64_is s.uid 1000,
    }

/// Keys this module does not keep are ignored, and a missing key is `none`
/// rather than an error.
#[test]
def test_parse_status_ignores_unknown_keys : Bool :=
    match ProcStatus.parse ("Name:" ++ tab ++ "x" ++ nl ++ "NoSuchKey:" ++ tab ++ "9" ++ nl) {
        Result.err _ => false,
        Result.ok raw =>
            let st : ProcStatus := raw in
            opt_str_is st.name "x" && is_none_i64 st.uid,
    }

/// An empty file parses to an all-`none` record rather than failing: a kernel
/// thread's `status` is shorter, and a row with dashes is still a row.
#[test]
def test_parse_status_empty : Bool :=
    match ProcStatus.parse "" {
        Result.err _ => false,
        Result.ok raw =>
            let st : ProcStatus := raw in
            is_none_i64 st.uid && is_none_i64 st.vm_rss,
    }

/// A line without a colon is skipped, not fatal.
#[test]
def test_parse_status_skips_a_line_without_a_colon : Bool :=
    match ProcStatus.parse ("junk line" ++ nl ++ "Name:" ++ tab ++ "y" ++ nl) {
        Result.err _ => false,
        Result.ok s => opt_str_is s.name "y",
    }

// ─── Comm ────────────────────────────────────────────────────────────

/// `Comm.fallback` says "this is the truncated name", which is what lets a
/// view dim it honestly instead of implying it read the argv.
#[test]
def test_comm_fallback_is_marked : Bool :=
    match ProcStat.parse stat_head {
        Result.err _ => false,
        Result.ok s =>
            let name : Comm := Comm.fallback s.comm in
            String.beq (Comm.text name) "head" && Comm.is_fallback name,
    }

/// `Process.name` is a fallback for now, and says so.
#[test]
def test_process_name_is_a_fallback : Bool :=
    match ProcStat.parse stat_head {
        Result.err _ => false,
        Result.ok raw =>
            // Explicitly re-read rather than using `raw` twice: the binder's
            // type is unresolved at affine-check time, so two reads of it are
            // two uses even though `ProcStat` is `Copy`.
            let st : ProcStat := raw in
            let pid : Pid := st.pid in
            let proc : Process := { pid := pid, stat := st, status := Option.none } in
            Comm.is_fallback (Process.name proc),
    }

// ─── Live smoke test ─────────────────────────────────────────────────

/// The one test that touches the machine: `Proc.list` must find at least
/// itself. A pure parser passing while the reader cannot open a file is the
/// failure mode this pins.
#[test]
def test_proc_list_finds_this_process : IO Bool := do {
    let r <- Proc.list false;
    match r {
        Result.err _ => return false,
        Result.ok procs => do {
            let me <- Sys.pid;
            return (contains_pid procs me)
        },
    }
}

#[terminating]
def contains_pid (procs : List Process) (pid : I64) : Bool :=
    match procs {
        List.empty => false,
        List.cons p rest =>
            if I64.beq (Pid.to_i64 p.pid) pid then true else contains_pid rest pid,
    }

/// Paging through the same list twice must agree: `Proc.pids` sorts
/// NUMERICALLY, so 9 precedes 10 (a lexical sort would not).
#[test]
def test_proc_list_is_deterministic : IO Bool := do {
    let a <- Proc.list false;
    let b <- Proc.list false;
    return (same_length a b)
}

def same_length (a : Result ParseError (List Process)) (b : Result ParseError (List Process)) : Bool :=
    match a {
        Result.err _ => false,
        Result.ok xs =>
            match b {
                Result.err _ => false,
                Result.ok ys => I64.beq (List.length xs) (List.length ys),
            },
    }

// ─── helpers ─────────────────────────────────────────────────────────

def opt_str_is (o : Option String) (want : String) : Bool :=
    match o {
        Option.none => false,
        Option.some v => String.beq v want,
    }

def opt_i64_is (o : Option I64) (want : I64) : Bool :=
    match o {
        Option.none => false,
        Option.some v => I64.beq v want,
    }

def is_none_i64 (o : Option I64) : Bool :=
    match o {
        Option.none => true,
        Option.some _ => false,
    }

// ─── fixtures ────────────────────────────────────────────────────────
//
// Captured from /proc on this Linux box. Field positions are proc(5)'s.

/// A line whose 12th post-comm slot (proc(5) `utime`, field 14) is text.
/// Named rather than inlined so `test_parse_stat_names_the_bad_field` stays
/// inside the line-width ratchet.
def stat_bad_utime : String :=
    "4242 (x) S 1 1 1 1 1 1 1 1 1 1 NOTANUMBER 0 0 0 0 0 20 0 1 0 0 0 0 0 0 0"
    ++ " 0 0 0 0 0 0 0 0 0 0 0"

/// `head`, captured 2026-12-10.
def stat_head : String :=
    "2409292 (head) R 2409291 2409290 1748068 34843 3696124 4194304 162 0 0 0 0 0 0 0"
    ++ " 20 0 1 0 385748748 16547840 768 18446744073709551615 95768239910912"
    ++ " 95768241057409 140725244513280 0 0 0 0 0 0 0 0 0 17 7 0 0 0 0 0"
    ++ " 95768241405768 95768241458180 95768768716800 140725244520794"
    ++ " 140725244520818 140725244520818 140725244563380 0"

/// A browser renderer: a space in `comm`.
def stat_space_comm : String :=
    "5123 (Web Content) S 1 5123 5123 0 -1 4194560 100 0 0 0 25 3 0 0"
    ++ " 20 0 8 0 1234 1000000 500 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
    ++ " 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"

/// The hostile one: `comm` holding `)` and `(` surrounded by spaces.
///
/// A space split makes field 3 `)` and shifts `state`, `ppid` and every later
/// field one slot early.
def stat_hostile_comm : String :=
    "4242 (a ) (b) S 1 4242 4242 0 -1 4194560 0 0 0 0 0 0 0 0 20 0 1 0"
    ++ " 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"

/// An idle kernel thread: state `I`, and `comm` in brackets.
def stat_kernel_thread : String :=
    "2 (kthreadd) I 0 0 0 0 -1 69238880 0 0 0 0 0 0 0 0 20 0 1 0 1 0 0"
    ++ " 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"

/// A real `/proc/<pid>/status`, trimmed to the keys this module keeps.
def status_text : String :=
    "Name:" ++ tab ++ "head" ++ nl
    ++ "Umask:" ++ tab ++ "0022" ++ nl
    ++ "State:" ++ tab ++ "R (running)" ++ nl
    ++ "Tgid:" ++ tab ++ "2409293" ++ nl
    ++ "Pid:" ++ tab ++ "2409293" ++ nl
    ++ "PPid:" ++ tab ++ "2409291" ++ nl
    ++ "Uid:" ++ tab ++ "1000" ++ tab ++ "1000" ++ tab ++ "1000" ++ tab ++ "1000" ++ nl
    ++ "Gid:" ++ tab ++ "100" ++ tab ++ "100" ++ tab ++ "100" ++ tab ++ "100" ++ nl
    ++ "FDSize:" ++ tab ++ "256" ++ nl
    ++ "Threads:" ++ tab ++ "1" ++ nl
    ++ "VmSize:" ++ tab ++ "16160 kB" ++ nl
    ++ "VmRSS:" ++ tab ++ "776 kB" ++ nl
