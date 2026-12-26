/// The pipeline seam: source in, a `Chunk`, then a `CbStop`.
///
/// This module is what the phases attach to, and it exists in Phase 0 with
/// nothing in it on purpose. `cb_compile` is `String -> Result CbError
/// CbProgram` and `cb_run` is `CbProgram -> IO CbStop`; a caller writes
/// against those two signatures today and does not change when Phase 1 fills
/// `cb_compile` with a lexer and Phase 2 fills it with a parser.
///
/// ## Fuel is a host decision, and the default is finite
///
/// `cb_run` takes a `CbHost`, and the host carries the step budget. The
/// default (`cb_host_deny`) has no clock, no input and no output, which is
/// what makes the differential harness deterministic (plan §7): the same
/// program run twice from the same realm produces the same bytes because
/// there is nothing else it could depend on.
use std::io {IO.println}
use lib::error {
    CbError, CbErrorKind, CbSpan, cb_error, CbError.render, CbError.render_message,
}
use lib::chunk {CbChunk, CbStop, cb_op_halt, cb_chunk_of_words, cb_step}
use lib::value {CbVal}
use lib::lexer {cb_lex}
use lib::token {CbTok}
use lib::parse {cb_parse_tokens}
use lib::ast {CbScript, CbScript.render}
use lib::interp {
    CbExit, CbExit.value, CbExit.threw, CbExit.output, CbExit.out_of_fuel, CbExit.broke,
    cb_interp_script,
}
use lib::compile {cb_compile_script}
use lib::vm {cb_vm_script}

/// Everything that can perform an effect, as a record. A host that omits a
/// field cannot be handed a program that uses it: this is the capability
/// seam, and the default is DENY (every field a no-op).
///
/// The fields are functions rather than an abstract `Host` class because a
/// host adapter is a value the embedder constructs and passes; there is no
/// ambient authority anywhere for a script to reach.
pub struct CbHost {
    /// `console.log` and friends. Buffered by a test host, so a test asserts
    /// on bytes rather than on a terminal. This is the program's STDOUT.
    write_stdout : String -> IO Unit,
    /// Diagnostics: an uncaught throw, exhausted fuel, a trap. Kept apart from
    /// `write_stdout` because it is a different stream in every real engine: `node
    /// fixture.js` prints the program's output on stdout and its own complaint on
    /// stderr, so a differential harness that compared stdout would compare a
    /// program's bytes against a diagnosis of the same program. §8's comparison
    /// reads stdout, so the two must not share a writer.
    write_stderr : String -> IO Unit,
    /// One line of stdin, or `none` at end of input.
    read_line : Unit -> IO (Option String),
    /// Milliseconds since an arbitrary epoch. A denying host answers `0`.
    now_ms : Unit -> IO I64,
    /// The step budget. `-1` means unlimited, and only a trusted caller
    /// passes it: an unlimited default turns a runaway script into a hang
    /// instead of a diagnostic (§6.1).
    fuel_steps : I64,
}

/// A host is read by several stages (`cb_run` reads the budget,
/// `cb_run_reporting` reads both the budget and the writer), and every field
/// is a function or an integer, so sharing one is honest.
pub instance Copy CbHost {
    def copy (h : CbHost) : Pair CbHost CbHost := Pair.pair h h
}

pub def CbHost.write (h : CbHost) (s : String) : IO Unit := h.write_stdout s

/// A diagnostic line. Separate from `CbHost.write` so a caller cannot mistake the
/// two streams: `announce` is the only reader.
pub def CbHost.diagnose (h : CbHost) (s : String) : IO Unit := h.write_stderr s

pub def CbHost.fuel (h : CbHost) : I64 := h.fuel_steps

/// Nothing: no output, no input, no clock, a FINITE budget.
pub def cb_host_deny : CbHost :=
    { write_stdout := fn (_s : String) => IO.pure unit,
        write_stderr := fn (_s : String) => IO.pure unit,
        read_line := fn (_u : Unit) => IO.pure Option.none,
        now_ms := fn (_u : Unit) => IO.pure 0i64,
        fuel_steps := 10000000i64 }

/// A host that writes to stdout and inherits a finite budget: what the
/// `canebrake` binary runs with.
///
/// Diagnostics go to STDERR, which is what makes §8's comparison meaningful: the
/// fixture harness diffs stdout against `node fixture.js`, and a diagnosis is not
/// program output. `IO.println` on the diagnostic path would put `uncaught number`
/// in the same stream as the program's own `console.log`, so a program that threw
/// would look like one that printed the word "uncaught".
pub def cb_host_stdout (fuel : I64) : CbHost :=
    { write_stdout := fn (s : String) => cb_write_raw s,
        write_stderr := fn (s : String) => IO.write_stderr s,
        read_line := fn (_u : Unit) => IO.pure Option.none,
        now_ms := fn (_u : Unit) => IO.pure 0i64,
        fuel_steps := fuel }

/// Write the program's output VERBATIM.
///
/// `IO.write_stdout`, not `IO.println`: the captured text already carries its newlines
/// (`heap.mo`'s `cb_store_output_text` terminates every line), so `println` added a
/// second one and every fixture ended with a blank line that Node does not print.
/// `IO.println` also splits on an empty string, so a single write cannot be spelled
/// with it.
def cb_write_raw (text : String) : IO Unit :=
    cb_write_raw_if text (String.is_empty text)

def cb_write_raw_if (text : String) (empty : Bool) : IO Unit :=
    if empty then IO.pure unit else IO.write_stdout text

/// A compiled program: the realm-level chunk plus the source it came from,
/// kept for diagnostics (a runtime error renders a `line:column` from it).
/// The AST is CARRIED rather than discarded: a later phase walks it, and re-parsing
/// to recover it would make the parse a cost paid twice per program. The chunk and the
/// script coexist because the chunk is what runs today and the script is what the next
/// phase compiles.
pub struct CbProgram {
    chunk : CbChunk,
    script : CbScript,
    source : String,
}

pub def CbProgram.chunk (p : CbProgram) : CbChunk := p.chunk

pub def CbProgram.script (p : CbProgram) : CbScript := p.script

pub def CbProgram.source (p : CbProgram) : String := p.source

/// Source -> a program, or a positioned error.
///
/// Phase 0 parses nothing, so this cannot fail: it returns a one-instruction
/// chunk (`halt`) and the source it was given. That is not a stub in the
/// sense of `unimplemented` -- it is a TOTAL function with the final
/// signature, which is what lets the caller, the binary, the tests and the
/// harness be written and green before the lexer exists.
pub def cb_compile (source : String) : IO (Result CbError CbProgram) :=
    IO.pure (cb_compile_pure source)

/// The compile pipeline, as a PURE function.
///
/// It is pure because every stage is: the lexer reads a `Buf U8` through `Shared`
/// and allocates token payloads through the ungated `_own` surface, and the chunk
/// builder does the same. Nothing here can observe the world, so making the
/// pipeline an `IO` action would be a type-level lie that also forces every test
/// of it to be an effect.
///
/// Phase 1 checks the source's TOKENS before shaping the chunk: a program that
/// does not lex is a positioned `lex` error rather than an identity chunk, which
/// is what makes "a truncated or invalid input is a positioned error, never a
/// crash" true end to end and not only inside the lexer.
pub def cb_compile_pure (source : String) : Result CbError CbProgram :=
    match cb_lex source {
        Result.err e => Result.err e,
        Result.ok tokens => cb_compile_tokens source tokens,
    }

/// The parsed half: a source that does not parse is a positioned `parse` error here,
/// rather than at first run.
#[terminating]
def cb_compile_tokens (source : String) (tokens : List CbTok) : Result CbError CbProgram :=
    match cb_parse_tokens tokens {
        Result.err e => Result.err e,
        Result.ok script => cb_compile_ast source script,
    }

/// Build the program from a parsed AST. The chunk is still the identity chunk until a
/// later phase compiles the script.
#[terminating]
def cb_compile_ast (source : String) (script : CbScript) : Result CbError CbProgram :=
    Result.ok (cb_program_of (cb_chunk_of_words [cb_op_halt] 0i64) script source)

/// A `CbProgram` from its parts.
pub def cb_program_of (chunk : CbChunk) (script : CbScript) (source : String) : CbProgram :=
    let p : CbProgram := { chunk := chunk, script := script, source := source } in p

/// A `CbProgram` from its parts. A separate def with a DECLARED return type
/// rather than a struct literal at the construction site: a bare literal in
/// argument position can compile to garbage self-hosted (AGENTS.md's
/// "bare struct literals" note), and `Result.ok { ... }` is exactly that
/// shape.
pub def cb_program (chunk : CbChunk) (source : String) : CbProgram :=
    let empty : CbScript := { body := List.empty, span := CbSpan.zero 0i64, strict := false } in
    cb_program_of chunk empty source

/// The same, but rejecting input this phase cannot honour: a source with a
/// byte the lexer will have to handle is still accepted (Phase 0 lexes
/// nothing), so the only rejection is the empty program, which is a
/// deliberate `lex` error so the error path is exercised by a real case
/// rather than by a test-only hook.
pub def cb_compile_strict (source : String) : IO (Result CbError CbProgram) :=
    if String.is_empty source then
        IO.pure (Result.err (cb_error CbErrorKind.cb_err_lex (CbSpan.zero 0i64) "empty program"))
    else cb_compile source

/// A program -> the value it computes, or why it stopped.
///
/// The budget is read OUTSIDE the destructuring `match`: `host` is used once
/// (for its fuel) and must not be mentioned inside a match arm, where a
/// second mention is the affine error rather than a copy -- `CbHost`'s `Copy`
/// instance licenses `let` reuse, not a mention the arm binder has already
/// consumed.
/// Run a program: the bytecode VM when the WHOLE script compiles, the tree
/// interpreter otherwise. That is compile.mo's all-or-nothing rule at the
/// seam -- a script the compiler cannot cover never reaches the VM, so the
/// two engines never have to agree inside one run, only on the scripts
/// both can take.
pub def cb_run (p : CbProgram) (host : CbHost) : IO CbStop :=
    let budget : I64 := CbHost.fuel host in
    let exit : CbExit := cb_run_exit (CbProgram.script p) budget in
    IO.pure (cb_stop_of exit)

/// The engine choice, separated so a test can name each side.
def cb_run_exit (script : CbScript) (budget : I64) : CbExit :=
    match cb_compile_script script {
        Result.ok compiled => cb_vm_script compiled budget,
        Result.err _ => cb_interp_script script budget,
    }

/// The tree interpreter unconditionally: the differential and benchmark
/// legs name this to compare the two engines on the same script.
pub def cb_run_interp (p : CbProgram) (host : CbHost) : IO CbStop :=
    let budget : I64 := CbHost.fuel host in
    let exit : CbExit := cb_interp_script (CbProgram.script p) budget in
    IO.pure (cb_stop_of exit)

/// `cb_run`, rendering any failure to the host's stdout first. The binary's
/// one call: it does not need to distinguish the four answers, only to exit
/// with the right code.
pub def cb_run_reporting (p : CbProgram) (host : CbHost) : IO I64 := do {
    let stop <- cb_run_output p host;
    report_stop stop host
}

/// `cb_run_reporting` on the interpreter only (the `--interp` flag).
pub def cb_run_reporting_interp (p : CbProgram) (host : CbHost) : IO I64 := do {
    let stop <- cb_run_output_interp p host;
    report_stop stop host
}

/// Report a stop and answer its exit code. Split from `cb_run_reporting` so
/// the stop is named exactly once: `match` on it yields the code AND the
/// message, and the message is printed only when there is one.
def report_stop (stop : CbStop) (host : CbHost) : IO I64 :=
    match stop {
        CbStop.cb_halted _ => IO.pure 0i64,
        CbStop.cb_threw v => announce host (String.concat "uncaught " (CbVal.type_of v)) 5i64,
        CbStop.cb_out_of_fuel => announce host "out of fuel" 6i64,
        CbStop.cb_trapped msg => announce host (String.concat "trap: " msg) 1i64,
    }

/// Say one diagnostic line, then answer `code`.
///
/// The write goes to the host's STDERR (`CbHost.diagnose`), not its stdout: a
/// diagnostic is not program output, and §8's differential harness compares the
/// program's stdout against Node's. A `do` block's last statement has to be the
/// `return`, so the write is bound to `_`.
def announce (host : CbHost) (line : String) (code : I64) : IO I64 := do {
    let _w <- CbHost.diagnose host (String.concat line "\n");
    return code
}

/// The interpreter's answer as the `CbStop` a caller already understands.
///
/// The four answers line up one-for-one, which is why the interpreter reports them the
/// way it does: a normal completion is `cb_halted` with the program's completion value,
/// an uncaught throw is `cb_threw`, exhausted fuel is `cb_out_of_fuel` (NOT a throw,
/// per §6.1 law J6), and an engine failure is `cb_trapped`.
pub def cb_stop_of (exit : CbExit) : CbStop :=
    cb_stop_of_if exit

def cb_stop_of_if (exit : CbExit) : CbStop :=
    if exit.out_of_fuel then CbStop.cb_out_of_fuel
    else cb_stop_of_broke exit

def cb_stop_of_broke (exit : CbExit) : CbStop :=
    match CbExit.broke exit {
        Option.some msg => CbStop.cb_trapped msg,
        Option.none => cb_stop_of_threw exit,
    }

def cb_stop_of_threw (exit : CbExit) : CbStop :=
    match CbExit.threw exit {
        Option.some v => CbStop.cb_threw v,
        Option.none => CbStop.cb_halted (CbExit.value exit),
    }

/// A program's answer AND everything it printed, as one value.
///
/// `CbStop` deliberately does not carry the output: it is the interpreter's VERDICT, and a
/// consumer that wants the verdict alone (the `canebrake` binary's exit code) should not be
/// handed a `String` it ignores. A host that needs both -- a browser applying the operations
/// a page's script declared before it threw -- would otherwise have to run the program
/// twice, or reach into the store. This is that pair.
pub struct CbRunOut {
    stop : CbStop,
    printed : String,
}

pub def CbRunOut.stop (r : CbRunOut) : CbStop := r.stop

pub def CbRunOut.printed (r : CbRunOut) : String := r.printed

/// A program -> its stop and its captured output, with NO host and NO IO.
///
/// This is the embedding seam `javascript-engine.md` S7.1 asks for: the interpreter is
/// total, so a host that supplies its own effects can run a script as an ordinary pure
/// function and read both halves of the answer. Understory's script stage is that host --
/// it is a `Document -> Document` transition, so it must not be an `IO` action, and this is
/// what lets it stay one.
///
/// `cb_run_output` is this plus the writing; the two exist so that neither has to guess
/// which half a caller wanted.
pub def cb_run_pure (p : CbProgram) (fuel : I64) : CbRunOut :=
    let exit : CbExit := cb_interp_script (CbProgram.script p) fuel in
    let out : CbRunOut := { stop := cb_stop_of exit, printed := CbExit.output exit } in
    out

/// Run a program and write what it printed to the host's stdout, then report the stop.
///
/// The interpreter CAPTURES `console.log`'s output in the store (`heap.mo`), so draining
/// it is the host's job and this is the one place it happens. The bytes are written
/// before the stop is reported, because a program that throws still printed.
pub def cb_run_output (p : CbProgram) (host : CbHost) : IO CbStop := do {
    let budget := CbHost.fuel host;
    let exit : CbExit := cb_run_exit (CbProgram.script p) budget;
    let _w <- cb_write_output host (CbExit.output exit);
    return (cb_stop_of exit)
}

/// `cb_run_output` on the interpreter only: the `--interp` flag and the
/// benchmark legs name this to time the two engines on one script.
pub def cb_run_output_interp (p : CbProgram) (host : CbHost) : IO CbStop := do {
    let budget := CbHost.fuel host;
    let exit : CbExit := cb_interp_script (CbProgram.script p) budget;
    let _w <- cb_write_output host (CbExit.output exit);
    return (cb_stop_of exit)
}

/// Write captured output, one `write` per line already newline-terminated. The text
/// arrives with its newlines, so this is one call: a host that buffers gets one
/// buffer, not one per line.
def cb_write_output (host : CbHost) (text : String) : IO Unit :=
    cb_write_output_if host text (String.is_empty text)

def cb_write_output_if (host : CbHost) (text : String) (empty : Bool) : IO Unit :=
    if empty then IO.pure unit else CbHost.write host text
