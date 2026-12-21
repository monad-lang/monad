/// `Chunk`: one compiled function body, as a flat instruction stream.
///
/// The format is deliberately flat and unboxed (plan §5.2): a chunk is a
/// `Buf I64` of OPCODES with their operands inline, not an ADT matched by
/// constructor. That is what makes the step loop one dispatch chain instead
/// of one allocation per instruction, and it is why `Chunk` is a STABLE
/// public format -- every tier above 0 consumes it (§6.2), so the JIT's
/// emitter can be replaced without changing what the engine means.
///
/// ## Built through the pure `_own` surface
///
/// A chunk is built by a compiler, not by an `IO` action, so the builder is
/// pure: `Buf.new_i64_own` and `Buf.set_i64_own` consume and return the
/// handle, which is both the affine-clean spelling and the O(1) one (§5.3).
/// The `IO`-typed twins would force every chunk construction into `IO` for
/// no reason -- a fresh buffer is not observable.
///
/// ## What Phase 0 is
///
/// `compile` and `run` are total and identity-shaped: what arrives is what
/// leaves. The point is that the PIPELINE exists and is total, so Phase 1's
/// lexer and Phase 2's parser have somewhere to attach. `cb_op_halt` is the
/// only opcode, and `CbStop.cb_halted` is the only answer a chunk of it
/// produces.
use std::buf {Buf}
use init::shared {Shared}
use lib::value {CbVal}

/// The opcode table. Numbers, never strings, and never renumbered: a chunk
/// outlives the binary that wrote it (§6.2 makes the format public).
pub def cb_op_halt : I64 := 0i64

/// A compiled function body: opcode/operand words, and a register count.
pub struct CbChunk {
    /// The instruction stream. `Shared` because a chunk is read, never
    /// mutated, and several frames may be inside one at once (recursion).
    code : Shared (Buf I64),
    /// How many registers a frame for this chunk needs.
    registers : I64,
}

pub def CbChunk.registers (c : CbChunk) : I64 := c.registers

/// How many words the stream holds.
pub def CbChunk.length (c : CbChunk) : I64 :=
    match c {
        { code, .. } => Shared.read code (fn buf => Buf.length buf)
    }

/// The word at `pc`, or `none` past the end.
pub def CbChunk.word_at (c : CbChunk) (pc : I64) : Option I64 :=
    match c {
        { code, .. } =>
            Shared.read code (fn buf =>
                if Bool.or (I64.lt pc 0i64) (Bool.not (I64.lt pc (Buf.length buf)))
                then Option.none
                else Option.some (Buf.get_i64 buf pc)),
    }

/// Build a chunk from a word list: the one place a chunk's buffer is written.
///
/// The length comes off `Clone.clone words` because a parameter is affine:
/// `List.length words ... words` is two uses, and `Clone.clone` is the
/// sanctioned way to inspect a value you are about to move (AGENTS.md's
/// affine quick reference). Cloning a `List I64` copies the spine, so this
/// is O(n) in the cell count either way -- and the fill below is O(n) too.
pub def cb_chunk_of_words (words : List I64) (registers : I64) : CbChunk :=
    let words2 := words in
    let n : I64 := List.length words2 in
    let buf : Buf I64 := Buf.new_i64_own n in
    let filled : Buf I64 := cb_chunk_fill words2 buf 0i64 in
    let c : CbChunk := { code := Shared.of filled, registers := registers } in
    c

/// Write each word and thread the handle on. `List.length` is a field read,
/// so a chunk of `n` words is exactly `n` stores.
#[terminating]
def cb_chunk_fill (words : List I64) (buf : Buf I64) (i : I64) : Buf I64 :=
    match words {
        List.empty => buf,
        List.cons w rest => cb_chunk_fill rest (Buf.set_i64_own buf i w) (i + 1i64),
    }

// ─── execution: the four answers ───

/// Why execution stopped.
///
/// `cb_halted` is a completion; `cb_threw` is a JS error the program can
/// catch; `cb_out_of_fuel` is the HOST's bound, which is why it is a separate
/// answer and not a throw -- a runaway script must not be able to catch its
/// own fuel exhaustion (plan §6.1, law J6); `cb_trapped` is the engine
/// catching itself misbehaving.
pub type CbStop {
    cb_halted (value : CbVal),
    cb_threw (value : CbVal),
    cb_out_of_fuel,
    cb_trapped (msg : String)
}

/// A stop is reported and then read for its exit code, which is two uses of
/// one value; every payload is a `String`/`CbVal` (`Copy`) or nothing.
pub instance Copy CbStop {
    def copy (s : CbStop) : Pair CbStop CbStop := Pair.pair s s
}

pub def CbStop.is_halted (s : CbStop) : Bool :=
    match s {
        CbStop.cb_halted _ => true,
        _ => false,
    }

pub def CbStop.halted_value (s : CbStop) : Option CbVal :=
    match s {
        CbStop.cb_halted v => Option.some v,
        _ => Option.none,
    }

/// The exit code a host reports for this stop. `0` for a completion and the
/// `CbErrorKind` codes otherwise, so a script that throws and a script that
/// fails to parse are distinguishable from a shell.
pub def CbStop.exit_code (s : CbStop) : I64 :=
    match s {
        CbStop.cb_halted _ => 0i64,
        CbStop.cb_threw _ => 5i64,
        CbStop.cb_out_of_fuel => 6i64,
        CbStop.cb_trapped _ => 1i64,
    }

/// Run a chunk to completion under a fuel bound.
///
/// `fuel` is a step budget; `-1` means unlimited, and a host accepting
/// stranger input must pass a finite default, because an unlimited default
/// turns a runaway script into a hang instead of a diagnostic (§6.1). The
/// check is `I64.beq`/`I64.gt` rather than `I64.lte` because `lte` exists only
/// as the `BOrd` instance METHOD (`init/src/number.mo`), so a bare `I64.lte`
/// is `unknown variable`.
///
/// Phase 0's loop dispatches exactly one opcode: `halt` completes with
/// `undefined`. The shape around it -- fuel check first, then dispatch, then
/// a total answer -- is the final one, and `#[partial]` is here because
/// Phase 4's version is self-recursive over the fuel argument.
#[partial]
pub def cb_step (c : CbChunk) (pc : I64) (fuel : I64) : CbStop :=
    if Bool.not (Bool.or (I64.beq fuel -1i64) (I64.gt fuel 0i64)) then CbStop.cb_out_of_fuel
    else
        match CbChunk.word_at c pc {
            // Running off the end of a chunk is a completion, not a trap: a
            // function whose last instruction is `halt` and one that simply
            // runs out of words mean the same thing.
            Option.none => CbStop.cb_halted CbVal.cb_undefined,
            Option.some op => cb_dispatch op,
        }

/// One instruction. A pattern binder is affine (an `Option` payload is used
/// once), so the opcode is consumed here rather than tested and then reused
/// at the call site -- `cb_dispatch`'s PARAMETER may be named twice because
/// passing it in moved it.
def cb_dispatch (op : I64) : CbStop :=
    if I64.beq op cb_op_halt then CbStop.cb_halted CbVal.cb_undefined
    else CbStop.cb_trapped (cb_unknown_opcode_message op)

def cb_unknown_opcode_message (op : I64) : String :=
    String.concat "unknown opcode " (I64.to_string op)
