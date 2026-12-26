/// `CbStop` and the Phase 0 step skeleton.
///
/// The opcode table and the chunk format live in `op.mo`, below `value.mo` in
/// the dependency order: `CbFn` carries an `Option CbChunk`, and this module
/// imports `value.mo` for `CbStop`'s payload, so the format cannot live here
/// without a module cycle. Everything this module used to define is
/// re-exported below, so existing `use lib::chunk {...}` sites are unchanged.
use lib::value {CbVal}
pub use lib::op {
    CbChunk, CbChunk.registers, CbChunk.length, CbChunk.word_at, CbChunk.name_at,
    CbChunk.string_at, cb_chunk_of_words, cb_chunk_build, cb_op_halt,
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
/// turns a runaway script into a hang rather than a diagnostic (§6.1). The
/// check is `I64.beq`/`I64.gt` rather than `I64.lte` because `lte` exists only
/// as the `BOrd` instance METHOD (`init/src/number.mo`), so a bare `I64.lte`
/// is `unknown variable`.
///
/// Phase 0's loop dispatches exactly one opcode: `halt` completes with
/// `undefined`. The shape around it -- fuel check first, then dispatch, then
/// a total answer -- is the final one. Phase 4's real step loop lives in
/// `vm.mo`; this skeleton stays as the format's smoke test.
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
