use canebrake::chunk {CbChunk, CbStop, cb_op_halt, cb_chunk_of_words, cb_step}

/// The one-instruction chunk a Phase-0 compile produces.
def halt_chunk : CbChunk := cb_chunk_of_words [cb_op_halt] 0i64

#[test]
def chunk_length_is_one : Bool := I64.beq (CbChunk.length halt_chunk) 1i64

#[test]
def chunk_word_is_the_opcode : Bool :=
    match CbChunk.word_at halt_chunk 0i64 {
        Option.some w => I64.beq w cb_op_halt,
        Option.none => false,
    }

#[test]
def step_halts_on_halt : Bool :=
    match cb_step halt_chunk 0i64 100i64 {
        CbStop.cb_halted _ => true,
        _ => false,
    }

#[test]
def step_with_no_fuel_stops : Bool :=
    match cb_step halt_chunk 0i64 0i64 {
        CbStop.cb_out_of_fuel => true,
        _ => false,
    }

/// `-1` is the "unlimited" sentinel a TRUSTED caller passes; it must not be
/// read as "no fuel".
#[test]
def unlimited_fuel_runs : Bool :=
    match cb_step halt_chunk 0i64 -1i64 {
        CbStop.cb_halted _ => true,
        _ => false,
    }
