use canebrake::chunk {CbChunk, CbStop, cb_op_halt, cb_chunk_of_words, cb_step}
use canebrake::pipeline {CbProgram, CbProgram.source, cb_compile_pure}
use canebrake::error {CbError, CbError.exit_code}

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

// ─── Phase 1: the pipeline lexes before it shapes a chunk ───

/// A program that does not lex is a POSITIONED `lex` error out of `cb_compile`,
/// not an identity chunk. This is what makes Phase 1's gate ("a truncated or
/// invalid input is a positioned error, never a crash") hold end to end.
#[test]
def test_compile_reports_a_lex_error : Bool :=
    match cb_compile_pure "\"unterminated" {
        Result.err e => I64.beq (CbError.exit_code e) 2i64,
        Result.ok _ => false,
    }

/// A well-formed program still compiles to the identity chunk, so Phase 0's
/// pipeline shape survives Phase 1.
#[test]
def test_compile_accepts_a_well_formed_program : Bool :=
    match cb_compile_pure "var x = 1 + 2;" {
        Result.err _ => false,
        Result.ok p => String.beq (CbProgram.source p) "var x = 1 + 2;",
    }

/// An empty source is a legal (if useless) program: the lexer answers one EOF
/// token, so the pipeline accepts it.
#[test]
def test_compile_accepts_an_empty_source : Bool :=
    match cb_compile_pure "" {
        Result.err _ => false,
        Result.ok _ => true,
    }
