// The ISA mote root: bare `use isa` resolves here.
//
// A0/A1 surface: the pure word model (`lib::word`) and the RV64 machine
// model (`lib::rv64`, landing with A1). The tests live in `src/*_tests.mo`,
// deliberately NOT re-exported here -- a `#[test]` inside a hub-re-exported
// file is undiscoverable (AGENTS.md).
pub use lib::word {
    Word, word_of_bits,
    nat_to_word, word_to_nat, word_replicate,
    word_beq, word_lt, word_slt, word_sign,
    word_add, word_sub, word_neg,
    word_and, word_or, word_xor, word_not,
    word_shl, word_shr, word_sar,
    word_take, word_drop, word_slice, word_cat, word_bit,
}

// A1: the RV64 machine model. Exported for the tests and the A2 harness.
pub use lib::rv64 {
    RV64State, RV64Inst, RV64Halt, RV64Process,
    rv64_state_mk, rv64_state_zero,
    rv64_decode, rv64_step, rv64_run, rv64_run_halt,
    rv64_reg, rv64_pc, rv64_mem_read, rv64_expect,
    rv64_load, rv64_load_bytes, rv64_write_byte, rv64_set_pc, rv64_set_reg,
    rv64_proc_mk, rv64_proc_zero, rv64_proc_step, rv64_proc_run_halt,
    rv64_proc_reg, rv64_proc_output, rv64_proc_output_beq, rv64_proc_expect,
}

// A5 remainder: ELF loading -- pure, over the parsed record and the
// file bytes; the native-backed parse path stays at the caller.
// Generalized at A4.2: load_elf is machine-parameterized, the wrappers
// build each machine's state.
pub use lib::elf_load {
    load_elf, rv64_load_elf, x86_load_elf,
}

// A4.1: the x86-64 machine model. Exported for the tests and the
// A4.2 harness.
pub use lib::x86 {
    X86State, X86Inst, X86Halt, X86Flags, X86RM, X86Src, X86Process,
    x86_state_mk, x86_state_zero, x86_flags_mk,
    x86_decode, x86_step, x86_run, x86_run_halt,
    x86_reg, x86_rip, x86_flags, x86_mem_read, x86_expect,
    x86_load_bytes, x86_set_rip, x86_set_reg,
    x86_proc_mk, x86_proc_zero, x86_proc_step, x86_proc_run_halt,
    x86_proc_reg, x86_proc_output, x86_proc_output_beq, x86_proc_expect,
}
