/// Tests for the RV64 machine model (`src/rv64.mo`): hand-assembled
/// programs run on the model, with register/pc/memory asserted after the
/// run. A2 grows the QEMU differential harness; these tests pin the
/// model's own semantics first.
///
/// The encoders below are TEST-side and independent of the decoder's
/// field extraction; three of them are cross-checked against hand-computed
/// byte literals (the layout arithmetic done by hand, not by the same
/// code path), so a shared misunderstanding of the formats would have to
/// survive both.
///
/// NOT re-exported by `lib.mo` (a `#[test]` in a hub-re-exported file is
/// undiscoverable). Natives (`I64.and/shr`) are used here deliberately:
/// this file is the trusted boundary, `rv64.mo` stays pure.

use lib::word {
    Word,
    nat_to_word,
    word_beq, word_not,
    word_shl, word_or, word_cat,
}

use lib::rv64 {
    RV64State,
    rv64_state_zero, rv64_run, rv64_load,
    rv64_expect, rv64_mem_read,
}

// ── Test-side word constants and encoders ─────────────────────────────

def n8 : Nat := Nat.of_i64 8
def n32 : Nat := Nat.of_i64 32
def n64 : Nat := Nat.of_i64 64

/// Small constant words; Peano cost is O(value), so keep k small.
def w8c (k : I64) : Word := nat_to_word n8 (Nat.of_i64 k)
def w32c (k : I64) : Word := nat_to_word n32 (Nat.of_i64 k)
def w64c (k : I64) : Word := nat_to_word n64 (Nat.of_i64 k)

def wsh (k : I64) (w : Word) : Word := word_shl (Nat.of_i64 k) w

/// R-type: f7 | rs2 | rs1 | f3 | rd | op.
def r_enc (f7 : I64) (rs2 : I64) (rs1 : I64) (f3 : I64) (rd : I64) (op : I64) : Word :=
    word_or (w32c op)
        (word_or (wsh 7 (w32c rd))
            (word_or (wsh 12 (w32c f3))
                (word_or (wsh 15 (w32c rs1))
                    (word_or (wsh 20 (w32c rs2)) (wsh 25 (w32c f7))))))

/// I-type: imm[11:0] | rs1 | f3 | rd | op. Also covers the shift forms
/// (shamt in the low bits of the imm field, f7 above it).
def i_enc (imm : I64) (rs1 : I64) (f3 : I64) (rd : I64) (op : I64) : Word :=
    word_or (w32c op)
        (word_or (wsh 7 (w32c rd))
            (word_or (wsh 12 (w32c f3))
                (word_or (wsh 15 (w32c rs1)) (wsh 20 (w32c (I64.and imm 4095))))))

/// S-type: imm[11:5] | rs2 | rs1 | f3 | imm[4:0] | op.
def s_enc (imm : I64) (rs2 : I64) (rs1 : I64) (f3 : I64) : Word :=
    word_or (w32c 0x23)
        (word_or (wsh 7 (w32c (I64.and imm 31)))
            (word_or (wsh 12 (w32c f3))
                (word_or (wsh 15 (w32c rs1))
                    (word_or (wsh 20 (w32c rs2)) (wsh 25 (w32c (I64.and (I64.shr imm 5) 127)))))))

/// B-type: imm[12] | imm[10:5] | rs2 | rs1 | f3 | imm[4:1] | imm[11] | op.
def b_enc (imm : I64) (rs2 : I64) (rs1 : I64) (f3 : I64) : Word :=
    word_or (w32c 0x63)
        (word_or (wsh 7 (w32c (I64.and (I64.shr imm 11) 1)))
            (word_or (wsh 8 (w32c (I64.and (I64.shr imm 1) 15)))
                (word_or (wsh 12 (w32c f3))
                    (word_or (wsh 15 (w32c rs1))
                        (word_or (wsh 20 (w32c rs2))
                            (word_or (wsh 25 (w32c (I64.and (I64.shr imm 5) 63)))
                                (wsh 31 (w32c (I64.and (I64.shr imm 12) 1)))))))))

/// U-type: imm[31:12] | rd | op. Pass the already-shifted value.
def u_enc (imm : I64) (rd : I64) (op : I64) : Word :=
    word_or (w32c op)
        (word_or (wsh 7 (w32c rd)) (wsh 12 (w32c (I64.and (I64.shr imm 12) 0xFFFFF))))

/// J-type: imm[20] | imm[10:1] | imm[11] | imm[19:12] | rd | op.
def j_enc (imm : I64) (rd : I64) : Word :=
    word_or (w32c 0x6F)
        (word_or (wsh 7 (w32c rd))
            (word_or (wsh 12 (w32c (I64.and (I64.shr imm 12) 0xFF)))
                (word_or (wsh 20 (w32c (I64.and (I64.shr imm 11) 1)))
                    (word_or (wsh 21 (w32c (I64.and (I64.shr imm 1) 0x3FF)))
                        (wsh 31 (w32c (I64.and (I64.shr imm 20) 1)))))))

// ── Running programs ──────────────────────────────────────────────────

def run_prog (steps : I64) (prog : List Word) : Option RV64State :=
    rv64_run (Nat.of_i64 steps) (rv64_load (w64c 0) prog rv64_state_zero)

def n1 : Nat := Nat.of_i64 1
def n2 : Nat := Nat.of_i64 2
def n3 : Nat := Nat.of_i64 3
def n4 : Nat := Nat.of_i64 4
def n5 : Nat := Nat.of_i64 5
def n6 : Nat := Nat.of_i64 6
def n7 : Nat := Nat.of_i64 7
def n8r : Nat := Nat.of_i64 8
def n9 : Nat := Nat.of_i64 9

// ── Encoder cross-checks against hand-computed literals ───────────────
// addi x1, x0, 5 = 0x00500093; add x3, x1, x2 = 0x002081B3;
// beq x1, x1, +8 = 0x00108463. Bytes little-endian.

#[test]
def test_encoder_addi_matches_hand_literal : Bool :=
    word_beq (i_enc 5 0 0 1 0x13)
        (word_cat (w8c 0x93) (word_cat (w8c 0) (word_cat (w8c 0x50) (w8c 0))))

#[test]
def test_encoder_add_matches_hand_literal : Bool :=
    word_beq (r_enc 0 2 1 0 3 0x33)
        (word_cat (w8c 0xB3) (word_cat (w8c 0x81) (word_cat (w8c 0x20) (w8c 0))))

#[test]
def test_encoder_beq_matches_hand_literal : Bool :=
    word_beq (b_enc 8 1 1 0)
        (word_cat (w8c 0x63) (word_cat (w8c 0x84) (word_cat (w8c 0x10) (w8c 0))))

// ── Semantic tests ────────────────────────────────────────────────────

#[test]
def test_addi_chain : Bool :=
    match run_prog 2 [i_enc 5 0 0 1 0x13, i_enc 3 1 0 2 0x13] {
        Option.none => false,
        Option.some s =>
            rv64_expect [Pair.pair n1 (w64c 5), Pair.pair n2 (w64c 8)] (w64c 8) s
    }

#[test]
def test_add_and_sub : Bool :=
    match run_prog 4 [
        i_enc 5 0 0 1 0x13, i_enc 3 1 0 2 0x13,
        r_enc 0 2 1 0 3 0x33, r_enc 0x20 1 2 0 4 0x33
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect [Pair.pair n3 (w64c 13), Pair.pair n4 (w64c 3)] (w64c 16) s
    }

/// x0 is hardwired to zero: the write is discarded.
#[test]
def test_x0_hardwired : Bool :=
    match run_prog 1 [i_enc 5 0 0 0 0x13] {
        Option.none => false,
        Option.some s => rv64_expect [Pair.pair Nat.zero (w64c 0)] (w64c 4) s
    }

/// Branch control flow, traced by hand: beq x1,x1 taken (skips pc=8),
/// bne x1,x3 taken (5 != 2, skips pc=20), beq x1,x3 NOT taken (falls
/// through to pc=28). Six steps land at pc=32.
#[test]
def test_branch_taken_and_fallthrough : Bool :=
    match run_prog 6 [
        i_enc 5 0 0 1 0x13,
        b_enc 8 1 1 0,
        i_enc 1 0 0 2 0x13,
        i_enc 2 0 0 3 0x13,
        b_enc 8 3 1 1,
        i_enc 3 0 0 4 0x13,
        b_enc 8 3 1 0,
        i_enc 7 0 0 5 0x13
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect
                [Pair.pair n2 (w64c 0), Pair.pair n3 (w64c 2),
                    Pair.pair n4 (w64c 0), Pair.pair n5 (w64c 7)]
                (w64c 32) s
    }

/// sd then ld round-trips through sparse memory at address 64.
#[test]
def test_store_load_roundtrip : Bool :=
    match run_prog 3 [
        i_enc 42 0 0 1 0x13,
        s_enc 64 1 0 3,
        i_enc 64 0 3 4 0x03
    ] {
        Option.none => false,
        Option.some s => rv64_expect [Pair.pair n4 (w64c 42)] (w64c 12) s
    }

#[test]
def test_store_writes_memory_byte : Bool :=
    match run_prog 2 [i_enc 42 0 0 1 0x13, s_enc 64 1 0 3] {
        Option.none => false,
        Option.some s => word_beq (rv64_mem_read (w64c 64) s) (w8c 42)
    }

/// jal links pc+4 and jumps; the skipped instruction never executes.
#[test]
def test_jal_links_and_jumps : Bool :=
    match run_prog 2 [j_enc 8 5, i_enc 1 0 0 6 0x13, i_enc 2 0 0 7 0x13] {
        Option.none => false,
        Option.some s =>
            rv64_expect
                [Pair.pair n5 (w64c 4), Pair.pair n6 (w64c 0), Pair.pair n7 (w64c 2)]
                (w64c 12) s
    }

/// lui/auipc with a small U-immediate (0x1000) keeps expectations small.
#[test]
def test_lui_and_auipc : Bool :=
    match run_prog 2 [u_enc 0x1000 8 0x37, u_enc 0x1000 9 0x17] {
        Option.none => false,
        Option.some s =>
            rv64_expect [Pair.pair n8r (w64c 0x1000), Pair.pair n9 (w64c 0x1004)] (w64c 8) s
    }

/// Shifts: slli, srli, and srai on a negative value (sign-replicating).
#[test]
def test_shifts : Bool :=
    match run_prog 4 [
        i_enc 1 0 0 1 0x13,
        i_enc 4 1 1 2 0x13,
        i_enc 2 2 5 3 0x13,
        i_enc (I64.or 0x400 1) 1 5 4 0x13
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect
                [Pair.pair n2 (w64c 16), Pair.pair n3 (w64c 4), Pair.pair n4 (w64c 0)]
                (w64c 16) s
    }

/// srai of a negative value replicates the sign: -8 >>> 1 = -4.
#[test]
def test_srai_sign_replicates : Bool :=
    match run_prog 2 [
        i_enc (I64.neg 8) 0 0 1 0x13,
        i_enc (I64.or 0x400 1) 1 5 4 0x13
    ] {
        Option.none => false,
        Option.some s => rv64_expect [Pair.pair n4 (word_not (w64c 3))] (w64c 8) s
    }

/// slt is signed, sltu unsigned: -1 < 1 signed, but not unsigned.
#[test]
def test_slt_signed_vs_unsigned : Bool :=
    match run_prog 4 [
        i_enc (I64.neg 1) 0 0 1 0x13,
        i_enc 1 0 0 2 0x13,
        r_enc 0 2 1 2 3 0x33,
        r_enc 0 2 1 3 4 0x33
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect [Pair.pair n3 (w64c 1), Pair.pair n4 (w64c 0)] (w64c 16) s
    }

/// ECALL halts; an all-zero word is an illegal encoding and also halts.
#[test]
def test_ecall_halts : Bool :=
    match run_prog 1 [i_enc 0 0 0 0 0x73] {
        Option.none => true,
        Option.some _ => false
    }

#[test]
def test_illegal_encoding_halts : Bool :=
    match run_prog 1 [w32c 0] {
        Option.none => true,
        Option.some _ => false
    }

/// A load sign-extends: lb of 0x80 reads as -128.
#[test]
def test_lb_sign_extends : Bool :=
    match run_prog 3 [
        i_enc 0x80 0 0 1 0x13,
        s_enc 64 1 0 0,
        i_enc 64 0 0 2 0x03
    ] {
        Option.none => false,
        Option.some s => rv64_expect [Pair.pair n2 (word_not (w64c 127))] (w64c 12) s
    }

// ── Process model tests (A5) ─────────────────────────────────────────

use lib::rv64 {
    RV64Process, rv64_proc_mk, rv64_proc_step, rv64_proc_run_halt,
    rv64_proc_expect, rv64_set_reg, rv64_load_bytes, rv64_set_pc,
}

def n10t : Nat := Nat.of_i64 10
def n11t : Nat := Nat.of_i64 11
def n12t : Nat := Nat.of_i64 12
def n17t : Nat := Nat.of_i64 17

def base1k : Word := w64c 4096
def buf_addr : Word := w64c 256

/// A process with one ECALL at 0x1000, pc there, a7 and a0 set.
def proc_setup (a7 : I64) (a0 : I64) : RV64Process :=
    let m1 : RV64State := rv64_load base1k [w32c 0x73] rv64_state_zero in
    let m2 : RV64State := rv64_set_pc base1k m1 in
    let m3 : RV64State := rv64_set_reg n17t (w64c a7) m2 in
    let m4 : RV64State := rv64_set_reg n10t (w64c a0) m3 in
    rv64_proc_mk m4 List.empty

/// write(1, buf, 2) with "AB" at buf: output gains both bytes, a0
/// returns the count 2, and the process keeps running.
#[test]
def test_proc_write_appends_output : Bool :=
    let m1 : RV64State := rv64_load base1k [w32c 0x73] rv64_state_zero in
    let m2 : RV64State := rv64_load_bytes buf_addr [w8c 0x41, w8c 0x42] m1 in
    let m3 : RV64State := rv64_set_pc base1k m2 in
    let m4 : RV64State := rv64_set_reg n17t (w64c 64) m3 in
    let m5 : RV64State := rv64_set_reg n10t (w64c 1) m4 in
    let m6 : RV64State := rv64_set_reg n11t buf_addr m5 in
    let m7 : RV64State := rv64_set_reg n12t (w64c 2) m6 in
    let p0 : RV64Process := rv64_proc_mk m7 List.empty in
    match rv64_proc_step p0 {
        Pair.pair halted p =>
            Bool.and (Bool.not halted)
                (rv64_proc_expect [w8c 0x41, w8c 0x42] (w8c 2) p)
    }

/// exit(7) halts the process with the code left in a0.
#[test]
def test_proc_exit_halts_with_code : Bool :=
    match rv64_proc_run_halt (Nat.of_i64 8) (proc_setup 93 7) {
        Pair.pair halted p =>
            Bool.and halted (rv64_proc_expect List.empty (w8c 7) p)
    }

/// An unknown syscall number halts (recorded A5 scope decision).
#[test]
def test_proc_unknown_syscall_halts : Bool :=
    match rv64_proc_run_halt (Nat.of_i64 8) (proc_setup 999 0) {
        Pair.pair halted p =>
            Bool.and halted (rv64_proc_expect List.empty (w8c 0) p)
    }

/// EBREAK halts the process without syscall dispatch.
#[test]
def test_proc_ebreak_halts : Bool :=
    let ebreak : Word := word_or (w32c 0x73) (wsh 20 (w32c 1)) in
    let m1 : RV64State := rv64_load base1k [ebreak] rv64_state_zero in
    let m2 : RV64State := rv64_set_pc base1k m1 in
    let p0 : RV64Process := rv64_proc_mk m2 List.empty in
    match rv64_proc_run_halt (Nat.of_i64 8) p0 {
        Pair.pair halted p =>
            Bool.and halted (rv64_proc_expect List.empty (w8c 0) p)
    }

// ── M-extension tests (mul/div/rem, landed with word_mul/divmod) ──────

/// mul x3, x1, x2 = 0x022081B3 (funct7=1, f3=0). Bytes little-endian.
#[test]
def test_encoder_mul_matches_hand_literal : Bool :=
    word_beq (r_enc 1 2 1 0 3 0x33)
        (word_cat (w8c 0xB3) (word_cat (w8c 0x81) (word_cat (w8c 0x20) (w8c 0x02))))

/// 6 * 7 = 42 (low half).
#[test]
def test_mul : Bool :=
    match run_prog 3 [
        i_enc 6 0 0 1 0x13,
        i_enc 7 0 0 2 0x13,
        r_enc 1 2 1 0 3 0x33
    ] {
        Option.none => false,
        Option.some s => rv64_expect [Pair.pair n3 (w64c 42)] (w64c 12) s
    }

/// High-half variants on x1 = x2 = -1 (all ones):
/// mulh: (-1)*(-1) = 1, high = 0;
/// mulhsu: (-1) * (2^64-1) = -(2^64-1), high = all ones;
/// mulhu: (2^64-1)^2 = 2^128 - 2^65 + 1, high = 2^64 - 2.
#[test]
def test_mulh_variants : Bool :=
    match run_prog 5 [
        i_enc (I64.neg 1) 0 0 1 0x13,
        i_enc (I64.neg 1) 0 0 2 0x13,
        r_enc 1 2 1 1 3 0x33,
        r_enc 1 2 1 2 4 0x33,
        r_enc 1 2 1 3 5 0x33
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect
                [Pair.pair n3 (w64c 0),
                    Pair.pair n4 (word_not (w64c 0)),
                    Pair.pair n5 (word_not (w64c 1))]
                (w64c 20) s
    }

/// 100 / 7 = 14, 100 % 7 = 2.
#[test]
def test_div_rem : Bool :=
    match run_prog 4 [
        i_enc 100 0 0 1 0x13,
        i_enc 7 0 0 2 0x13,
        r_enc 1 2 1 4 3 0x33,
        r_enc 1 2 1 6 4 0x33
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect [Pair.pair n3 (w64c 14), Pair.pair n4 (w64c 2)] (w64c 16) s
    }

/// Signed division truncates toward zero: -100 / 7 = -14, -100 % 7 = -2.
#[test]
def test_div_rem_signed : Bool :=
    match run_prog 4 [
        i_enc (I64.neg 100) 0 0 1 0x13,
        i_enc 7 0 0 2 0x13,
        r_enc 1 2 1 4 3 0x33,
        r_enc 1 2 1 6 4 0x33
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect
                [Pair.pair n3 (word_not (w64c 13)), Pair.pair n4 (word_not (w64c 1))]
                (w64c 16) s
    }

/// A zero divisor: div/divu yield all-ones, rem/remu yield the dividend.
#[test]
def test_div_zero : Bool :=
    match run_prog 6 [
        i_enc 100 0 0 1 0x13,
        i_enc 0 0 0 2 0x13,
        r_enc 1 2 1 4 3 0x33,
        r_enc 1 2 1 6 4 0x33,
        r_enc 1 2 1 5 5 0x33,
        r_enc 1 2 1 7 6 0x33
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect
                [Pair.pair n3 (word_not (w64c 0)), Pair.pair n4 (w64c 100),
                    Pair.pair n5 (word_not (w64c 0)), Pair.pair n6 (w64c 100)]
                (w64c 24) s
    }

/// Signed overflow: minInt / -1 = minInt, minInt % -1 = 0. minInt is
/// built as 1 << 63 (slli), since addi cannot reach it.
#[test]
def test_div_overflow : Bool :=
    match run_prog 5 [
        i_enc 1 0 0 1 0x13,
        i_enc 63 1 1 1 0x13,
        i_enc (I64.neg 1) 0 0 2 0x13,
        r_enc 1 2 1 4 3 0x33,
        r_enc 1 2 1 6 4 0x33
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect
                [Pair.pair n3 (wsh 63 (w64c 1)), Pair.pair n4 (w64c 0)]
                (w64c 20) s
    }

/// RV64 shift-immediate shamt is 6 bits (20-25); bit 25 is part of the
/// shamt, so the opcode check must read bits 26-31. Regression: the
/// decoder checked funct7 and rejected every shift by 32 or more.
#[test]
def test_slli_large_shamt : Bool :=
    match run_prog 2 [
        i_enc 1 0 0 1 0x13,
        i_enc 40 1 1 1 0x13
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect [Pair.pair n1 (wsh 40 (w64c 1))] (w64c 8) s
    }

/// srai with shamt 40: imm12 = (0b010000 << 6) | 40 = 1064.
/// -256 >>> 40 (arithmetic) = -1.
#[test]
def test_srai_large_shamt : Bool :=
    match run_prog 2 [
        i_enc (I64.neg 256) 0 0 1 0x13,
        i_enc 1064 1 5 1 0x13
    ] {
        Option.none => false,
        Option.some s =>
            rv64_expect [Pair.pair n1 (word_not (w64c 0))] (w64c 8) s
    }
