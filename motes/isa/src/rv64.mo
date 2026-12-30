/// The RV64 machine model: state, memory, fetch, decoder, exec, step --
/// A1 of plans/bootstrapping/isa-formalization-and-verified-compiler.md.
///
/// SCOPE: the plan's RV64I subset plus the M extension -- LUI, AUIPC,
/// JAL, JALR, the six branches, seven loads, four stores, OP-IMM, OP,
/// M (mul/mulh/mulhsu/mulhu/div/divu/rem/remu), FENCE as a nop, and
/// ECALL/EBREAK as the halt boundary. Deliberately NOT modelled yet:
/// the W-forms (OP-IMM-32/OP-32) and FENCE.I. ECALL/EBREAK halt here;
/// A5 grows the process model that gives them meaning.
///
/// M-extension semantics follow the unprivileged spec: division
/// truncates toward zero; a zero divisor yields quotient all-ones and
/// remainder = dividend; the signed overflow case (minInt / -1) yields
/// quotient minInt and remainder 0 -- which falls out of absolute-value
/// division for free, since word_neg minInt wraps to minInt. mulh and
/// friends take the high 64 bits of the 128-bit product, computed by
/// extending each operand to 128 bits (sign or zero per the variant)
/// and multiplying at that width.
///
/// REPRESENTATION (all pure, no natives -- the differential boundary is
/// the test file):
///   - Words are the `Word` type from `lib::word` (Copy, little-endian).
///   - The register file is a `List Word` of exactly 32 words; x0 is
///     hardwired to zero by discarding writes to index 0.
///   - Memory is a sparse association list `List (Pair Word Word)`: address word -> byte
///     word (8 bits). Real addresses never become Peano Nats, which is
///     what makes a flat `List` memory impossible; lookup is a linear
///     scan, honest for a reference model.
///   - Immediates are stored in the decoded instruction already
///     sign-extended to 64 bits, so exec never re-derives them.
///
/// AFFINITY: the state is threaded linearly (consume, produce); reads
/// that must keep their structure go through single-traversal helpers
/// that return it. `Word` being `Copy` is what licenses capture-and-keep
/// (see `lib::word`'s header); match binders are handed to typed
/// parameters before any second use (the gap `motes/system` records).

use lib::word {
    Word,
    nat_to_word, word_to_nat, word_replicate,
    word_beq, word_lt, word_slt,
    word_add, word_sub, word_neg,
    word_and, word_or, word_xor, word_not,
    word_shl, word_shr, word_sar,
    word_take, word_drop, word_slice, word_cat, word_bit,
    word_mul, word_divmod,
}

// ── Constants ─────────────────────────────────────────────────────────

def n1 : Nat := Nat.of_i64 1
def n4 : Nat := Nat.of_i64 4
def n8 : Nat := Nat.of_i64 8
def n12 : Nat := Nat.of_i64 12
def n32 : Nat := Nat.of_i64 32
def n64 : Nat := Nat.of_i64 64

/// A 64-bit constant word from a small I64 (Peano cost is O(value)).
def wconst (n : I64) : Word := nat_to_word n64 (Nat.of_i64 n)

def nat_is (n : Nat) (k : I64) : Bool := Nat.eq n (Nat.of_i64 k)

// ── Memory ─────────────────────────────────────────────────────────────
// The sparse byte memory lives in `lib::mem` (extracted at A4.1 so both
// machine models share one implementation); the call sites are unchanged.
use lib::mem {mem_read, mem_write, mem_read_n, mem_write_n}

// ── Register file ──────────────────────────────────────────────────────

/// Read register `i`, returning the file unchanged. One traversal;
/// capture-and-keep is licensed by `Copy Word`. Out of range reads as
/// zero (unreachable: decode yields 5-bit indices into 32 entries).
def regs_read1 (i : Nat) (xs : List Word) : Pair Word (List Word) :=
    match xs {
        List.empty => Pair.pair (word_replicate n64 false) List.empty,
        List.cons x xt => match i {
            Nat.zero => regs_read1_hit x xt,
            Nat.succ k =>
                match regs_read1 k xt {
                    Pair.pair v rest => Pair.pair v (List.cons x rest)
                }
        }
    }

def regs_read1_hit (x : Word) (xt : List Word) : Pair Word (List Word) :=
    Pair.pair x (List.cons x xt)

def regs_read2 (i : Nat) (j : Nat) (xs : List Word) : Pair (Pair Word Word) (List Word) :=
    match regs_read1 i xs {
        Pair.pair v1 x1 =>
            match regs_read1 j x1 {
                Pair.pair v2 x2 => Pair.pair (Pair.pair v1 v2) x2
            }
    }

def regs_write (i : Nat) (v : Word) (xs : List Word) : List Word :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match i {
            Nat.zero => List.cons v xt,
            Nat.succ k => List.cons x (regs_write k v xt)
        }
    }

/// Write `rd`, except x0, which is hardwired to zero.
def regs_write_rd (rd : Nat) (v : Word) (xs : List Word) : List Word :=
    match Nat.eq rd Nat.zero {
        true => xs,
        false => regs_write rd v xs
    }

def words_replicate (n : Nat) (w : Word) : List Word :=
    match n {
        Nat.zero => List.empty,
        Nat.succ k => List.cons w (words_replicate k w)
    }

// ── State ──────────────────────────────────────────────────────────────

pub struct RV64State {
    xregs : List Word,
    pc : Word,
    memory : List (Pair Word Word)
}

pub def rv64_state_mk (xregs : List Word) (pc : Word) (memory : List (Pair Word Word)) : RV64State :=
    { xregs := xregs, pc := pc, memory := memory }

/// All registers zero, pc zero, empty memory.
pub def rv64_state_zero : RV64State :=
    rv64_state_mk (words_replicate n32 (word_replicate n64 false))
        (word_replicate n64 false) List.empty

// ── Halt reasons ────────────────────────────────────────────────────
// The step result pairs the next state with WHY it stopped (or None =
// keep running), so the A5 process level can dispatch ECALLs without
// re-fetching. A5 separates the syscall boundary from real halts.

pub type RV64Halt {
    rv_halt_ecall,
    rv_halt_ebreak,
    rv_halt_illegal
}

// ── Decoded instructions ───────────────────────────────────────────────
// One constructor per instruction; immediates are already sign-extended
// to 64 bits. Register fields are Nats (0-31); shamt is a Nat (0-63).

pub type RV64Inst {
    rv_lui (rd : Nat) (imm : Word),
    rv_auipc (rd : Nat) (imm : Word),
    rv_jal (rd : Nat) (imm : Word),
    rv_jalr (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_beq (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_bne (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_blt (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_bge (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_bltu (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_bgeu (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_lb (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_lh (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_lw (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_ld (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_lbu (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_lhu (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_lwu (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_sb (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_sh (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_sw (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_sd (rs1 : Nat) (rs2 : Nat) (imm : Word),
    rv_addi (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_slti (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_sltiu (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_xori (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_ori (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_andi (rd : Nat) (rs1 : Nat) (imm : Word),
    rv_slli (rd : Nat) (rs1 : Nat) (shamt : Nat),
    rv_srli (rd : Nat) (rs1 : Nat) (shamt : Nat),
    rv_srai (rd : Nat) (rs1 : Nat) (shamt : Nat),
    rv_add (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_sub (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_sll (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_slt (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_sltu (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_xor (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_srl (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_sra (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_or (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_and (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_mul (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_mulh (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_mulhsu (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_mulhu (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_div (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_divu (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_rem (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_remu (rd : Nat) (rs1 : Nat) (rs2 : Nat),
    rv_fence,
    rv_ecall,
    rv_ebreak
}

// ── Field extraction and immediates ───────────────────────────────────

def opcode_of (inst : Word) : Nat := word_to_nat (word_slice Nat.zero (Nat.of_i64 7) inst)
def rd_of (inst : Word) : Nat := word_to_nat (word_slice (Nat.of_i64 7) (Nat.of_i64 5) inst)
def f3_of (inst : Word) : Nat := word_to_nat (word_slice n12 (Nat.of_i64 3) inst)
def rs1_of (inst : Word) : Nat := word_to_nat (word_slice (Nat.of_i64 15) (Nat.of_i64 5) inst)
def rs2_of (inst : Word) : Nat := word_to_nat (word_slice (Nat.of_i64 20) (Nat.of_i64 5) inst)
def f7_of (inst : Word) : Nat := word_to_nat (word_slice (Nat.of_i64 25) (Nat.of_i64 7) inst)
/// Bits 26-31 -- the funct6 field. RV64 shift-immediate encodings put a 6-bit
/// shamt in bits 20-25, so bit 25 belongs to the shamt and the opcode check
/// must use bits 26-31, not funct7.
def f6_of (inst : Word) : Nat := word_to_nat (word_slice (Nat.of_i64 26) (Nat.of_i64 6) inst)
def shamt_of (inst : Word) : Nat := word_to_nat (word_slice (Nat.of_i64 20) (Nat.of_i64 6) inst)

/// Sign-extend the low `n` bits of `w` to 64 bits.
def sext (n : Nat) (w : Word) : Word :=
    word_cat (word_take n w)
        (word_replicate (Nat.sub n64 n) (word_bit (Nat.sub n n1) w))

/// Zero-extend the low `n` bits of `w` to 64 bits.
def zext (n : Nat) (w : Word) : Word :=
    word_cat (word_take n w) (word_replicate (Nat.sub n64 n) false)

def imm_i_of (inst : Word) : Word :=
    sext n12 (word_slice (Nat.of_i64 20) n12 inst)

def imm_s_of (inst : Word) : Word :=
    sext n12 (word_cat (word_slice (Nat.of_i64 7) (Nat.of_i64 5) inst)
        (word_slice (Nat.of_i64 25) (Nat.of_i64 7) inst))

def imm_b_of (inst : Word) : Word :=
    sext (Nat.of_i64 13) (word_cat (word_replicate n1 false)
        (word_cat (word_slice n8 (Nat.of_i64 4) inst)
            (word_cat (word_slice (Nat.of_i64 25) (Nat.of_i64 6) inst)
                (word_cat (word_slice (Nat.of_i64 7) n1 inst)
                    (word_slice (Nat.of_i64 31) n1 inst)))))

def imm_u_of (inst : Word) : Word :=
    sext n32 (word_cat (word_replicate n12 false)
        (word_slice n12 (Nat.of_i64 20) inst))

def imm_j_of (inst : Word) : Word :=
    sext (Nat.of_i64 21) (word_cat (word_replicate n1 false)
        (word_cat (word_slice (Nat.of_i64 21) (Nat.of_i64 10) inst)
            (word_cat (word_slice (Nat.of_i64 20) n1 inst)
                (word_cat (word_slice n12 (Nat.of_i64 8) inst)
                    (word_slice (Nat.of_i64 31) n1 inst)))))

// ── Decoder ────────────────────────────────────────────────────────────

pub def rv64_decode (inst : Word) : Option RV64Inst :=
    let op : Nat := opcode_of inst in
    if nat_is op 55 then Option.some (RV64Inst.rv_lui (rd_of inst) (imm_u_of inst))
    else if nat_is op 23 then Option.some (RV64Inst.rv_auipc (rd_of inst) (imm_u_of inst))
    else if nat_is op 111 then Option.some (RV64Inst.rv_jal (rd_of inst) (imm_j_of inst))
    else if nat_is op 103 then decode_jalr inst
    else if nat_is op 99 then decode_branch inst
    else if nat_is op 3 then decode_load inst
    else if nat_is op 35 then decode_store inst
    else if nat_is op 19 then decode_opimm inst
    else if nat_is op 51 then decode_op inst
    else if nat_is op 15 then Option.some RV64Inst.rv_fence
    else if nat_is op 115 then decode_system inst
    else Option.none

def decode_jalr (inst : Word) : Option RV64Inst :=
    if nat_is (f3_of inst) 0
    then Option.some (RV64Inst.rv_jalr (rd_of inst) (rs1_of inst) (imm_i_of inst))
    else Option.none

def decode_branch (inst : Word) : Option RV64Inst :=
    let f3 : Nat := f3_of inst in
    let rs1 : Nat := rs1_of inst in
    let rs2 : Nat := rs2_of inst in
    let imm : Word := imm_b_of inst in
    if nat_is f3 0 then Option.some (RV64Inst.rv_beq rs1 rs2 imm)
    else if nat_is f3 1 then Option.some (RV64Inst.rv_bne rs1 rs2 imm)
    else if nat_is f3 4 then Option.some (RV64Inst.rv_blt rs1 rs2 imm)
    else if nat_is f3 5 then Option.some (RV64Inst.rv_bge rs1 rs2 imm)
    else if nat_is f3 6 then Option.some (RV64Inst.rv_bltu rs1 rs2 imm)
    else if nat_is f3 7 then Option.some (RV64Inst.rv_bgeu rs1 rs2 imm)
    else Option.none

def decode_load (inst : Word) : Option RV64Inst :=
    let f3 : Nat := f3_of inst in
    let rd : Nat := rd_of inst in
    let rs1 : Nat := rs1_of inst in
    let imm : Word := imm_i_of inst in
    if nat_is f3 0 then Option.some (RV64Inst.rv_lb rd rs1 imm)
    else if nat_is f3 1 then Option.some (RV64Inst.rv_lh rd rs1 imm)
    else if nat_is f3 2 then Option.some (RV64Inst.rv_lw rd rs1 imm)
    else if nat_is f3 3 then Option.some (RV64Inst.rv_ld rd rs1 imm)
    else if nat_is f3 4 then Option.some (RV64Inst.rv_lbu rd rs1 imm)
    else if nat_is f3 5 then Option.some (RV64Inst.rv_lhu rd rs1 imm)
    else if nat_is f3 6 then Option.some (RV64Inst.rv_lwu rd rs1 imm)
    else Option.none

def decode_store (inst : Word) : Option RV64Inst :=
    let f3 : Nat := f3_of inst in
    let rs1 : Nat := rs1_of inst in
    let rs2 : Nat := rs2_of inst in
    let imm : Word := imm_s_of inst in
    if nat_is f3 0 then Option.some (RV64Inst.rv_sb rs1 rs2 imm)
    else if nat_is f3 1 then Option.some (RV64Inst.rv_sh rs1 rs2 imm)
    else if nat_is f3 2 then Option.some (RV64Inst.rv_sw rs1 rs2 imm)
    else if nat_is f3 3 then Option.some (RV64Inst.rv_sd rs1 rs2 imm)
    else Option.none

def decode_opimm (inst : Word) : Option RV64Inst :=
    let f3 : Nat := f3_of inst in
    let rd : Nat := rd_of inst in
    let rs1 : Nat := rs1_of inst in
    if nat_is f3 0 then Option.some (RV64Inst.rv_addi rd rs1 (imm_i_of inst))
    else if nat_is f3 2 then Option.some (RV64Inst.rv_slti rd rs1 (imm_i_of inst))
    else if nat_is f3 3 then Option.some (RV64Inst.rv_sltiu rd rs1 (imm_i_of inst))
    else if nat_is f3 4 then Option.some (RV64Inst.rv_xori rd rs1 (imm_i_of inst))
    else if nat_is f3 6 then Option.some (RV64Inst.rv_ori rd rs1 (imm_i_of inst))
    else if nat_is f3 7 then Option.some (RV64Inst.rv_andi rd rs1 (imm_i_of inst))
    else if nat_is f3 1 then decode_slli inst rd rs1
    else if nat_is f3 5 then decode_srli_srai inst rd rs1
    else Option.none

def decode_slli (inst : Word) (rd : Nat) (rs1 : Nat) : Option RV64Inst :=
    if nat_is (f6_of inst) 0
    then Option.some (RV64Inst.rv_slli rd rs1 (shamt_of inst))
    else Option.none

def decode_srli_srai (inst : Word) (rd : Nat) (rs1 : Nat) : Option RV64Inst :=
    let f6 : Nat := f6_of inst in
    if nat_is f6 0 then Option.some (RV64Inst.rv_srli rd rs1 (shamt_of inst))
    else if nat_is f6 16 then Option.some (RV64Inst.rv_srai rd rs1 (shamt_of inst))
    else Option.none

def decode_op (inst : Word) : Option RV64Inst :=
    let f3 : Nat := f3_of inst in
    let f7 : Nat := f7_of inst in
    let rd : Nat := rd_of inst in
    let rs1 : Nat := rs1_of inst in
    let rs2 : Nat := rs2_of inst in
    if nat_is f7 1 then decode_m f3 rd rs1 rs2
    else if nat_is f3 0 then decode_add_sub f7 rd rs1 rs2
    else if nat_is f3 1 then Option.some (RV64Inst.rv_sll rd rs1 rs2)
    else if nat_is f3 2 then Option.some (RV64Inst.rv_slt rd rs1 rs2)
    else if nat_is f3 3 then Option.some (RV64Inst.rv_sltu rd rs1 rs2)
    else if nat_is f3 4 then Option.some (RV64Inst.rv_xor rd rs1 rs2)
    else if nat_is f3 5 then decode_srl_sra f7 rd rs1 rs2
    else if nat_is f3 6 then Option.some (RV64Inst.rv_or rd rs1 rs2)
    else if nat_is f3 7 then Option.some (RV64Inst.rv_and rd rs1 rs2)
    else Option.none

def decode_add_sub (f7 : Nat) (rd : Nat) (rs1 : Nat) (rs2 : Nat) : Option RV64Inst :=
    if nat_is f7 0 then Option.some (RV64Inst.rv_add rd rs1 rs2)
    else if nat_is f7 32 then Option.some (RV64Inst.rv_sub rd rs1 rs2)
    else Option.none

def decode_srl_sra (f7 : Nat) (rd : Nat) (rs1 : Nat) (rs2 : Nat) : Option RV64Inst :=
    if nat_is f7 0 then Option.some (RV64Inst.rv_srl rd rs1 rs2)
    else if nat_is f7 32 then Option.some (RV64Inst.rv_sra rd rs1 rs2)
    else Option.none

/// The M extension (funct7 = 1): the funct3 field selects the operation.
def decode_m (f3 : Nat) (rd : Nat) (rs1 : Nat) (rs2 : Nat) : Option RV64Inst :=
    if nat_is f3 0 then Option.some (RV64Inst.rv_mul rd rs1 rs2)
    else if nat_is f3 1 then Option.some (RV64Inst.rv_mulh rd rs1 rs2)
    else if nat_is f3 2 then Option.some (RV64Inst.rv_mulhsu rd rs1 rs2)
    else if nat_is f3 3 then Option.some (RV64Inst.rv_mulhu rd rs1 rs2)
    else if nat_is f3 4 then Option.some (RV64Inst.rv_div rd rs1 rs2)
    else if nat_is f3 5 then Option.some (RV64Inst.rv_divu rd rs1 rs2)
    else if nat_is f3 6 then Option.some (RV64Inst.rv_rem rd rs1 rs2)
    else if nat_is f3 7 then Option.some (RV64Inst.rv_remu rd rs1 rs2)
    else Option.none

/// ECALL (imm 0) and EBREAK (imm 1); both halt at this phase.
def decode_system (inst : Word) : Option RV64Inst :=
    let f3 : Nat := f3_of inst in
    let rd : Nat := rd_of inst in
    let rs1 : Nat := rs1_of inst in
    let imm12 : Nat := word_to_nat (word_slice (Nat.of_i64 20) n12 inst) in
    if nat_is f3 0 then
        if nat_is rd 0 then
            if nat_is rs1 0 then
                if nat_is imm12 0 then Option.some RV64Inst.rv_ecall
                else if nat_is imm12 1 then Option.some RV64Inst.rv_ebreak
                else Option.none
            else Option.none
        else Option.none
    else Option.none

// ── Exec ───────────────────────────────────────────────────────────────

def pc4 (pc : Word) : Word := word_add pc (wconst 4)

def branch_target (pc : Word) (imm : Word) (taken : Bool) : Word :=
    match taken {
        true => word_add pc imm,
        false => pc4 pc
    }

def bool_word (b : Bool) : Word :=
    match b {
        true => wconst 1,
        false => wconst 0
    }

def rv64_exec (inst : RV64Inst) (xregs : List Word) (pc : Word)
    (memory : List (Pair Word Word)) : Pair (Option RV64Halt) RV64State :=
    match inst {
        RV64Inst.rv_lui rd imm =>
            Pair.pair Option.none (rv64_state_mk (regs_write_rd rd imm xregs) (pc4 pc) memory),
        RV64Inst.rv_auipc rd imm =>
            Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (word_add pc imm) xregs) (pc4 pc) memory),
        RV64Inst.rv_jal rd imm =>
            Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (pc4 pc) xregs) (word_add pc imm) memory),
        RV64Inst.rv_jalr rd rs1 imm =>
            match regs_read1 rs1 xregs {
                Pair.pair v1 x1 =>
                    let target : Word := word_and (word_add v1 imm) (word_not (wconst 1)) in
                    Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (pc4 pc) x1) target memory)
            },
        RV64Inst.rv_beq rs1 rs2 imm => exec_branch rs1 rs2 imm xregs pc memory word_beq,
        RV64Inst.rv_bne rs1 rs2 imm => exec_branch rs1 rs2 imm xregs pc memory (fn a b => Bool.not (word_beq a b)),
        RV64Inst.rv_blt rs1 rs2 imm => exec_branch rs1 rs2 imm xregs pc memory word_slt,
        RV64Inst.rv_bge rs1 rs2 imm => exec_branch rs1 rs2 imm xregs pc memory (fn a b => Bool.not (word_slt a b)),
        RV64Inst.rv_bltu rs1 rs2 imm => exec_branch rs1 rs2 imm xregs pc memory word_lt,
        RV64Inst.rv_bgeu rs1 rs2 imm => exec_branch rs1 rs2 imm xregs pc memory (fn a b => Bool.not (word_lt a b)),
        RV64Inst.rv_lb rd rs1 imm => exec_load rd rs1 imm n1 n8 xregs pc memory sext,
        RV64Inst.rv_lh rd rs1 imm => exec_load rd rs1 imm (Nat.of_i64 2) (Nat.of_i64 16) xregs pc memory sext,
        RV64Inst.rv_lw rd rs1 imm => exec_load rd rs1 imm n4 n32 xregs pc memory sext,
        RV64Inst.rv_ld rd rs1 imm => exec_load rd rs1 imm n8 n64 xregs pc memory zext,
        RV64Inst.rv_lbu rd rs1 imm => exec_load rd rs1 imm n1 n8 xregs pc memory zext,
        RV64Inst.rv_lhu rd rs1 imm => exec_load rd rs1 imm (Nat.of_i64 2) (Nat.of_i64 16) xregs pc memory zext,
        RV64Inst.rv_lwu rd rs1 imm => exec_load rd rs1 imm n4 n32 xregs pc memory zext,
        RV64Inst.rv_sb rs1 rs2 imm => exec_store rs1 rs2 imm n1 xregs pc memory,
        RV64Inst.rv_sh rs1 rs2 imm => exec_store rs1 rs2 imm (Nat.of_i64 2) xregs pc memory,
        RV64Inst.rv_sw rs1 rs2 imm => exec_store rs1 rs2 imm n4 xregs pc memory,
        RV64Inst.rv_sd rs1 rs2 imm => exec_store rs1 rs2 imm n8 xregs pc memory,
        RV64Inst.rv_addi rd rs1 imm => exec_opimm rd rs1 imm xregs pc memory word_add,
        RV64Inst.rv_xori rd rs1 imm => exec_opimm rd rs1 imm xregs pc memory word_xor,
        RV64Inst.rv_ori rd rs1 imm => exec_opimm rd rs1 imm xregs pc memory word_or,
        RV64Inst.rv_andi rd rs1 imm => exec_opimm rd rs1 imm xregs pc memory word_and,
        RV64Inst.rv_slti rd rs1 imm => exec_opimm_cmp rd rs1 imm xregs pc memory word_slt,
        RV64Inst.rv_sltiu rd rs1 imm => exec_opimm_cmp rd rs1 imm xregs pc memory word_lt,
        RV64Inst.rv_slli rd rs1 shamt => exec_shift_imm rd rs1 shamt xregs pc memory word_shl,
        RV64Inst.rv_srli rd rs1 shamt => exec_shift_imm rd rs1 shamt xregs pc memory word_shr,
        RV64Inst.rv_srai rd rs1 shamt => exec_shift_imm rd rs1 shamt xregs pc memory word_sar,
        RV64Inst.rv_add rd rs1 rs2 => exec_op rd rs1 rs2 xregs pc memory word_add,
        RV64Inst.rv_sub rd rs1 rs2 => exec_op rd rs1 rs2 xregs pc memory word_sub,
        RV64Inst.rv_xor rd rs1 rs2 => exec_op rd rs1 rs2 xregs pc memory word_xor,
        RV64Inst.rv_or rd rs1 rs2 => exec_op rd rs1 rs2 xregs pc memory word_or,
        RV64Inst.rv_and rd rs1 rs2 => exec_op rd rs1 rs2 xregs pc memory word_and,
        RV64Inst.rv_mul rd rs1 rs2 => exec_op rd rs1 rs2 xregs pc memory word_mul,
        RV64Inst.rv_mulh rd rs1 rs2 => exec_mulh rd rs1 rs2 xregs pc memory true true,
        RV64Inst.rv_mulhsu rd rs1 rs2 => exec_mulh rd rs1 rs2 xregs pc memory true false,
        RV64Inst.rv_mulhu rd rs1 rs2 => exec_mulh rd rs1 rs2 xregs pc memory false false,
        RV64Inst.rv_div rd rs1 rs2 => exec_div rd rs1 rs2 xregs pc memory true,
        RV64Inst.rv_divu rd rs1 rs2 => exec_div rd rs1 rs2 xregs pc memory false,
        RV64Inst.rv_rem rd rs1 rs2 => exec_rem rd rs1 rs2 xregs pc memory true,
        RV64Inst.rv_remu rd rs1 rs2 => exec_rem rd rs1 rs2 xregs pc memory false,
        RV64Inst.rv_slt rd rs1 rs2 => exec_op_cmp rd rs1 rs2 xregs pc memory word_slt,
        RV64Inst.rv_sltu rd rs1 rs2 => exec_op_cmp rd rs1 rs2 xregs pc memory word_lt,
        RV64Inst.rv_sll rd rs1 rs2 => exec_shift_reg rd rs1 rs2 xregs pc memory word_shl,
        RV64Inst.rv_srl rd rs1 rs2 => exec_shift_reg rd rs1 rs2 xregs pc memory word_shr,
        RV64Inst.rv_sra rd rs1 rs2 => exec_shift_reg rd rs1 rs2 xregs pc memory word_sar,
        RV64Inst.rv_fence =>
            Pair.pair Option.none (rv64_state_mk xregs (pc4 pc) memory),
        RV64Inst.rv_ecall => Pair.pair (Option.some RV64Halt.rv_halt_ecall) (rv64_state_mk xregs pc memory),
        RV64Inst.rv_ebreak => Pair.pair (Option.some RV64Halt.rv_halt_ebreak) (rv64_state_mk xregs pc memory)
    }

// ── Exec shape helpers ─────────────────────────────────────────────────
// The operation each arm needs is passed as a function parameter --
// verified empirically 2026-12-28 to pass the affine checker (function
// binders are not counted like value binders), which keeps the arms one
// line each instead of forty near-identical copies.

def exec_branch (rs1 : Nat) (rs2 : Nat) (imm : Word)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (cmp : Word -> Word -> Bool) : Pair (Option RV64Halt) RV64State :=
    match regs_read2 rs1 rs2 xregs {
        Pair.pair vs x1 => match vs {
            Pair.pair v1 v2 =>
                Pair.pair Option.none (rv64_state_mk x1 (branch_target pc imm (cmp v1 v2)) memory)
        }
    }

def exec_load (rd : Nat) (rs1 : Nat) (imm : Word) (nbytes : Nat) (nbits : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (ext : Nat -> Word -> Word) : Pair (Option RV64Halt) RV64State :=
    match regs_read1 rs1 xregs {
        Pair.pair base x1 =>
            match mem_read_n nbytes (word_add base imm) memory {
                Pair.pair raw mem1 =>
                    Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (ext nbits raw) x1) (pc4 pc) mem1)
            }
    }

def exec_store (rs1 : Nat) (rs2 : Nat) (imm : Word) (nbytes : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word)) : Pair (Option RV64Halt) RV64State :=
    match regs_read2 rs1 rs2 xregs {
        Pair.pair vs x1 => match vs {
            Pair.pair v1 v2 =>
                let mem1 : List (Pair Word Word) := mem_write_n nbytes (word_add v1 imm) v2 memory in
                Pair.pair Option.none (rv64_state_mk x1 (pc4 pc) mem1)
        }
    }

def exec_opimm (rd : Nat) (rs1 : Nat) (imm : Word)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (op : Word -> Word -> Word) : Pair (Option RV64Halt) RV64State :=
    match regs_read1 rs1 xregs {
        Pair.pair v1 x1 =>
            Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (op v1 imm) x1) (pc4 pc) memory)
    }

def exec_opimm_cmp (rd : Nat) (rs1 : Nat) (imm : Word)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (cmp : Word -> Word -> Bool) : Pair (Option RV64Halt) RV64State :=
    match regs_read1 rs1 xregs {
        Pair.pair v1 x1 =>
            Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (bool_word (cmp v1 imm)) x1) (pc4 pc) memory)
    }

def exec_shift_imm (rd : Nat) (rs1 : Nat) (shamt : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (shift : Nat -> Word -> Word) : Pair (Option RV64Halt) RV64State :=
    match regs_read1 rs1 xregs {
        Pair.pair v1 x1 =>
            Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (shift shamt v1) x1) (pc4 pc) memory)
    }

def exec_op (rd : Nat) (rs1 : Nat) (rs2 : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (op : Word -> Word -> Word) : Pair (Option RV64Halt) RV64State :=
    match regs_read2 rs1 rs2 xregs {
        Pair.pair vs x1 => match vs {
            Pair.pair v1 v2 =>
                Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (op v1 v2) x1) (pc4 pc) memory)
        }
    }

def exec_op_cmp (rd : Nat) (rs1 : Nat) (rs2 : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (cmp : Word -> Word -> Bool) : Pair (Option RV64Halt) RV64State :=
    match regs_read2 rs1 rs2 xregs {
        Pair.pair vs x1 => match vs {
            Pair.pair v1 v2 =>
                Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (bool_word (cmp v1 v2)) x1) (pc4 pc) memory)
        }
    }

def exec_shift_reg (rd : Nat) (rs1 : Nat) (rs2 : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (shift : Nat -> Word -> Word) : Pair (Option RV64Halt) RV64State :=
    match regs_read2 rs1 rs2 xregs {
        Pair.pair vs x1 => match vs {
            Pair.pair v1 v2 =>
                let sh : Nat := word_to_nat (word_take (Nat.of_i64 6) v2) in
                Pair.pair Option.none (rv64_state_mk (regs_write_rd rd (shift sh v1) x1) (pc4 pc) memory)
        }
    }

// ── M-extension exec helpers ──────────────────────────────────────────
// Match binders carry an unresolved type variable, so values that are
// read twice continue as typed parameters (the gap `motes/system`
// records); Word being Copy licenses the repeated reads there.

/// Sign- or zero-extend a 64-bit word to 128 bits.
def extend128 (sign : Bool) (w : Word) : Word :=
    word_cat w (word_replicate n64 (match sign {
        true => word_bit (Nat.sub n64 n1) w,
        false => false
    }))

/// mulh/mulhsu/mulhu: the high 64 bits of the 128-bit product. Each
/// operand is extended to 128 bits per `sx`/`sy` (true = sign), then
/// multiplied at that width -- the low 128 bits of the product are the
/// true product, which fits -- and the high half taken.
def exec_mulh (rd : Nat) (rs1 : Nat) (rs2 : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (sx : Bool) (sy : Bool) : Pair (Option RV64Halt) RV64State :=
    match regs_read2 rs1 rs2 xregs {
        Pair.pair vs x1 => match vs {
            Pair.pair v1 v2 =>
                let xe := extend128 sx v1 in
                let ye := extend128 sy v2 in
                let hi := word_drop n64 (word_mul xe ye) in
                Pair.pair Option.none (rv64_state_mk (regs_write_rd rd hi x1) (pc4 pc) memory)
        }
    }

/// div/divu entry: a zero divisor yields all-ones (both variants).
def exec_div (rd : Nat) (rs1 : Nat) (rs2 : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (signed : Bool) : Pair (Option RV64Halt) RV64State :=
    match regs_read2 rs1 rs2 xregs {
        Pair.pair vs x1 => match vs {
            Pair.pair v1 v2 => div_entry rd v1 v2 x1 signed pc memory
        }
    }

def div_entry (rd : Nat) (v1 : Word) (v2 : Word) (xregs : List Word) (signed : Bool)
    (pc : Word) (memory : List (Pair Word Word)) : Pair (Option RV64Halt) RV64State :=
    match word_beq v2 (word_replicate n64 false) {
        true =>
            Pair.pair Option.none
                (rv64_state_mk (regs_write_rd rd (word_replicate n64 true) xregs) (pc4 pc) memory),
        false => div_go rd v1 v2 xregs signed pc memory
    }

def div_go (rd : Nat) (v1 : Word) (v2 : Word) (xregs : List Word) (signed : Bool)
    (pc : Word) (memory : List (Pair Word Word)) : Pair (Option RV64Halt) RV64State :=
    match signed {
        false =>
            match word_divmod v1 v2 {
                Pair.pair q _ =>
                    Pair.pair Option.none (rv64_state_mk (regs_write_rd rd q xregs) (pc4 pc) memory)
            },
        true =>
            let xneg := word_bit (Nat.sub n64 n1) v1 in
            let yneg := word_bit (Nat.sub n64 n1) v2 in
            let ax := match xneg {
                true => word_neg v1,
                false => v1
            } in
            let ay := match yneg {
                true => word_neg v2,
                false => v2
            } in
            match word_divmod ax ay {
                Pair.pair q _ =>
                    let qs := match Bool.not (xneg == yneg) {
                        true => word_neg q,
                        false => q
                    } in
                    Pair.pair Option.none (rv64_state_mk (regs_write_rd rd qs xregs) (pc4 pc) memory)
            }
    }

/// rem/remu entry: a zero divisor yields the dividend (both variants).
def exec_rem (rd : Nat) (rs1 : Nat) (rs2 : Nat)
    (xregs : List Word) (pc : Word) (memory : List (Pair Word Word))
    (signed : Bool) : Pair (Option RV64Halt) RV64State :=
    match regs_read2 rs1 rs2 xregs {
        Pair.pair vs x1 => match vs {
            Pair.pair v1 v2 => rem_entry rd v1 v2 x1 signed pc memory
        }
    }

def rem_entry (rd : Nat) (v1 : Word) (v2 : Word) (xregs : List Word) (signed : Bool)
    (pc : Word) (memory : List (Pair Word Word)) : Pair (Option RV64Halt) RV64State :=
    match word_beq v2 (word_replicate n64 false) {
        true =>
            Pair.pair Option.none (rv64_state_mk (regs_write_rd rd v1 xregs) (pc4 pc) memory),
        false => rem_go rd v1 v2 xregs signed pc memory
    }

def rem_go (rd : Nat) (v1 : Word) (v2 : Word) (xregs : List Word) (signed : Bool)
    (pc : Word) (memory : List (Pair Word Word)) : Pair (Option RV64Halt) RV64State :=
    match signed {
        false =>
            match word_divmod v1 v2 {
                Pair.pair _ r =>
                    Pair.pair Option.none (rv64_state_mk (regs_write_rd rd r xregs) (pc4 pc) memory)
            },
        true =>
            let xneg := word_bit (Nat.sub n64 n1) v1 in
            let yneg := word_bit (Nat.sub n64 n1) v2 in
            let ax := match xneg {
                true => word_neg v1,
                false => v1
            } in
            let ay := match yneg {
                true => word_neg v2,
                false => v2
            } in
            match word_divmod ax ay {
                Pair.pair _ r =>
                    let rs := match xneg {
                        true => word_neg r,
                        false => r
                    } in
                    Pair.pair Option.none (rv64_state_mk (regs_write_rd rd rs xregs) (pc4 pc) memory)
            }
    }

// ── Step, run, and inspection ──────────────────────────────────────────

def rv64_fetch (pc : Word) (memory : List (Pair Word Word)) : Pair Word (List (Pair Word Word)) :=
    mem_read_n n4 pc memory

def rv64_step_parts (xregs : List Word) (pc : Word)
    (memory : List (Pair Word Word)) : Pair (Option RV64Halt) RV64State :=
    match rv64_fetch pc memory {
        Pair.pair inst mem1 =>
            match rv64_decode inst {
                Option.none => Pair.pair (Option.some RV64Halt.rv_halt_illegal) (rv64_state_mk xregs pc mem1),
                Option.some decoded => rv64_exec decoded xregs pc mem1
            }
    }

/// One step: fetch, decode, execute. The result pairs the next state
/// with WHY it stopped (None = keep running; Some reason = halted).
/// The pair shape (rather than Option) is what lets a runner inspect
/// the state AT the halt; the halting instruction changes no state, so
/// the halted state is the pre-instruction state with the fetch's
/// (content-identical) memory.
pub def rv64_step (s : RV64State) : Pair (Option RV64Halt) RV64State :=
    match s {
        { xregs, pc, memory } => rv64_step_parts xregs pc memory
    }

/// Run at most `n` steps; `Option.none` if the machine halts first.
pub def rv64_run (n : Nat) (s : RV64State) : Option RV64State :=
    match n {
        Nat.zero => Option.some s,
        Nat.succ k => match rv64_step s {
            Pair.pair reason s1 => match reason {
                Option.some _ => Option.none,
                Option.none => rv64_run k s1
            }
        }
    }

/// Run until the machine halts or `n` steps elapse, returning the final
/// state and the halt reason (None = fuel ran out) -- what the A2
/// harness compares against QEMU.
pub def rv64_run_halt (n : Nat) (s : RV64State) : Pair (Option RV64Halt) RV64State :=
    match n {
        Nat.zero => Pair.pair Option.none s,
        Nat.succ k => match rv64_step s {
            Pair.pair reason s1 => match reason {
                Option.some r => Pair.pair (Option.some r) s1,
                Option.none => rv64_run_halt k s1
            }
        }
    }

/// Register `i` of a state (x0 reads as zero). For tests and the A2
/// harness; out of range reads as zero.
pub def rv64_reg (i : Nat) (s : RV64State) : Word :=
    match s {
        { xregs, .. } => match regs_read1 i xregs {
            Pair.pair v _ => v
        }
    }

pub def rv64_pc (s : RV64State) : Word :=
    match s {
        { pc, .. } => pc
    }

/// Read the byte at `addr` in a state's memory (zero if absent).
pub def rv64_mem_read (addr : Word) (s : RV64State) : Word :=
    match s {
        { memory, .. } => match mem_read addr memory {
            Pair.pair v _ => v
        }
    }

/// Check registers and pc in ONE pass over the state. The state is
/// affine -- inspecting it twice is an error -- so tests and the A2
/// harness assert through this single-traversal inspector rather than
/// calling rv64_reg/rv64_pc repeatedly.
pub def rv64_expect (regs : List (Pair Nat Word)) (expected_pc : Word) (s : RV64State) : Bool :=
    match s {
        { xregs, pc, .. } =>
            Bool.and (regs_expect regs xregs) (word_beq pc expected_pc)
    }

def regs_expect (checks : List (Pair Nat Word)) (xregs : List Word) : Bool :=
    match checks {
        List.empty => true,
        List.cons c rest => match c {
            Pair.pair i expected =>
                match regs_read1 i xregs {
                    Pair.pair v x1 => Bool.and (word_beq v expected) (regs_expect rest x1)
                }
        }
    }

/// Load 4-byte instruction words at `base`, `base + 4`, ... into a
/// state's memory. For tests and the A2 harness.
pub def rv64_load (base : Word) (prog : List Word) (s : RV64State) : RV64State :=
    match s {
        { xregs, pc, memory } =>
            rv64_state_mk xregs pc (load_into base prog memory)
    }

/// Set the pc. For the A2 harness, which loads a program at a chosen base.
pub def rv64_set_pc (pc : Word) (s : RV64State) : RV64State :=
    match s {
        { xregs, memory, .. } => rv64_state_mk xregs pc memory
    }

/// Write register `i` (x0 stays hardwired to zero). For tests and the
/// harness, which set up syscall arguments.
pub def rv64_set_reg (i : Nat) (v : Word) (s : RV64State) : RV64State :=
    match s {
        { xregs, pc, memory } => rv64_state_mk (regs_write_rd i v xregs) pc memory
    }

/// Load byte words (8 bits each) at `base`, `base + 1`, ... For the A2
/// harness, which receives raw .text bytes from the toolchain; the
/// generated fixture converts each byte to a word at the trusted boundary.
pub def rv64_load_bytes (base : Word) (bytes : List Word) (s : RV64State) : RV64State :=
    match s {
        { xregs, pc, memory } =>
            rv64_state_mk xregs pc (load_bytes_into base bytes memory)
    }

/// Write one byte word at `addr` (the low 8 bits of `v` are stored).
/// For the A5 ELF loader, which copies PT_LOAD segments byte by byte.
pub def rv64_write_byte (addr : Word) (v : Word) (s : RV64State) : RV64State :=
    match s {
        { xregs, pc, memory } =>
            rv64_state_mk xregs pc (mem_write addr (word_take n8 v) memory)
    }

/// `#[terminating bytes]`: same transformed-sibling shape as `load_into`
/// above (address advanced, memory accumulated); the measure names the
/// parameter that structurally descends, and it holds.
#[terminating bytes]
def load_bytes_into (addr : Word) (bytes : List Word) (mem : List (Pair Word Word)) : List (Pair Word Word) :=
    match bytes {
        List.empty => mem,
        List.cons b rest =>
            load_bytes_into (word_add addr (wconst 1)) rest (mem_write addr b mem)
    }

/// `#[terminating prog]`: the address and memory arguments are TRANSFORMED
/// each step (advanced, accumulated), which is the shape the size-change
/// rule cannot read a decrease through -- the same situation
/// `init/src/buf.mo`'s `fill_f32` documents. Position 2 does descend
/// structurally, so the measure names it; the measure holds.
#[terminating prog]
def load_into (addr : Word) (prog : List Word) (mem : List (Pair Word Word)) : List (Pair Word Word) :=
    match prog {
        List.empty => mem,
        List.cons w rest =>
            load_into (word_add addr (wconst 4)) rest
                (mem_write_n n4 addr w mem)
    }

// ── Process model (A5) ────────────────────────────────────────────────
// A process wraps the machine with an output channel: byte words written
// by the write syscall. The machine level still halts on ECALL; the
// process level intercepts the halt reason and dispatches the syscall,
// so no instruction is fetched twice. Scope: write (a7 = 64) and exit
// (a7 = 93); unknown syscalls halt. Simplifications, recorded: every fd
// appends to the one output channel, and the byte count is read through
// word_to_nat, so counts must stay small (Peano cost is O(value)) -- a
// reference-model limitation, not a hardware one.

pub struct RV64Process {
    machine : RV64State,
    output : List Word
}

pub def rv64_proc_mk (machine : RV64State) (output : List Word) : RV64Process :=
    { machine := machine, output := output }

pub def rv64_proc_zero : RV64Process := rv64_proc_mk rv64_state_zero List.empty

def n10 : Nat := Nat.of_i64 10
def n11 : Nat := Nat.of_i64 11
def n12r : Nat := Nat.of_i64 12
def n17 : Nat := Nat.of_i64 17

/// Split the low n*8 bits of `w` into n byte words, least significant
/// first.
def bytes_of (n : Nat) (w : Word) : List Word :=
    match n {
        Nat.zero => List.empty,
        Nat.succ k => List.cons (word_take n8 w) (bytes_of k (word_drop n8 w))
    }

/// write(fd=a0, buf=a1, count=a2): append the count bytes at buf to the
/// output channel, set a0 := count, advance pc, keep running. The count
/// word goes through a typed helper because a match binder carries an
/// unresolved type and Copy Word cannot apply to it (the gap
/// `motes/system` records).
def syscall_write (xregs : List Word) (pc : Word)
    (memory : List (Pair Word Word)) (output : List Word) : Pair Bool RV64Process :=
    match regs_read1 n10 xregs {
        Pair.pair fd x1 =>
            match regs_read1 n11 x1 {
                Pair.pair buf x2 =>
                    match regs_read1 n12r x2 {
                        Pair.pair countw x3 =>
                            syscall_write_count buf countw x3 pc memory output
                    }
            }
    }

def syscall_write_count (buf : Word) (countw : Word) (xregs : List Word) (pc : Word)
    (memory : List (Pair Word Word)) (output : List Word) : Pair Bool RV64Process :=
    let count : Nat := word_to_nat (word_take n8 countw) in
    match mem_read_n count buf memory {
        Pair.pair data mem1 =>
            let new_bytes : List Word := bytes_of count data in
            let out2 : List Word := List.append output new_bytes in
            Pair.pair false
                (rv64_proc_mk
                    (rv64_state_mk (regs_write n10 countw xregs) (pc4 pc) mem1)
                    out2)
    }

/// Dispatch the syscall in a7. exit (93) halts with the code left in
/// a0 for the harness; write (64) appends to the output channel and
/// continues; anything else halts.
def syscall_dispatch (m : RV64State) (output : List Word) : Pair Bool RV64Process :=
    match m {
        { xregs, pc, memory } =>
            match regs_read1 n17 xregs {
                Pair.pair a7w x1 =>
                    let a7 : Nat := word_to_nat (word_take n8 a7w) in
                    match nat_is a7 93 {
                        true => Pair.pair true (rv64_proc_mk (rv64_state_mk x1 pc memory) output),
                        false => match nat_is a7 64 {
                            true => syscall_write x1 pc memory output,
                            false => Pair.pair true (rv64_proc_mk (rv64_state_mk x1 pc memory) output)
                        }
                    }
            }
    }

/// One process step: run the machine step; on an ECALL halt, dispatch
/// the syscall instead of stopping. The result pairs whether the
/// PROCESS halted (exit, ebreak, illegal, unknown syscall) with the
/// process.
pub def rv64_proc_step (p : RV64Process) : Pair Bool RV64Process :=
    match p {
        { machine, output } =>
            match rv64_step machine {
                Pair.pair reason m1 =>
                    match reason {
                        Option.none => Pair.pair false (rv64_proc_mk m1 output),
                        Option.some r => match r {
                            RV64Halt.rv_halt_ecall => syscall_dispatch m1 output,
                            _ => Pair.pair true (rv64_proc_mk m1 output)
                        }
                    }
            }
    }

/// Run the process until it halts or `n` steps elapse.
pub def rv64_proc_run_halt (n : Nat) (p : RV64Process) : Pair Bool RV64Process :=
    match n {
        Nat.zero => Pair.pair false p,
        Nat.succ k => match rv64_proc_step p {
            Pair.pair halted p1 => match halted {
                true => Pair.pair true p1,
                false => rv64_proc_run_halt k p1
            }
        }
    }

/// Register `i` of the process's machine.
pub def rv64_proc_reg (i : Nat) (p : RV64Process) : Word :=
    match p {
        { machine, .. } => rv64_reg i machine
    }

/// The output channel, as byte words, in write order.
pub def rv64_proc_output (p : RV64Process) : List Word :=
    match p {
        { output, .. } => output
    }

/// Check the output channel and the exit code (low byte of a0) in ONE
/// pass -- the process is affine, so inspecting it twice is an error.
pub def rv64_proc_expect (expected_out : List Word) (expected_exit : Word) (p : RV64Process) : Bool :=
    match p {
        { machine, output } =>
            Bool.and (words_beq expected_out output)
                (word_beq (word_take n8 (rv64_reg (Nat.of_i64 10) machine)) expected_exit)
    }

/// Check the output channel against expected byte words in one pass.
pub def rv64_proc_output_beq (expected : List Word) (p : RV64Process) : Bool :=
    match p {
        { output, .. } => words_beq expected output
    }

def words_beq (xs : List Word) (ys : List Word) : Bool :=
    match xs {
        List.empty => match ys {
            List.empty => true,
            _ => false
        },
        List.cons x xt => match ys {
            List.empty => false,
            List.cons y yt => Bool.and (word_beq x y) (words_beq xt yt)
        }
    }
