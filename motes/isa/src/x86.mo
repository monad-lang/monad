/// The x86-64 machine model: state, fetch, decoder, exec, step --
/// A4.1 of plans/bootstrapping/isa-formalization-and-verified-compiler.md.
///
/// SCOPE: the emitted subset measured 2026-12-29 (48 mnemonics,
/// integer-only -- F64 ops live in C runtime natives, never in
/// generated code). Covered: REX prefixes; the ALU matrix
/// (add/or/adc/sbb/and/sub/xor/cmp) in register and immediate forms;
/// test; mov (register, immediate, r/m forms); lea; movzx/movsx/
/// movsxd; inc/dec; imul (one/two/three-operand); div/idiv; cdq/cqo/
/// cdqe; shifts (shl/shr/sar, immediate/1/CL counts); push/pop;
/// call/ret/jmp (relative and indirect); jcc (short and near); setcc;
/// xchg; nop (0x90 and 0F 1F); syscall as the halt boundary. NOT
/// modelled (decode fails, giving the illegal halt): 16-bit operand
/// forms (0x66), address-size override, segment/lock/rep prefixes,
/// string ops, x87/SSE, cmov, loop, enter/leave, pushf/popf, moffs
/// movs, not/neg/mul, and the parity flag -- the P/NP condition codes
/// are rejected at decode. Flags modelled: CF/ZF/SF/OF.
///
/// REPRESENTATION (same foundations as lib::rv64): words are `Word`
/// (Copy, little-endian); memory is the sparse association list from
/// lib::mem; the register file is a `List Word` of exactly 16 words
/// (rax rcx rdx rbx rsp rbp rsi rdi r8-r15). Instructions decode from
/// a 15-byte fetch; the decoder returns the instruction and its byte
/// length, and the step advances rip by that length. Immediates and
/// displacements are sign-extended to 64 bits at decode; exec masks
/// to the operand width. 32-bit register writes zero the upper half;
/// 8/16-bit writes preserve it.
///
/// RECORDED SEMANTIC CHOICES where hardware leaves things undefined:
/// shift counts mask to 6 bits (64-bit operand) or 5 bits (narrower)
/// and clamp to the width; OF reads false for shift counts above 1;
/// a zero count leaves flags and destination untouched. imul leaves
/// SF/ZF unchanged; div/idiv leave all flags unchanged. A zero
/// divisor or an unrepresentable quotient halts with
/// x86_halt_divide_error. RIP-relative addressing uses the next
/// instruction's rip, passed to exec by the step.
///
/// AFFINITY: the state is threaded linearly; reads that must keep
/// their structure go through single-traversal helpers that return
/// it. `Word`, `Nat`, `Bool`, `X86Flags`, `X86RM`, `X86Src` and `Rex`
/// are Copy, which licenses the read-and-keep shapes; match binders
/// are handed to typed parameters before any second use (the gap
/// `motes/system` records).

use lib::word {
    Word, word_of_bits, nat_to_word, word_to_nat, word_replicate,
    word_beq,
    word_add, word_sub, word_neg,
    word_and, word_or, word_xor,
    word_shl, word_shr, word_sar,
    word_take, word_drop, word_slice, word_cat, word_bit,
    word_mul_wide, word_divmod,
}

use lib::mem {mem_read, mem_write, mem_read_n, mem_write_n}

// ── Constants ─────────────────────────────────────────────────────────

def n1 : Nat := Nat.of_i64 1
def n2 : Nat := Nat.of_i64 2
def n3 : Nat := Nat.of_i64 3
def n4 : Nat := Nat.of_i64 4
def n6 : Nat := Nat.of_i64 6
def n8 : Nat := Nat.of_i64 8
def n15 : Nat := Nat.of_i64 15
def n16 : Nat := Nat.of_i64 16
def n32 : Nat := Nat.of_i64 32
def n64 : Nat := Nat.of_i64 64

/// A 64-bit constant word from a small I64 (Peano cost is O(value)).
def wconst (n : I64) : Word := nat_to_word n64 (Nat.of_i64 n)

/// An 8-bit constant word (byte literals in the decoder).
def w8c (k : I64) : Word := nat_to_word n8 (Nat.of_i64 k)

/// The word 1 at width w.
def wone (w : Nat) : Word := nat_to_word w (Nat.of_i64 1)

def nat_is (n : Nat) (k : I64) : Bool := Nat.eq n (Nat.of_i64 k)

/// 0 or 1 at width w, from a Bool.
def wbool (w : Nat) (b : Bool) : Word :=
    match b {
        true => wone w,
        false => word_replicate w false
    }

// Peano div/mod on small Nats, copied from lib::word (private there);
// init has no Nat division. Small values only (opcode fields, counts).
def nat_mod (a b : Nat) : Nat :=
    match a {
        Nat.zero => Nat.zero,
        Nat.succ k => match b {
            Nat.zero => Nat.zero,
            Nat.succ _ =>
                let r := nat_mod k b in
                if Nat.eq (Nat.succ r) b then Nat.zero else Nat.succ r
        }
    }

def nat_div (a b : Nat) : Nat :=
    match a {
        Nat.zero => Nat.zero,
        Nat.succ k => match b {
            Nat.zero => Nat.zero,
            Nat.succ _ =>
                let r := nat_mod k b in
                if Nat.eq (Nat.succ r) b
                then Nat.succ (nat_div k b)
                else nat_div k b
        }
    }

// ── Flags ─────────────────────────────────────────────────────────────

pub struct X86Flags {
    cf : Bool,
    zf : Bool,
    sf : Bool,
    of : Bool
}

/// Flags are four immutable bits, routinely read and rebuilt -- the
/// same aliasing argument `lib::word` makes for `Word`.
pub instance Copy X86Flags {
    def copy (f : X86Flags) : Pair X86Flags X86Flags := Pair.pair f f
}

pub def x86_flags_mk (cf : Bool) (zf : Bool) (sf : Bool) (of : Bool) : X86Flags :=
    { cf := cf, zf := zf, sf := sf, of := of }

/// The sign bit at width w (bit w-1).
def sign_at (w : Nat) (x : Word) : Bool := word_bit (Nat.sub w n1) x

def word_is_zero (w : Nat) (x : Word) : Bool := word_beq x (word_replicate w false)

/// Logic-op flags (and/or/xor/test): CF=OF=0, ZF/SF from the result.
def flags_logic (w : Nat) (r : Word) : X86Flags :=
    x86_flags_mk false (word_is_zero w r) (sign_at w r) false

/// Add flags. The carry out is read at width w+1 (inputs zero-extended
/// by one bit, so nothing wraps before the carry bit); OF is the sign
/// rule. `cin` is the carry in (adc; false for add/inc).
def flags_add (w : Nat) (x : Word) (y : Word) (r : Word) (cin : Bool) : X86Flags :=
    let wp1 := Nat.succ w in
    let xe := word_cat x (word_replicate n1 false) in
    let ye := word_cat y (word_replicate n1 false) in
    let sum := match cin {
        true => word_add (word_add xe ye) (wone wp1),
        false => word_add xe ye
    } in
    let cf := word_bit w sum in
    let of := match sign_at w x == sign_at w y {
        true => Bool.not (sign_at w r == sign_at w x),
        false => false
    } in
    x86_flags_mk cf (word_is_zero w r) (sign_at w r) of

/// Subtract flags (sub/cmp/sbb/dec). The borrow out is bit w of the
/// width-(w+1) difference; OF is the sign rule. `cin` is the borrow in
/// (sbb; false for sub/cmp/dec).
def flags_sub (w : Nat) (x : Word) (y : Word) (r : Word) (cin : Bool) : X86Flags :=
    let wp1 := Nat.succ w in
    let xe := word_cat x (word_replicate n1 false) in
    let ye := word_cat y (word_replicate n1 false) in
    let d := match cin {
        true => word_sub (word_sub xe ye) (wone wp1),
        false => word_sub xe ye
    } in
    let cf := word_bit w d in
    let of := match sign_at w x == sign_at w y {
        true => false,
        false => Bool.not (sign_at w r == sign_at w x)
    } in
    x86_flags_mk cf (word_is_zero w r) (sign_at w r) of

/// inc/dec flags: like add/sub 1 but CF is preserved.
def flags_inc (w : Nat) (x : Word) (r : Word) (old_cf : Bool) : X86Flags :=
    match flags_add w x (wone w) r false {
        { cf, zf, sf, of } => x86_flags_mk old_cf zf sf of
    }

def flags_dec (w : Nat) (x : Word) (r : Word) (old_cf : Bool) : X86Flags :=
    match flags_sub w x (wone w) r false {
        { cf, zf, sf, of } => x86_flags_mk old_cf zf sf of
    }

/// Shift flags for a count n with 1 <= n <= w (the caller clamps).
/// CF is the last bit shifted out; OF follows the count-1 rule and
/// reads false above 1 (hardware: undefined -- recorded).
def flags_shl (w : Nat) (x : Word) (r : Word) (n : Nat) : X86Flags :=
    let cf := word_bit (Nat.sub w n) x in
    let of := match nat_is n 1 {
        true => Bool.not (sign_at w r == sign_at w x),
        false => false
    } in
    x86_flags_mk cf (word_is_zero w r) (sign_at w r) of

def flags_shr (w : Nat) (x : Word) (r : Word) (n : Nat) : X86Flags :=
    let cf := word_bit (Nat.sub n n1) x in
    let of := match nat_is n 1 {
        true => sign_at w x,
        false => false
    } in
    x86_flags_mk cf (word_is_zero w r) (sign_at w r) of

def flags_sar (w : Nat) (x : Word) (r : Word) (n : Nat) : X86Flags :=
    let cf := word_bit (Nat.sub n n1) x in
    x86_flags_mk cf (word_is_zero w r) (sign_at w r) false

/// The signed product fits in w bits when the 2w-bit product equals
/// the sign-extension of its low half -- the imul CF/OF rule.
def imul_fits (w : Nat) (wide : Word) : Bool :=
    let lo := word_take w wide in
    word_beq (word_drop w wide) (word_replicate w (sign_at w lo))

/// Condition-code evaluation (the low nibble of jcc/setcc opcodes).
/// Codes 10/11 (parity) are rejected at decode; the fallback is
/// unreachable.
def cc_eval (cc : Nat) (f : X86Flags) : Bool :=
    if nat_is cc 0 then f.of
    else if nat_is cc 1 then Bool.not f.of
    else if nat_is cc 2 then f.cf
    else if nat_is cc 3 then Bool.not f.cf
    else if nat_is cc 4 then f.zf
    else if nat_is cc 5 then Bool.not f.zf
    else if nat_is cc 6 then Bool.or f.cf f.zf
    else if nat_is cc 7 then Bool.and (Bool.not f.cf) (Bool.not f.zf)
    else if nat_is cc 8 then f.sf
    else if nat_is cc 9 then Bool.not f.sf
    else if nat_is cc 12 then Bool.not (f.sf == f.of)
    else if nat_is cc 13 then f.sf == f.of
    else if nat_is cc 14 then Bool.or f.zf (Bool.not (f.sf == f.of))
    else if nat_is cc 15 then Bool.and (Bool.not f.zf) (f.sf == f.of)
    else false

// ── Operands and instructions ─────────────────────────────────────────

/// A decoded r/m operand. Register indices are 0-15; 16 is the
/// no-register sentinel (SIB with no base or no index). `scale` is a
/// shift amount (0-3). `disp` is sign-extended to 64 bits at decode.
/// `rip_rel` marks the mod=00 r/m=101 form: the base is the next
/// instruction's rip.
pub type X86RM {
    x86_rm_reg (r : Nat),
    x86_rm_mem (base : Nat) (index : Nat) (scale : Nat) (disp : Word) (rip_rel : Bool)
}

/// Operand descriptors are immutable and read twice in exec (once to
/// read, once to write) -- the same aliasing argument as `Word`.
pub instance Copy X86RM {
    def copy (x : X86RM) : Pair X86RM X86RM := Pair.pair x x
}

pub type X86Src {
    x86_src_rm (rm : X86RM),
    x86_src_imm (v : Word)
}

pub instance Copy X86Src {
    def copy (x : X86Src) : Pair X86Src X86Src := Pair.pair x x
}

pub type X86Alu {
    x86_alu_add,
    x86_alu_or,
    x86_alu_adc,
    x86_alu_sbb,
    x86_alu_and,
    x86_alu_sub,
    x86_alu_xor,
    x86_alu_cmp
}

pub type X86Shift {
    x86_sh_shl,
    x86_sh_shr,
    x86_sh_sar
}

/// A three-constructor enum, matched twice in exec_shift_go.
pub instance Copy X86Shift {
    def copy (x : X86Shift) : Pair X86Shift X86Shift := Pair.pair x x
}

pub type X86Count {
    x86_count_imm (n : Nat),
    x86_count_cl
}

/// One constructor per instruction family; the operand width `w` is
/// 8, 32 or 64 (16-bit operand forms are not modelled). Immediates
/// arrive sign-extended to 64 bits and are masked to `w` at exec.
pub type X86Inst {
    x86_alu (a : X86Alu) (w : Nat) (dst : X86RM) (src : X86Src),
    x86_test (w : Nat) (dst : X86RM) (src : X86Src),
    x86_mov (w : Nat) (dst : X86RM) (src : X86Src),
    x86_lea (w : Nat) (dst : Nat) (src : X86RM),
    x86_movzx (w : Nat) (dst : Nat) (src : X86RM) (sw : Nat),
    x86_movsx (w : Nat) (dst : Nat) (src : X86RM) (sw : Nat),
    x86_movsxd (dst : Nat) (src : X86RM),
    x86_inc (w : Nat) (rm : X86RM),
    x86_dec (w : Nat) (rm : X86RM),
    x86_imul1 (w : Nat) (rm : X86RM),
    x86_imul2 (w : Nat) (dst : Nat) (src : X86RM),
    x86_imul3 (w : Nat) (dst : Nat) (src : X86RM) (imm : Word),
    x86_div (w : Nat) (rm : X86RM),
    x86_idiv (w : Nat) (rm : X86RM),
    x86_cdq (w : Nat),
    x86_cdqe,
    x86_shift (sh : X86Shift) (w : Nat) (rm : X86RM) (count : X86Count),
    x86_push (src : X86Src),
    x86_pop (dst : X86RM),
    x86_call (rel : Word),
    x86_call_rm (rm : X86RM),
    x86_ret,
    x86_jmp (rel : Word),
    x86_jmp_rm (rm : X86RM),
    x86_jcc (cc : Nat) (rel : Word),
    x86_setcc (cc : Nat) (rm : X86RM),
    x86_xchg (w : Nat) (a : X86RM) (b : X86RM),
    x86_nop,
    x86_syscall
}

pub type X86Halt {
    x86_halt_syscall,
    x86_halt_illegal,
    x86_halt_divide_error
}

// ── State ─────────────────────────────────────────────────────────────

pub struct X86State {
    regs : List Word,
    flags : X86Flags,
    rip : Word,
    memory : List (Pair Word Word)
}

pub def x86_state_mk (regs : List Word) (flags : X86Flags) (rip : Word)
    (memory : List (Pair Word Word)) : X86State :=
    { regs := regs, flags := flags, rip := rip, memory := memory }

def words_replicate (n : Nat) (w : Word) : List Word :=
    match n {
        Nat.zero => List.empty,
        Nat.succ k => List.cons w (words_replicate k w)
    }

/// All registers zero, flags clear, rip zero, empty memory.
pub def x86_state_zero : X86State :=
    x86_state_mk (words_replicate n16 (word_replicate n64 false))
        (x86_flags_mk false false false false)
        (word_replicate n64 false) List.empty

// ── Register file ─────────────────────────────────────────────────────

/// Read register `i`, returning the file unchanged. Out of range
/// reads as zero (callers stay in 0-15; the no-register sentinel 16
/// is handled by reg_read_or_zero below).
def reg_read (i : Nat) (xs : List Word) : Pair Word (List Word) :=
    match xs {
        List.empty => Pair.pair (word_replicate n64 false) List.empty,
        List.cons x xt => match i {
            Nat.zero => Pair.pair x (List.cons x xt),
            Nat.succ k =>
                match reg_read k xt {
                    Pair.pair v rest => Pair.pair v (List.cons x rest)
                }
        }
    }

/// Register `i`, or zero when `i` is 16 (the no-register sentinel);
/// the file comes back unchanged.
def reg_read_or_zero (i : Nat) (xs : List Word) : Pair Word (List Word) :=
    match nat_is i 16 {
        true => Pair.pair (word_replicate n64 false) xs,
        false => reg_read i xs
    }

/// The value a width-w write leaves in a 64-bit register: 64-bit
/// writes replace, 32-bit writes zero the upper half, narrower writes
/// preserve it.
def merge_w (w : Nat) (old : Word) (v : Word) : Word :=
    if nat_is w 64 then v
    else if nat_is w 32 then word_cat (word_take n32 v) (word_replicate n32 false)
    else word_cat (word_take w v) (word_drop w old)

def reg_write_w (i : Nat) (w : Nat) (v : Word) (xs : List Word) : List Word :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match i {
            Nat.zero => List.cons (merge_w w x v) xt,
            Nat.succ k => List.cons x (reg_write_w k w v xt)
        }
    }

// ── Operand access ────────────────────────────────────────────────────

/// The operand width in bytes.
def width_bytes (w : Nat) : Nat :=
    if nat_is w 8 then n1
    else if nat_is w 16 then n2
    else if nat_is w 32 then n4
    else n8

/// The effective address of a memory operand: base + (index << scale)
/// + disp, where a 16 base/index reads as zero and rip_rel substitutes
/// the next rip for the base. The register file comes back unchanged.
def rm_addr (base : Nat) (index : Nat) (scale : Nat) (disp : Word) (rip_rel : Bool)
    (regs : List Word) (next_rip : Word) : Pair Word (List Word) :=
    match reg_read_or_zero base regs {
        Pair.pair bv r1 =>
            match reg_read_or_zero index r1 {
                Pair.pair iv r2 =>
                    let b := match rip_rel {
                        true => next_rip,
                        false => bv
                    } in
                    let i := word_shl scale iv in
                    Pair.pair (word_add (word_add b i) disp) r2
            }
    }

/// Read a width-w operand; the value comes back exactly w bits wide,
/// with the register file and memory unchanged.
def rm_read (w : Nat) (rm : X86RM) (regs : List Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair Word (Pair (List Word) (List (Pair Word Word))) :=
    match rm {
        X86RM.x86_rm_reg r =>
            match reg_read r regs {
                Pair.pair v r1 => Pair.pair (word_take w v) (Pair.pair r1 memory)
            },
        X86RM.x86_rm_mem base index scale disp rip_rel =>
            match rm_addr base index scale disp rip_rel regs next_rip {
                Pair.pair addr r1 =>
                    match mem_read_n (width_bytes w) addr memory {
                        Pair.pair v m1 => Pair.pair v (Pair.pair r1 m1)
                    }
            }
    }

/// Write a width-w value to an operand; returns the new register file
/// and memory.
def rm_write (w : Nat) (rm : X86RM) (v : Word) (regs : List Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (List Word) (List (Pair Word Word)) :=
    match rm {
        X86RM.x86_rm_reg r => Pair.pair (reg_write_w r w v regs) memory,
        X86RM.x86_rm_mem base index scale disp rip_rel =>
            match rm_addr base index scale disp rip_rel regs next_rip {
                Pair.pair addr r1 =>
                    Pair.pair r1 (mem_write_n (width_bytes w) addr (word_take w v) memory)
            }
    }

/// Read a source operand (r/m or immediate) at width w.
def src_read (w : Nat) (src : X86Src) (regs : List Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair Word (Pair (List Word) (List (Pair Word Word))) :=
    match src {
        X86Src.x86_src_rm rm => rm_read w rm regs next_rip memory,
        X86Src.x86_src_imm v => Pair.pair (word_take w v) (Pair.pair regs memory)
    }

// ── Decoder ───────────────────────────────────────────────────────────
// Bytes are 8-bit words, little-endian in memory. The decoder consumes
// a prefix of the fetched bytes and returns the instruction together
// with the remaining bytes; the step derives the length from what is
// left. All multi-byte fields are little-endian.

/// The REX prefix (0x40-0x4F): 0100 WRXB.
struct Rex {
    w : Bool,
    r : Bool,
    x : Bool,
    b : Bool
}

pub instance Copy Rex {
    def copy (x : Rex) : Pair Rex Rex := Pair.pair x x
}

def rex_mk (w : Bool) (r : Bool) (x : Bool) (b : Bool) : Rex :=
    { w := w, r := r, x := x, b := b }

def no_rex : Rex := rex_mk false false false false

def is_rex (b : Word) : Bool := word_beq (word_and b (w8c 0xF0)) (w8c 0x40)

def rex_of (b : Word) : Rex :=
    rex_mk (word_bit n3 b) (word_bit n2 b) (word_bit n1 b) (word_bit Nat.zero b)

/// The operand size: 64 bits with REX.W, 32 without (16-bit forms are
/// not modelled).
def opsize (rex : Rex) : Nat :=
    match rex.w {
        true => n64,
        false => n32
    }

/// Split the first n bytes off; None when the list is shorter.
def take_bytes (n : Nat) (bs : List Word) : Option (Pair (List Word) (List Word)) :=
    match n {
        Nat.zero => Option.some (Pair.pair List.empty bs),
        Nat.succ k => match bs {
            List.empty => Option.none,
            List.cons b t =>
                match take_bytes k t {
                    Option.none => Option.none,
                    Option.some p => match p {
                        Pair.pair hd rest => Option.some (Pair.pair (List.cons b hd) rest)
                    }
                }
        }
    }

/// Assemble little-endian bytes (first = least significant) into a word.
def word_of_bytes (bs : List Word) : Word :=
    match bs {
        List.empty => word_of_bits List.empty,
        List.cons b t => word_cat (word_take n8 b) (word_of_bytes t)
    }

/// Sign-extend the low `from` bits of `v` to 64 bits.
def sext64 (from : Nat) (v : Word) : Word :=
    word_cat (word_take from v)
        (word_replicate (Nat.sub n64 from) (word_bit (Nat.sub from n1) v))

/// Read `n` little-endian bytes as an immediate: sign-extended to 64
/// bits for n < 8, raw for n = 8. Returns the value and the rest.
def dec_imm (n : Nat) (bs : List Word) : Option (Pair Word (List Word)) :=
    match take_bytes n bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair raw rest =>
                let v := word_of_bytes raw in
                match nat_is n 8 {
                    true => Option.some (Pair.pair v rest),
                    false => Option.some (Pair.pair (sext64 (Nat.mul n n8) v) rest)
                }
        }
    }

/// The ModRM decode result: the r/m operand, the reg field with REX.R
/// applied, the raw reg field (opcode-extension digits ignore REX.R),
/// and the remaining bytes.
struct ModrmOut {
    rm : X86RM,
    reg : Nat,
    reg_raw : Nat,
    rest : List Word
}

def modrm_mk (rm : X86RM) (reg : Nat) (reg_raw : Nat) (rest : List Word) : ModrmOut :=
    { rm := rm, reg := reg, reg_raw := reg_raw, rest := rest }

def dec_modrm (rex : Rex) (bs : List Word) : Option ModrmOut :=
    match bs {
        List.empty => Option.none,
        List.cons m rest => dec_modrm_byte rex m rest
    }

def dec_modrm_byte (rex : Rex) (m : Word) (rest : List Word) : Option ModrmOut :=
    let mod := word_to_nat (word_slice n6 n2 m) in
    let reg_raw := word_to_nat (word_slice n3 n3 m) in
    let rmf := word_to_nat (word_take n3 m) in
    let reg := match rex.r {
        true => Nat.add reg_raw n8,
        false => reg_raw
    } in
    match nat_is mod 3 {
        true =>
            let r := match rex.b {
                true => Nat.add rmf n8,
                false => rmf
            } in
            Option.some (modrm_mk (X86RM.x86_rm_reg r) reg reg_raw rest),
        false => dec_modrm_mem rex mod reg reg_raw rmf rest
    }

/// mod != 3: memory operand, with SIB when r/m = 100.
def dec_modrm_mem (rex : Rex) (mod : Nat) (reg : Nat) (reg_raw : Nat) (rmf : Nat)
    (bs : List Word) : Option ModrmOut :=
    match nat_is rmf 4 {
        true => dec_sib rex mod reg reg_raw bs,
        false => dec_rm_disp rex mod reg reg_raw rmf bs
    }

/// No SIB: mod=00 r/m=101 is RIP-relative disp32; mod=00 otherwise
/// has no displacement; mod=01/10 read disp8/disp32.
def dec_rm_disp (rex : Rex) (mod : Nat) (reg : Nat) (reg_raw : Nat) (rmf : Nat)
    (bs : List Word) : Option ModrmOut :=
    match nat_is mod 0 {
        true =>
            match nat_is rmf 5 {
                true => dec_disp32_rip reg reg_raw bs,
                false =>
                    let base := match rex.b {
                        true => Nat.add rmf n8,
                        false => rmf
                    } in
                    Option.some (modrm_mk
                        (X86RM.x86_rm_mem base n16 Nat.zero (word_replicate n64 false) false)
                        reg reg_raw bs)
            },
        false => dec_disp rex mod reg reg_raw rmf bs
    }

/// mod=01/10 without SIB: base = r/m (+8 with REX.B), displacement
/// of 1 or 4 bytes, sign-extended.
def dec_disp (rex : Rex) (mod : Nat) (reg : Nat) (reg_raw : Nat) (rmf : Nat)
    (bs : List Word) : Option ModrmOut :=
    let base := match rex.b {
        true => Nat.add rmf n8,
        false => rmf
    } in
    let nb := match nat_is mod 1 {
        true => n1,
        false => n4
    } in
    match dec_imm nb bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair disp rest =>
                Option.some (modrm_mk
                    (X86RM.x86_rm_mem base n16 Nat.zero disp false) reg reg_raw rest)
        }
    }

/// mod=00 r/m=101: RIP-relative disp32.
def dec_disp32_rip (reg : Nat) (reg_raw : Nat) (bs : List Word) : Option ModrmOut :=
    match dec_imm n4 bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair disp rest =>
                Option.some (modrm_mk
                    (X86RM.x86_rm_mem n16 n16 Nat.zero disp true) reg reg_raw rest)
        }
    }

/// SIB byte: scale, index, base. Index field 4 means no index only
/// when REX.X is clear; base field 5 with mod=00 means no base only
/// when REX.B is clear.
def dec_sib (rex : Rex) (mod : Nat) (reg : Nat) (reg_raw : Nat)
    (bs : List Word) : Option ModrmOut :=
    match bs {
        List.empty => Option.none,
        List.cons s rest => dec_sib_byte rex mod reg reg_raw s rest
    }

def dec_sib_byte (rex : Rex) (mod : Nat) (reg : Nat) (reg_raw : Nat) (s : Word)
    (rest : List Word) : Option ModrmOut :=
    let scale := word_to_nat (word_slice n6 n2 s) in
    let idxf := word_to_nat (word_slice n3 n3 s) in
    let basef := word_to_nat (word_take n3 s) in
    let index := match Bool.and (nat_is idxf 4) (Bool.not rex.x) {
        true => n16,
        false => match rex.x {
            true => Nat.add idxf n8,
            false => idxf
        }
    } in
    dec_sib_base rex mod reg reg_raw scale index basef rest

def dec_sib_base (rex : Rex) (mod : Nat) (reg : Nat) (reg_raw : Nat) (scale : Nat)
    (index : Nat) (basef : Nat) (bs : List Word) : Option ModrmOut :=
    match nat_is mod 0 {
        true =>
            match Bool.and (nat_is basef 5) (Bool.not rex.b) {
                true =>
                    match dec_imm n4 bs {
                        Option.none => Option.none,
                        Option.some p => match p {
                            Pair.pair disp rest =>
                                Option.some (modrm_mk
                                    (X86RM.x86_rm_mem n16 index scale disp false)
                                    reg reg_raw rest)
                        }
                    },
                false =>
                    let base := match rex.b {
                        true => Nat.add basef n8,
                        false => basef
                    } in
                    Option.some (modrm_mk
                        (X86RM.x86_rm_mem base index scale (word_replicate n64 false) false)
                        reg reg_raw bs)
            },
        false => dec_sib_disp rex mod reg reg_raw scale index basef bs
    }

def dec_sib_disp (rex : Rex) (mod : Nat) (reg : Nat) (reg_raw : Nat) (scale : Nat)
    (index : Nat) (basef : Nat) (bs : List Word) : Option ModrmOut :=
    let base := match rex.b {
        true => Nat.add basef n8,
        false => basef
    } in
    let nb := match nat_is mod 1 {
        true => n1,
        false => n4
    } in
    match dec_imm nb bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair disp rest =>
                Option.some (modrm_mk
                    (X86RM.x86_rm_mem base index scale disp false) reg reg_raw rest)
        }
    }

// ── Opcode dispatch ───────────────────────────────────────────────────

/// The length and the list back, in one traversal (an affine list
/// cannot be walked twice on one path).
def len_keep_words (bs : List Word) : Pair I64 (List Word) :=
    match bs {
        List.empty => Pair.pair 0i64 List.empty,
        List.cons b t =>
            match len_keep_words t {
                Pair.pair n t1 => Pair.pair (I64.add n 1i64) (List.cons b t1)
            }
    }

/// Decode one instruction from the front of `bs`; returns the
/// instruction and its length in bytes.
pub def x86_decode (bs : List Word) : Option (Pair X86Inst Nat) :=
    match len_keep_words bs {
        Pair.pair total bs1 =>
            match decode_inst bs1 {
                Option.none => Option.none,
                Option.some p => match p {
                    Pair.pair inst rest =>
                        Option.some (Pair.pair inst
                            (Nat.of_i64 (I64.sub total (List.length rest))))
                }
            }
    }

def decode_inst (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match bs {
        List.empty => Option.none,
        List.cons b0 rest => dec_first b0 rest
    }

def dec_first (b0 : Word) (rest : List Word) : Option (Pair X86Inst (List Word)) :=
    match is_rex b0 {
        true => dec_op (rex_of b0) rest,
        false => dec_op no_rex (List.cons b0 rest)
    }

def dec_op (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match bs {
        List.empty => Option.none,
        List.cons op rest => dec_opcode rex op rest
    }

def dec_opcode (rex : Rex) (op : Word) (rest : List Word) : Option (Pair X86Inst (List Word)) :=
    let k := word_to_nat op in
    match nat_is k 15 {
        true => dec_op2 rex rest,
        false => dec_op1 rex k rest
    }

def dec_op1 (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if Nat.lt k (Nat.of_i64 0x40) then dec_alu_matrix rex k bs
    else if Nat.lt k (Nat.of_i64 0x50) then Option.none
    else if Nat.lt k (Nat.of_i64 0x60) then dec_push_pop rex k bs
    else if Nat.lt k (Nat.of_i64 0x70) then dec_60s rex k bs
    else if Nat.lt k (Nat.of_i64 0x80) then dec_jcc_short k bs
    else if Nat.lt k (Nat.of_i64 0x90) then dec_80s rex k bs
    else if Nat.lt k (Nat.of_i64 0xA0) then dec_90s rex k bs
    else if Nat.lt k (Nat.of_i64 0xB0) then dec_A0s rex k bs
    else if Nat.lt k (Nat.of_i64 0xC0) then dec_B0s rex k bs
    else if Nat.lt k (Nat.of_i64 0xD0) then dec_C0s rex k bs
    else if Nat.lt k (Nat.of_i64 0xE0) then dec_D0s rex k bs
    else if Nat.lt k (Nat.of_i64 0xF0) then dec_E0s k bs
    else dec_F0s rex k bs

// ── 0x00-0x3F: the ALU matrix ─────────────────────────────────────────
// opcodes 00-3D come in groups of 8 per ALU operation; the low 3 bits
// select the form: 0 rm8<-reg8, 1 rm<-reg, 2 reg8<-rm8, 3 reg<-rm,
// 4 AL<-imm8, 5 rAX<-imm32. Forms 6/7 are invalid in 64-bit mode.

def alu_of (n : Nat) : X86Alu :=
    if nat_is n 0 then X86Alu.x86_alu_add
    else if nat_is n 1 then X86Alu.x86_alu_or
    else if nat_is n 2 then X86Alu.x86_alu_adc
    else if nat_is n 3 then X86Alu.x86_alu_sbb
    else if nat_is n 4 then X86Alu.x86_alu_and
    else if nat_is n 5 then X86Alu.x86_alu_sub
    else if nat_is n 6 then X86Alu.x86_alu_xor
    else X86Alu.x86_alu_cmp

def dec_alu_matrix (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    let a := alu_of (nat_div k n8) in
    let form := nat_mod k n8 in
    if nat_is form 0 then dec_alu_rm_reg rex a n8 bs
    else if nat_is form 1 then dec_alu_rm_reg rex a (opsize rex) bs
    else if nat_is form 2 then dec_alu_reg_rm rex a n8 bs
    else if nat_is form 3 then dec_alu_reg_rm rex a (opsize rex) bs
    else if nat_is form 4 then dec_alu_acc_imm a n8 n1 bs
    else if nat_is form 5 then dec_alu_acc_imm a (opsize rex) n4 bs
    else Option.none

def dec_alu_rm_reg (rex : Rex) (a : X86Alu) (w : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair
                    (X86Inst.x86_alu a w rm (X86Src.x86_src_rm (X86RM.x86_rm_reg reg))) rest)
        }
    }

def dec_alu_reg_rm (rex : Rex) (a : X86Alu) (w : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair
                    (X86Inst.x86_alu a w (X86RM.x86_rm_reg reg) (X86Src.x86_src_rm rm)) rest)
        }
    }

def dec_alu_acc_imm (a : X86Alu) (w : Nat) (nb : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_imm nb bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair v rest =>
                Option.some (Pair.pair
                    (X86Inst.x86_alu a w (X86RM.x86_rm_reg Nat.zero) (X86Src.x86_src_imm v)) rest)
        }
    }

// ── 0x50-0x5F: push/pop register ──────────────────────────────────────

def dec_push_pop (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    let r := match rex.b {
        true => Nat.add (nat_mod k n8) n8,
        false => nat_mod k n8
    } in
    if Nat.lt k (Nat.of_i64 0x58) then
        Option.some (Pair.pair (X86Inst.x86_push (X86Src.x86_src_rm (X86RM.x86_rm_reg r))) bs)
    else
        Option.some (Pair.pair (X86Inst.x86_pop (X86RM.x86_rm_reg r)) bs)

// ── 0x60-0x6F ─────────────────────────────────────────────────────────

def dec_60s (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if nat_is k 0x63 then dec_movsxd rex bs
    else if nat_is k 0x68 then dec_push_imm n4 bs
    else if nat_is k 0x69 then dec_imul3 rex n4 bs
    else if nat_is k 0x6A then dec_push_imm n1 bs
    else if nat_is k 0x6B then dec_imul3 rex n1 bs
    else Option.none

/// 0x63 movsxd: only the REX.W form (r64 <- rm32) is modelled.
def dec_movsxd (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match rex.w {
        true =>
            match dec_modrm rex bs {
                Option.none => Option.none,
                Option.some mo => match mo {
                    { rm, reg, reg_raw, rest } =>
                        Option.some (Pair.pair (X86Inst.x86_movsxd reg rm) rest)
                }
            },
        false => Option.none
    }

def dec_push_imm (nb : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_imm nb bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair v rest =>
                Option.some (Pair.pair (X86Inst.x86_push (X86Src.x86_src_imm v)) rest)
        }
    }

def dec_imul3 (rex : Rex) (nb : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                match dec_imm nb rest {
                    Option.none => Option.none,
                    Option.some p => match p {
                        Pair.pair v rest2 =>
                            Option.some (Pair.pair
                                (X86Inst.x86_imul3 (opsize rex) reg rm v) rest2)
                    }
                }
        }
    }

// ── 0x70-0x7F: jcc short ──────────────────────────────────────────────

/// Parity conditions (10/11) are not modelled -- PF is not tracked.
def cc_ok (cc : Nat) : Bool :=
    Bool.and (Bool.not (nat_is cc 10)) (Bool.not (nat_is cc 11))

def dec_jcc_short (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    let cc := nat_mod k n16 in
    match cc_ok cc {
        true =>
            match dec_imm n1 bs {
                Option.none => Option.none,
                Option.some p => match p {
                    Pair.pair rel rest =>
                        Option.some (Pair.pair (X86Inst.x86_jcc cc rel) rest)
                }
            },
        false => Option.none
    }

// ── 0x80-0x8F ─────────────────────────────────────────────────────────

def dec_80s (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if nat_is k 0x80 then dec_group1 rex n8 n1 bs
    else if nat_is k 0x81 then dec_group1 rex (opsize rex) n4 bs
    else if nat_is k 0x83 then dec_group1 rex (opsize rex) n1 bs
    else if nat_is k 0x84 then dec_test_rm_reg rex n8 bs
    else if nat_is k 0x85 then dec_test_rm_reg rex (opsize rex) bs
    else if nat_is k 0x86 then dec_xchg rex n8 bs
    else if nat_is k 0x87 then dec_xchg rex (opsize rex) bs
    else if nat_is k 0x88 then dec_mov_rm_reg rex n8 bs
    else if nat_is k 0x89 then dec_mov_rm_reg rex (opsize rex) bs
    else if nat_is k 0x8A then dec_mov_reg_rm rex n8 bs
    else if nat_is k 0x8B then dec_mov_reg_rm rex (opsize rex) bs
    else if nat_is k 0x8D then dec_lea rex bs
    else if nat_is k 0x8F then dec_pop_rm rex bs
    else Option.none

/// Group 1 (80/81/83): the ModRM reg field is the ALU operation digit.
def dec_group1 (rex : Rex) (w : Nat) (nb : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                match dec_imm nb rest {
                    Option.none => Option.none,
                    Option.some p => match p {
                        Pair.pair v rest2 =>
                            Option.some (Pair.pair
                                (X86Inst.x86_alu (alu_of reg_raw) w rm (X86Src.x86_src_imm v)) rest2)
                    }
                }
        }
    }

def dec_test_rm_reg (rex : Rex) (w : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair
                    (X86Inst.x86_test w rm (X86Src.x86_src_rm (X86RM.x86_rm_reg reg))) rest)
        }
    }

def dec_xchg (rex : Rex) (w : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair
                    (X86Inst.x86_xchg w rm (X86RM.x86_rm_reg reg)) rest)
        }
    }

def dec_mov_rm_reg (rex : Rex) (w : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair
                    (X86Inst.x86_mov w rm (X86Src.x86_src_rm (X86RM.x86_rm_reg reg))) rest)
        }
    }

def dec_mov_reg_rm (rex : Rex) (w : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair
                    (X86Inst.x86_mov w (X86RM.x86_rm_reg reg) (X86Src.x86_src_rm rm)) rest)
        }
    }

/// 0x8D lea: the source must be a memory operand.
def dec_lea (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                match rm {
                    X86RM.x86_rm_reg _ => Option.none,
                    X86RM.x86_rm_mem base index scale disp rip_rel =>
                        Option.some (Pair.pair (X86Inst.x86_lea (opsize rex) reg
                            (X86RM.x86_rm_mem base index scale disp rip_rel)) rest)
                }
        }
    }

/// 0x8F pop r/m: only digit 0 is valid.
def dec_pop_rm (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                match nat_is reg_raw 0 {
                    true => Option.some (Pair.pair (X86Inst.x86_pop rm) rest),
                    false => Option.none
                }
        }
    }

// ── 0x90-0x9F ─────────────────────────────────────────────────────────

def dec_90s (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if Nat.lt k (Nat.of_i64 0x98) then dec_xchg_acc rex k bs
    else if nat_is k 0x98 then dec_cdqe rex bs
    else if nat_is k 0x99 then
        Option.some (Pair.pair (X86Inst.x86_cdq (opsize rex)) bs)
    else Option.none

/// 0x90-0x97: xchg rAX, r; bare 0x90 (no REX.B) is nop.
def dec_xchg_acc (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    let r := match rex.b {
        true => Nat.add (nat_mod k n8) n8,
        false => nat_mod k n8
    } in
    match Bool.and (nat_is k 0x90) (Bool.not rex.b) {
        true => Option.some (Pair.pair X86Inst.x86_nop bs),
        false =>
            Option.some (Pair.pair
                (X86Inst.x86_xchg (opsize rex) (X86RM.x86_rm_reg Nat.zero) (X86RM.x86_rm_reg r)) bs)
    }

/// 0x98: cdqe (rax <- sext32(eax)); only the REX.W form is modelled.
def dec_cdqe (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match rex.w {
        true => Option.some (Pair.pair X86Inst.x86_cdqe bs),
        false => Option.none
    }

// ── 0xA0-0xAF ─────────────────────────────────────────────────────────

def dec_A0s (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if nat_is k 0xA8 then dec_test_acc_imm n8 n1 bs
    else if nat_is k 0xA9 then dec_test_acc_imm (opsize rex) n4 bs
    else Option.none

def dec_test_acc_imm (w : Nat) (nb : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_imm nb bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair v rest =>
                Option.some (Pair.pair
                    (X86Inst.x86_test w (X86RM.x86_rm_reg Nat.zero) (X86Src.x86_src_imm v)) rest)
        }
    }

// ── 0xB0-0xBF: mov register, immediate ────────────────────────────────

def dec_B0s (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    let r := match rex.b {
        true => Nat.add (nat_mod k n8) n8,
        false => nat_mod k n8
    } in
    if Nat.lt k (Nat.of_i64 0xB8) then dec_mov_imm r n8 n1 bs
    else dec_mov_imm_w rex r bs

def dec_mov_imm (r : Nat) (w : Nat) (nb : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_imm nb bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair v rest =>
                Option.some (Pair.pair
                    (X86Inst.x86_mov w (X86RM.x86_rm_reg r) (X86Src.x86_src_imm v)) rest)
        }
    }

/// 0xB8-0xBF: imm64 with REX.W, imm32 without.
def dec_mov_imm_w (rex : Rex) (r : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match rex.w {
        true => dec_mov_imm r n64 n8 bs,
        false => dec_mov_imm r n32 n4 bs
    }

// ── 0xC0-0xCF ─────────────────────────────────────────────────────────

def dec_C0s (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if nat_is k 0xC0 then dec_shift_imm rex n8 bs
    else if nat_is k 0xC1 then dec_shift_imm rex (opsize rex) bs
    else if nat_is k 0xC3 then Option.some (Pair.pair X86Inst.x86_ret bs)
    else if nat_is k 0xC6 then dec_mov_rm_imm rex n8 n1 bs
    else if nat_is k 0xC7 then dec_mov_rm_imm rex (opsize rex) n4 bs
    else Option.none

def shift_of (d : Nat) : Option X86Shift :=
    if nat_is d 4 then Option.some X86Shift.x86_sh_shl
    else if nat_is d 5 then Option.some X86Shift.x86_sh_shr
    else if nat_is d 6 then Option.some X86Shift.x86_sh_shl
    else if nat_is d 7 then Option.some X86Shift.x86_sh_sar
    else Option.none

def dec_shift_imm (rex : Rex) (w : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                match shift_of reg_raw {
                    Option.none => Option.none,
                    Option.some sh =>
                        match dec_imm n1 rest {
                            Option.none => Option.none,
                            Option.some p => match p {
                                Pair.pair cv rest2 =>
                                    let n := word_to_nat (word_take n8 cv) in
                                    Option.some (Pair.pair
                                        (X86Inst.x86_shift sh w rm (X86Count.x86_count_imm n)) rest2)
                            }
                        }
                }
        }
    }

/// 0xC6/0xC7 mov r/m, imm: only digit 0 is valid.
def dec_mov_rm_imm (rex : Rex) (w : Nat) (nb : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                match nat_is reg_raw 0 {
                    true =>
                        match dec_imm nb rest {
                            Option.none => Option.none,
                            Option.some p => match p {
                                Pair.pair v rest2 =>
                                    Option.some (Pair.pair
                                        (X86Inst.x86_mov w rm (X86Src.x86_src_imm v)) rest2)
                            }
                        },
                    false => Option.none
                }
        }
    }

// ── 0xD0-0xDF: shifts by 1 or CL ──────────────────────────────────────

def dec_D0s (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if nat_is k 0xD0 then dec_shift_fixed rex n8 (X86Count.x86_count_imm n1) bs
    else if nat_is k 0xD1 then dec_shift_fixed rex (opsize rex) (X86Count.x86_count_imm n1) bs
    else if nat_is k 0xD2 then dec_shift_fixed rex n8 X86Count.x86_count_cl bs
    else if nat_is k 0xD3 then dec_shift_fixed rex (opsize rex) X86Count.x86_count_cl bs
    else Option.none

def dec_shift_fixed (rex : Rex) (w : Nat) (count : X86Count) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                match shift_of reg_raw {
                    Option.none => Option.none,
                    Option.some sh =>
                        Option.some (Pair.pair (X86Inst.x86_shift sh w rm count) rest)
                }
        }
    }

// ── 0xE0-0xEF ─────────────────────────────────────────────────────────

def dec_E0s (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if nat_is k 0xE8 then dec_rel n4 X86Inst.x86_call bs
    else if nat_is k 0xE9 then dec_rel n4 X86Inst.x86_jmp bs
    else if nat_is k 0xEB then dec_rel n1 X86Inst.x86_jmp bs
    else Option.none

/// E8/E9/EB: a signed relative displacement, applied to the next rip.
def dec_rel (nb : Nat) (mk : Word -> X86Inst) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_imm nb bs {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair rel rest => Option.some (Pair.pair (mk rel) rest)
        }
    }

// ── 0xF0-0xFF ─────────────────────────────────────────────────────────

def dec_F0s (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    if nat_is k 0xF6 then dec_group3 rex n8 n1 bs
    else if nat_is k 0xF7 then dec_group3 rex (opsize rex) n4 bs
    else if nat_is k 0xFE then dec_group4 rex n8 bs
    else if nat_is k 0xFF then dec_group5 rex bs
    else Option.none

/// Group 3 (F6/F7): digit 0 test (with immediate), 5 imul, 6 div,
/// 7 idiv. not/neg/mul (digits 2/3/4) are not modelled.
def dec_group3 (rex : Rex) (w : Nat) (nb : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                if nat_is reg_raw 0 then
                    match dec_imm nb rest {
                        Option.none => Option.none,
                        Option.some p => match p {
                            Pair.pair v rest2 =>
                                Option.some (Pair.pair
                                    (X86Inst.x86_test w rm (X86Src.x86_src_imm v)) rest2)
                        }
                    }
                else if nat_is reg_raw 5 then
                    Option.some (Pair.pair (X86Inst.x86_imul1 w rm) rest)
                else if nat_is reg_raw 6 then
                    Option.some (Pair.pair (X86Inst.x86_div w rm) rest)
                else if nat_is reg_raw 7 then
                    Option.some (Pair.pair (X86Inst.x86_idiv w rm) rest)
                else Option.none
        }
    }

/// Group 4 (FE): digit 0 inc, 1 dec, at width 8.
def dec_group4 (rex : Rex) (w : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                if nat_is reg_raw 0 then
                    Option.some (Pair.pair (X86Inst.x86_inc w rm) rest)
                else if nat_is reg_raw 1 then
                    Option.some (Pair.pair (X86Inst.x86_dec w rm) rest)
                else Option.none
        }
    }

/// Group 5 (FF): digit 0 inc, 1 dec, 2 call r/m, 4 jmp r/m, 6 push.
def dec_group5 (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    let w := opsize rex in
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                if nat_is reg_raw 0 then
                    Option.some (Pair.pair (X86Inst.x86_inc w rm) rest)
                else if nat_is reg_raw 1 then
                    Option.some (Pair.pair (X86Inst.x86_dec w rm) rest)
                else if nat_is reg_raw 2 then
                    Option.some (Pair.pair (X86Inst.x86_call_rm rm) rest)
                else if nat_is reg_raw 4 then
                    Option.some (Pair.pair (X86Inst.x86_jmp_rm rm) rest)
                else if nat_is reg_raw 6 then
                    Option.some (Pair.pair (X86Inst.x86_push (X86Src.x86_src_rm rm)) rest)
                else Option.none
        }
    }

// ── 0x0F two-byte opcodes ─────────────────────────────────────────────

def dec_op2 (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match bs {
        List.empty => Option.none,
        List.cons op rest => dec_opcode2 rex op rest
    }

def dec_opcode2 (rex : Rex) (op : Word) (rest : List Word) : Option (Pair X86Inst (List Word)) :=
    let k := word_to_nat op in
    if nat_is k 0x05 then Option.some (Pair.pair X86Inst.x86_syscall rest)
    else if nat_is k 0x1F then dec_nop_rm rex rest
    else if Nat.lt k (Nat.of_i64 0x80) then Option.none
    else if Nat.lt k (Nat.of_i64 0x90) then dec_jcc_near k rest
    else if Nat.lt k (Nat.of_i64 0xA0) then dec_setcc rex k rest
    else if nat_is k 0xAF then dec_imul2 rex rest
    else if nat_is k 0xB6 then dec_movzx rex n8 rest
    else if nat_is k 0xB7 then dec_movzx rex n16 rest
    else if nat_is k 0xBE then dec_movsx rex n8 rest
    else if nat_is k 0xBF then dec_movsx rex n16 rest
    else Option.none

/// 0F 1F: multi-byte nop; only digit 0, the ModRM bytes are consumed.
def dec_nop_rm (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                match nat_is reg_raw 0 {
                    true => Option.some (Pair.pair X86Inst.x86_nop rest),
                    false => Option.none
                }
        }
    }

def dec_jcc_near (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    let cc := nat_mod k n16 in
    match cc_ok cc {
        true =>
            match dec_imm n4 bs {
                Option.none => Option.none,
                Option.some p => match p {
                    Pair.pair rel rest =>
                        Option.some (Pair.pair (X86Inst.x86_jcc cc rel) rest)
                }
            },
        false => Option.none
    }

def dec_setcc (rex : Rex) (k : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    let cc := nat_mod k n16 in
    match cc_ok cc {
        true =>
            match dec_modrm rex bs {
                Option.none => Option.none,
                Option.some mo => match mo {
                    { rm, reg, reg_raw, rest } =>
                        Option.some (Pair.pair (X86Inst.x86_setcc cc rm) rest)
                }
            },
        false => Option.none
    }

def dec_imul2 (rex : Rex) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair (X86Inst.x86_imul2 (opsize rex) reg rm) rest)
        }
    }

def dec_movzx (rex : Rex) (sw : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair (X86Inst.x86_movzx (opsize rex) reg rm sw) rest)
        }
    }

def dec_movsx (rex : Rex) (sw : Nat) (bs : List Word) : Option (Pair X86Inst (List Word)) :=
    match dec_modrm rex bs {
        Option.none => Option.none,
        Option.some mo => match mo {
            { rm, reg, reg_raw, rest } =>
                Option.some (Pair.pair (X86Inst.x86_movsx (opsize rex) reg rm sw) rest)
        }
    }

// ── Exec ──────────────────────────────────────────────────────────────
// Every helper takes the machine parts and returns the next state
// paired with the halt reason (None = keep running). next_rip is the
// address of the following instruction: relative branches and
// RIP-relative addressing are computed from it.

def x86_exec (inst : X86Inst) (regs : List Word) (flags : X86Flags) (rip : Word)
    (next_rip : Word) (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match inst {
        X86Inst.x86_alu a w dst src => exec_alu a w dst src regs flags next_rip memory,
        X86Inst.x86_test w dst src => exec_test w dst src regs flags next_rip memory,
        X86Inst.x86_mov w dst src => exec_mov w dst src regs flags next_rip memory,
        X86Inst.x86_lea w dst src => exec_lea w dst src regs flags next_rip memory,
        X86Inst.x86_movzx w dst src sw => exec_movzx w dst src sw regs flags next_rip memory,
        X86Inst.x86_movsx w dst src sw => exec_movsx w dst src sw regs flags next_rip memory,
        X86Inst.x86_movsxd dst src => exec_movsxd dst src regs flags next_rip memory,
        X86Inst.x86_inc w rm => exec_inc w rm regs flags next_rip memory,
        X86Inst.x86_dec w rm => exec_dec w rm regs flags next_rip memory,
        X86Inst.x86_imul1 w rm => exec_imul1 w rm regs flags next_rip memory,
        X86Inst.x86_imul2 w dst src => exec_imul2 w dst src regs flags next_rip memory,
        X86Inst.x86_imul3 w dst src imm => exec_imul3 w dst src imm regs flags next_rip memory,
        X86Inst.x86_div w rm => exec_div w rm regs flags rip next_rip memory,
        X86Inst.x86_idiv w rm => exec_idiv w rm regs flags rip next_rip memory,
        X86Inst.x86_cdq w => exec_cdq w regs flags next_rip memory,
        X86Inst.x86_cdqe => exec_cdqe regs flags next_rip memory,
        X86Inst.x86_shift sh w rm count => exec_shift sh w rm count regs flags next_rip memory,
        X86Inst.x86_push src => exec_push src regs flags next_rip memory,
        X86Inst.x86_pop dst => exec_pop dst regs flags next_rip memory,
        X86Inst.x86_call rel => exec_call rel regs flags next_rip memory,
        X86Inst.x86_call_rm rm => exec_call_rm rm regs flags next_rip memory,
        X86Inst.x86_ret => exec_ret regs flags next_rip memory,
        X86Inst.x86_jmp rel =>
            Pair.pair Option.none (x86_state_mk regs flags (word_add next_rip rel) memory),
        X86Inst.x86_jmp_rm rm => exec_jmp_rm rm regs flags next_rip memory,
        X86Inst.x86_jcc cc rel => exec_jcc cc rel regs flags next_rip memory,
        X86Inst.x86_setcc cc rm => exec_setcc cc rm regs flags next_rip memory,
        X86Inst.x86_xchg w a b => exec_xchg w a b regs flags next_rip memory,
        X86Inst.x86_nop => Pair.pair Option.none (x86_state_mk regs flags next_rip memory),
        X86Inst.x86_syscall =>
            Pair.pair (Option.some X86Halt.x86_halt_syscall) (x86_state_mk regs flags rip memory)
    }

/// Write an ALU result and its flags; the common tail of the ALU arms.
def alu_write (dst : X86RM) (w : Nat) (r : Word) (fl : X86Flags)
    (regs : List Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_write w dst r regs next_rip memory {
        Pair.pair r1 m1 => Pair.pair Option.none (x86_state_mk r1 fl next_rip m1)
    }

def exec_alu (a : X86Alu) (w : Nat) (dst : X86RM) (src : X86Src)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w dst regs next_rip memory {
        Pair.pair x p1 => match p1 {
            Pair.pair r1 m1 =>
                match src_read w src r1 next_rip m1 {
                    Pair.pair y p2 => match p2 {
                        Pair.pair r2 m2 => exec_alu_op a w dst x y r2 flags next_rip m2
                    }
                }
        }
    }

def exec_alu_op (a : X86Alu) (w : Nat) (dst : X86RM) (x : Word) (y : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match a {
        X86Alu.x86_alu_add =>
            let r := word_add x y in
            alu_write dst w r (flags_add w x y r false) regs next_rip memory,
        X86Alu.x86_alu_or =>
            let r := word_or x y in
            alu_write dst w r (flags_logic w r) regs next_rip memory,
        X86Alu.x86_alu_adc =>
            let r := word_add (word_add x y) (wbool w flags.cf) in
            alu_write dst w r (flags_add w x y r flags.cf) regs next_rip memory,
        X86Alu.x86_alu_sbb =>
            let r := word_sub (word_sub x y) (wbool w flags.cf) in
            alu_write dst w r (flags_sub w x y r flags.cf) regs next_rip memory,
        X86Alu.x86_alu_and =>
            let r := word_and x y in
            alu_write dst w r (flags_logic w r) regs next_rip memory,
        X86Alu.x86_alu_sub =>
            let r := word_sub x y in
            alu_write dst w r (flags_sub w x y r false) regs next_rip memory,
        X86Alu.x86_alu_xor =>
            let r := word_xor x y in
            alu_write dst w r (flags_logic w r) regs next_rip memory,
        X86Alu.x86_alu_cmp =>
            let r := word_sub x y in
            Pair.pair Option.none (x86_state_mk regs (flags_sub w x y r false) next_rip memory)
    }

def exec_test (w : Nat) (dst : X86RM) (src : X86Src)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w dst regs next_rip memory {
        Pair.pair x p1 => match p1 {
            Pair.pair r1 m1 =>
                match src_read w src r1 next_rip m1 {
                    Pair.pair y p2 => match p2 {
                        Pair.pair r2 m2 =>
                            let r := word_and x y in
                            Pair.pair Option.none
                                (x86_state_mk r2 (flags_logic w r) next_rip m2)
                    }
                }
        }
    }

def exec_mov (w : Nat) (dst : X86RM) (src : X86Src)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match src_read w src regs next_rip memory {
        Pair.pair v p1 => match p1 {
            Pair.pair r1 m1 =>
                match rm_write w dst v r1 next_rip m1 {
                    Pair.pair r2 m2 => Pair.pair Option.none (x86_state_mk r2 flags next_rip m2)
                }
        }
    }

def exec_lea (w : Nat) (dst : Nat) (src : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match src {
        X86RM.x86_rm_mem base index scale disp rip_rel =>
            match rm_addr base index scale disp rip_rel regs next_rip {
                Pair.pair addr r1 =>
                    Pair.pair Option.none
                        (x86_state_mk (reg_write_w dst w addr r1) flags next_rip memory)
            },
        X86RM.x86_rm_reg _ =>
            Pair.pair (Option.some X86Halt.x86_halt_illegal) (x86_state_mk regs flags next_rip memory)
    }

def exec_movzx (w : Nat) (dst : Nat) (src : X86RM) (sw : Nat)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read sw src regs next_rip memory {
        Pair.pair v p1 => match p1 {
            Pair.pair r1 m1 =>
                let z := word_cat v (word_replicate (Nat.sub w sw) false) in
                Pair.pair Option.none
                    (x86_state_mk (reg_write_w dst w z r1) flags next_rip m1)
        }
    }

def exec_movsx (w : Nat) (dst : Nat) (src : X86RM) (sw : Nat)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read sw src regs next_rip memory {
        Pair.pair v p1 => match p1 {
            Pair.pair r1 m1 => movsx_finish w dst sw v r1 flags next_rip m1
        }
    }

/// The match binder above carries an unresolved type variable, so the
/// value continues as a typed parameter (the gap `motes/system` records).
def movsx_finish (w : Nat) (dst : Nat) (sw : Nat) (v : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let z := word_cat v (word_replicate (Nat.sub w sw) (sign_at sw v)) in
    Pair.pair Option.none (x86_state_mk (reg_write_w dst w z regs) flags next_rip memory)

def exec_movsxd (dst : Nat) (src : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read n32 src regs next_rip memory {
        Pair.pair v p1 => match p1 {
            Pair.pair r1 m1 => movsxd_finish dst v r1 flags next_rip m1
        }
    }

def movsxd_finish (dst : Nat) (v : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let z := word_cat v (word_replicate n32 (sign_at n32 v)) in
    Pair.pair Option.none (x86_state_mk (reg_write_w dst n64 z regs) flags next_rip memory)

def exec_inc (w : Nat) (rm : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w rm regs next_rip memory {
        Pair.pair x p1 => match p1 {
            Pair.pair r1 m1 => inc_finish w rm x r1 flags next_rip m1
        }
    }

def inc_finish (w : Nat) (rm : X86RM) (x : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let r := word_add x (wone w) in
    match rm_write w rm r regs next_rip memory {
        Pair.pair r2 m2 =>
            Pair.pair Option.none (x86_state_mk r2 (flags_inc w x r flags.cf) next_rip m2)
    }

def exec_dec (w : Nat) (rm : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w rm regs next_rip memory {
        Pair.pair x p1 => match p1 {
            Pair.pair r1 m1 => dec_finish w rm x r1 flags next_rip m1
        }
    }

def dec_finish (w : Nat) (rm : X86RM) (x : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let r := word_sub x (wone w) in
    match rm_write w rm r regs next_rip memory {
        Pair.pair r2 m2 =>
            Pair.pair Option.none (x86_state_mk r2 (flags_dec w x r flags.cf) next_rip m2)
    }

// ── Multiply and divide ───────────────────────────────────────────────
// The low 2w bits of a signed product are the low 2w bits of the
// unsigned product of the bit patterns, so word_mul_wide serves both.

def exec_imul1 (w : Nat) (rm : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w rm regs next_rip memory {
        Pair.pair y p1 => match p1 {
            Pair.pair r1 m1 =>
                match reg_read Nat.zero r1 {
                    Pair.pair xw r2 =>
                        let wide := word_mul_wide (word_take w xw) y in
                        exec_imul1_write w wide r2 flags next_rip m1
                }
        }
    }

/// One-operand imul writeback: w=8 leaves the 16-bit product in AX;
/// wider forms split it into rdx:rax. CF/OF mark overflow; SF/ZF are
/// left unchanged (hardware: undefined -- recorded).
def exec_imul1_write (w : Nat) (wide : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let fits := imul_fits w wide in
    let fl := x86_flags_mk (Bool.not fits) flags.zf flags.sf (Bool.not fits) in
    match nat_is w 8 {
        true =>
            Pair.pair Option.none
                (x86_state_mk (reg_write_w Nat.zero n16 wide regs) fl next_rip memory),
        false =>
            let lo := word_take w wide in
            let hi := word_drop w wide in
            Pair.pair Option.none
                (x86_state_mk (reg_write_w n2 w hi (reg_write_w Nat.zero w lo regs)) fl next_rip memory)
    }

def exec_imul2 (w : Nat) (dst : Nat) (src : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w src regs next_rip memory {
        Pair.pair y p1 => match p1 {
            Pair.pair r1 m1 =>
                match reg_read dst r1 {
                    Pair.pair xw r2 =>
                        let wide := word_mul_wide (word_take w xw) y in
                        imul2_finish w dst wide r2 flags next_rip m1
                }
        }
    }

def exec_imul3 (w : Nat) (dst : Nat) (src : X86RM) (imm : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w src regs next_rip memory {
        Pair.pair x p1 => match p1 {
            Pair.pair r1 m1 =>
                let wide := word_mul_wide x (word_take w imm) in
                imul2_finish w dst wide r1 flags next_rip m1
        }
    }

/// Two/three-operand imul tail: dst <- low w bits, CF/OF on overflow.
def imul2_finish (w : Nat) (dst : Nat) (wide : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let fits := imul_fits w wide in
    let fl := x86_flags_mk (Bool.not fits) flags.zf flags.sf (Bool.not fits) in
    Pair.pair Option.none
        (x86_state_mk (reg_write_w dst w (word_take w wide) regs) fl next_rip memory)

def exec_div (w : Nat) (rm : X86RM)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w rm regs next_rip memory {
        Pair.pair y p1 => match p1 {
            Pair.pair r1 m1 =>
                match nat_is w 8 {
                    true => exec_div8 y r1 flags rip next_rip m1,
                    false => exec_div_w w y r1 flags rip next_rip m1
                }
        }
    }

/// Unsigned divide, w = 32/64: dividend rdx:rax, quotient -> rax,
/// remainder -> rdx. A quotient that does not fit w bits halts with
/// the divide error, as does a zero divisor.
def exec_div_w (w : Nat) (y : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match word_is_zero w y {
        true =>
            Pair.pair (Option.some X86Halt.x86_halt_divide_error) (x86_state_mk regs flags rip memory),
        false =>
            match reg_read Nat.zero regs {
                Pair.pair rax r1 =>
                    match reg_read n2 r1 {
                        Pair.pair rdx r2 =>
                            let dividend := word_cat (word_take w rax) (word_take w rdx) in
                            let divisor := word_cat y (word_replicate w false) in
                            match word_divmod dividend divisor {
                                Pair.pair q r => div_finish w q r r2 flags rip next_rip memory
                            }
                    }
            }
    }

def div_finish (w : Nat) (q : Word) (r : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match word_is_zero w (word_drop w q) {
        true =>
            Pair.pair Option.none
                (x86_state_mk (reg_write_w n2 w (word_take w r)
                    (reg_write_w Nat.zero w (word_take w q) regs)) flags next_rip memory),
        false =>
            Pair.pair (Option.some X86Halt.x86_halt_divide_error) (x86_state_mk regs flags rip memory)
    }

/// Unsigned divide, w = 8: dividend AX, quotient -> AL, remainder -> AH.
def exec_div8 (y : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match word_is_zero n8 y {
        true =>
            Pair.pair (Option.some X86Halt.x86_halt_divide_error) (x86_state_mk regs flags rip memory),
        false =>
            match reg_read Nat.zero regs {
                Pair.pair rax r1 =>
                    let dividend := word_take n16 rax in
                    let divisor := word_cat y (word_replicate n8 false) in
                    match word_divmod dividend divisor {
                        Pair.pair q r => div8_finish q r r1 flags rip next_rip memory
                    }
            }
    }

def div8_finish (q : Word) (r : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match word_is_zero n8 (word_drop n8 q) {
        true =>
            let ax := word_cat (word_take n8 q) (word_take n8 r) in
            Pair.pair Option.none
                (x86_state_mk (reg_write_w Nat.zero n16 ax regs) flags next_rip memory),
        false =>
            Pair.pair (Option.some X86Halt.x86_halt_divide_error) (x86_state_mk regs flags rip memory)
    }

def exec_idiv (w : Nat) (rm : X86RM)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w rm regs next_rip memory {
        Pair.pair y p1 => match p1 {
            Pair.pair r1 m1 =>
                match nat_is w 8 {
                    true => exec_idiv8 y r1 flags rip next_rip m1,
                    false => exec_idiv_w w y r1 flags rip next_rip m1
                }
        }
    }

/// Signed divide, w = 32/64: divide the absolute values, then apply
/// the signs (quotient: xneg XOR yneg; remainder: xneg). The quotient
/// must fit w bits signed or the machine halts with the divide error.
def exec_idiv_w (w : Nat) (y : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match word_is_zero w y {
        true =>
            Pair.pair (Option.some X86Halt.x86_halt_divide_error) (x86_state_mk regs flags rip memory),
        false =>
            match reg_read Nat.zero regs {
                Pair.pair rax r1 =>
                    match reg_read n2 r1 {
                        Pair.pair rdx r2 =>
                            let dividend := word_cat (word_take w rax) (word_take w rdx) in
                            idiv_w_go w dividend y r2 flags rip next_rip memory
                    }
            }
    }

def idiv_w_go (w : Nat) (dividend : Word) (y : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let wp2 := Nat.add w w in
    let xneg := sign_at wp2 dividend in
    let yneg := sign_at w y in
    let ax := match xneg {
        true => word_neg dividend,
        false => dividend
    } in
    let ay := match yneg {
        true => word_neg y,
        false => y
    } in
    let divisor := word_cat ay (word_replicate w false) in
    match word_divmod ax divisor {
        Pair.pair q r => idiv_w_finish w xneg yneg q r regs flags rip next_rip memory
    }

def idiv_w_finish (w : Nat) (xneg : Bool) (yneg : Bool) (q : Word) (r : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let qneg := Bool.not (xneg == yneg) in
    let qs := match qneg {
        true => word_neg q,
        false => q
    } in
    let rs := match xneg {
        true => word_neg r,
        false => r
    } in
    let lo := word_take w qs in
    let fits := word_beq (word_drop w qs) (word_replicate w (sign_at w lo)) in
    match fits {
        true =>
            Pair.pair Option.none
                (x86_state_mk (reg_write_w n2 w (word_take w rs)
                    (reg_write_w Nat.zero w lo regs)) flags next_rip memory),
        false =>
            Pair.pair (Option.some X86Halt.x86_halt_divide_error) (x86_state_mk regs flags rip memory)
    }

/// Signed divide, w = 8: dividend AX, quotient -> AL, remainder -> AH.
def exec_idiv8 (y : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match word_is_zero n8 y {
        true =>
            Pair.pair (Option.some X86Halt.x86_halt_divide_error) (x86_state_mk regs flags rip memory),
        false =>
            match reg_read Nat.zero regs {
                Pair.pair rax r1 =>
                    let dividend := word_take n16 rax in
                    idiv8_go dividend y r1 flags rip next_rip memory
            }
    }

def idiv8_go (dividend : Word) (y : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let xneg := sign_at n16 dividend in
    let yneg := sign_at n8 y in
    let ax := match xneg {
        true => word_neg dividend,
        false => dividend
    } in
    let ay := match yneg {
        true => word_neg y,
        false => y
    } in
    let divisor := word_cat ay (word_replicate n8 false) in
    match word_divmod ax divisor {
        Pair.pair q r => idiv8_finish xneg yneg q r regs flags rip next_rip memory
    }

def idiv8_finish (xneg : Bool) (yneg : Bool) (q : Word) (r : Word)
    (regs : List Word) (flags : X86Flags) (rip : Word) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let qneg := Bool.not (xneg == yneg) in
    let qs := match qneg {
        true => word_neg q,
        false => q
    } in
    let rs := match xneg {
        true => word_neg r,
        false => r
    } in
    let lo := word_take n8 qs in
    let fits := word_beq (word_drop n8 qs) (word_replicate n8 (sign_at n8 lo)) in
    match fits {
        true =>
            let ax := word_cat lo (word_take n8 rs) in
            Pair.pair Option.none
                (x86_state_mk (reg_write_w Nat.zero n16 ax regs) flags next_rip memory),
        false =>
            Pair.pair (Option.some X86Halt.x86_halt_divide_error) (x86_state_mk regs flags rip memory)
    }

// ── Sign extension, shifts, stack, control flow ───────────────────────

/// 0x99: rdx <- sign replication of rax (w=64) or edx <- sign of eax
/// (w=32, zero-extended into rdx).
def exec_cdq (w : Nat)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match reg_read Nat.zero regs {
        Pair.pair rax r1 =>
            let d := word_replicate w (sign_at w rax) in
            Pair.pair Option.none (x86_state_mk (reg_write_w n2 w d r1) flags next_rip memory)
    }

/// 0x98 with REX.W: rax <- sign-extended eax.
def exec_cdqe (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match reg_read Nat.zero regs {
        Pair.pair rax r1 =>
            let e := word_take n32 rax in
            let z := word_cat e (word_replicate n32 (sign_at n32 e)) in
            Pair.pair Option.none (x86_state_mk (reg_write_w Nat.zero n64 z r1) flags next_rip memory)
    }

/// The effective shift count: CL or the immediate, masked to 6 bits
/// (64-bit operand) or 5 bits (narrower), then clamped to the width.
def mask_count (w : Nat) (n : Nat) : Nat :=
    match nat_is w 64 {
        true => nat_mod n (Nat.of_i64 64),
        false => nat_mod n (Nat.of_i64 32)
    }

def clamp_count (w : Nat) (n : Nat) : Nat :=
    match Nat.le n w {
        true => n,
        false => w
    }

def shift_count (count : X86Count) (w : Nat) (regs : List Word) : Pair Nat (List Word) :=
    match count {
        X86Count.x86_count_imm n => Pair.pair (clamp_count w (mask_count w n)) regs,
        X86Count.x86_count_cl =>
            match reg_read n1 regs {
                Pair.pair rcx r1 =>
                    Pair.pair (clamp_count w (mask_count w (word_to_nat (word_take n8 rcx)))) r1
            }
    }

def exec_shift (sh : X86Shift) (w : Nat) (rm : X86RM) (count : X86Count)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w rm regs next_rip memory {
        Pair.pair x p1 => match p1 {
            Pair.pair r1 m1 =>
                match shift_count count w r1 {
                    Pair.pair n r2 => exec_shift_go sh w rm x n r2 flags next_rip m1
                }
        }
    }

def exec_shift_go (sh : X86Shift) (w : Nat) (rm : X86RM) (x : Word) (n : Nat)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match nat_is n 0 {
        true => Pair.pair Option.none (x86_state_mk regs flags next_rip memory),
        false =>
            let r := match sh {
                X86Shift.x86_sh_shl => word_shl n x,
                X86Shift.x86_sh_shr => word_shr n x,
                X86Shift.x86_sh_sar => word_sar n x
            } in
            let fl := match sh {
                X86Shift.x86_sh_shl => flags_shl w x r n,
                X86Shift.x86_sh_shr => flags_shr w x r n,
                X86Shift.x86_sh_sar => flags_sar w x r n
            } in
            match rm_write w rm r regs next_rip memory {
                Pair.pair r1 m1 => Pair.pair Option.none (x86_state_mk r1 fl next_rip m1)
            }
    }

/// push: rsp <- rsp - 8, then the 8-byte value at rsp.
def exec_push (src : X86Src)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match src_read n64 src regs next_rip memory {
        Pair.pair v p1 => match p1 {
            Pair.pair r1 m1 =>
                match reg_read n4 r1 {
                    Pair.pair rsp r2 =>
                        let sp := word_sub rsp (wconst 8) in
                        let m2 := mem_write_n n8 sp v m1 in
                        Pair.pair Option.none
                            (x86_state_mk (reg_write_w n4 n64 sp r2) flags next_rip m2)
                }
        }
    }

/// pop: the 8-byte value at rsp, then rsp <- rsp + 8; the destination
/// write comes last so pop %rsp lands the popped value.
def exec_pop (dst : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match reg_read n4 regs {
        Pair.pair rsp r1 => pop_go rsp r1 dst flags next_rip memory
    }

def pop_go (rsp : Word) (regs : List Word) (dst : X86RM)
    (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match mem_read_n n8 rsp memory {
        Pair.pair v m1 =>
            let sp := word_add rsp (wconst 8) in
            match rm_write n64 dst v (reg_write_w n4 n64 sp regs) next_rip m1 {
                Pair.pair r2 m2 =>
                    Pair.pair Option.none (x86_state_mk r2 flags next_rip m2)
            }
    }

def exec_call (rel : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match reg_read n4 regs {
        Pair.pair rsp r1 =>
            let sp := word_sub rsp (wconst 8) in
            let m1 := mem_write_n n8 sp next_rip memory in
            Pair.pair Option.none
                (x86_state_mk (reg_write_w n4 n64 sp r1) flags (word_add next_rip rel) m1)
    }

def exec_call_rm (rm : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read n64 rm regs next_rip memory {
        Pair.pair target p1 => match p1 {
            Pair.pair r1 m1 =>
                match reg_read n4 r1 {
                    Pair.pair rsp r2 =>
                        let sp := word_sub rsp (wconst 8) in
                        let m2 := mem_write_n n8 sp next_rip m1 in
                        Pair.pair Option.none
                            (x86_state_mk (reg_write_w n4 n64 sp r2) flags target m2)
                }
        }
    }

def exec_ret (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match reg_read n4 regs {
        Pair.pair rsp r1 => ret_go rsp r1 flags next_rip memory
    }

def ret_go (rsp : Word) (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match mem_read_n n8 rsp memory {
        Pair.pair target m1 =>
            let sp := word_add rsp (wconst 8) in
            Pair.pair Option.none
                (x86_state_mk (reg_write_w n4 n64 sp regs) flags target m1)
    }

def exec_jmp_rm (rm : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read n64 rm regs next_rip memory {
        Pair.pair target p1 => match p1 {
            Pair.pair r1 m1 => Pair.pair Option.none (x86_state_mk r1 flags target m1)
        }
    }

def exec_jcc (cc : Nat) (rel : Word)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match cc_eval cc flags {
        true => Pair.pair Option.none (x86_state_mk regs flags (word_add next_rip rel) memory),
        false => Pair.pair Option.none (x86_state_mk regs flags next_rip memory)
    }

def exec_setcc (cc : Nat) (rm : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    let v := wbool n8 (cc_eval cc flags) in
    match rm_write n8 rm v regs next_rip memory {
        Pair.pair r1 m1 => Pair.pair Option.none (x86_state_mk r1 flags next_rip m1)
    }

def exec_xchg (w : Nat) (a : X86RM) (b : X86RM)
    (regs : List Word) (flags : X86Flags) (next_rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match rm_read w a regs next_rip memory {
        Pair.pair va p1 => match p1 {
            Pair.pair r1 m1 =>
                match rm_read w b r1 next_rip m1 {
                    Pair.pair vb p2 => match p2 {
                        Pair.pair r2 m2 =>
                            match rm_write w a vb r2 next_rip m2 {
                                Pair.pair r3 m3 =>
                                    match rm_write w b va r3 next_rip m3 {
                                        Pair.pair r4 m4 =>
                                            Pair.pair Option.none (x86_state_mk r4 flags next_rip m4)
                                    }
                            }
                    }
                }
        }
    }

// ── Step, run, and inspection ─────────────────────────────────────────

/// Fetch the 15 bytes at rip (the architectural maximum instruction
/// length); absent bytes read as zero.
def x86_fetch (rip : Word) (memory : List (Pair Word Word)) : Pair (List Word) (List (Pair Word Word)) :=
    fetch_go n15 rip memory List.empty

def fetch_go (n : Nat) (addr : Word) (memory : List (Pair Word Word))
    (acc : List Word) : Pair (List Word) (List (Pair Word Word)) :=
    match n {
        Nat.zero => Pair.pair (List.reverse acc) memory,
        Nat.succ k =>
            match mem_read addr memory {
                Pair.pair b m1 => fetch_go k (word_add addr (wconst 1)) m1 (List.cons b acc)
            }
    }

pub def x86_step (s : X86State) : Pair (Option X86Halt) X86State :=
    match s {
        { regs, flags, rip, memory } => x86_step_parts regs flags rip memory
    }

def x86_step_parts (regs : List Word) (flags : X86Flags) (rip : Word)
    (memory : List (Pair Word Word)) : Pair (Option X86Halt) X86State :=
    match x86_fetch rip memory {
        Pair.pair bs m1 =>
            match x86_decode bs {
                Option.none =>
                    Pair.pair (Option.some X86Halt.x86_halt_illegal) (x86_state_mk regs flags rip m1),
                Option.some p => match p {
                    Pair.pair inst len =>
                        let next_rip := word_add rip (nat_to_word n64 len) in
                        x86_exec inst regs flags rip next_rip m1
                }
            }
    }

/// Run at most `n` steps; `Option.none` if the machine halts first.
pub def x86_run (n : Nat) (s : X86State) : Option X86State :=
    match n {
        Nat.zero => Option.some s,
        Nat.succ k => match x86_step s {
            Pair.pair reason s1 => match reason {
                Option.some _ => Option.none,
                Option.none => x86_run k s1
            }
        }
    }

/// Run until the machine halts or `n` steps elapse, returning the final
/// state and the halt reason (None = fuel ran out).
pub def x86_run_halt (n : Nat) (s : X86State) : Pair (Option X86Halt) X86State :=
    match n {
        Nat.zero => Pair.pair Option.none s,
        Nat.succ k => match x86_step s {
            Pair.pair reason s1 => match reason {
                Option.some r => Pair.pair (Option.some r) s1,
                Option.none => x86_run_halt k s1
            }
        }
    }

/// Register `i` of a state. For tests and the A4.2 harness.
pub def x86_reg (i : Nat) (s : X86State) : Word :=
    match s {
        { regs, .. } => match reg_read i regs {
            Pair.pair v _ => v
        }
    }

pub def x86_rip (s : X86State) : Word :=
    match s {
        { rip, .. } => rip
    }

pub def x86_flags (s : X86State) : X86Flags :=
    match s {
        { flags, .. } => flags
    }

/// Read the byte at `addr` in a state's memory (zero if absent).
pub def x86_mem_read (addr : Word) (s : X86State) : Word :=
    match s {
        { memory, .. } => match mem_read addr memory {
            Pair.pair v _ => v
        }
    }

/// Check registers and rip in ONE pass over the state (the state is
/// affine -- inspecting it twice is an error).
pub def x86_expect (checks : List (Pair Nat Word)) (expected_rip : Word) (s : X86State) : Bool :=
    match s {
        { regs, rip, .. } =>
            Bool.and (regs_expect checks regs) (word_beq rip expected_rip)
    }

def regs_expect (checks : List (Pair Nat Word)) (xs : List Word) : Bool :=
    match checks {
        List.empty => true,
        List.cons c rest => match c {
            Pair.pair i expected =>
                match reg_read i xs {
                    Pair.pair v x1 => Bool.and (word_beq v expected) (regs_expect rest x1)
                }
        }
    }

/// Load byte words (8 bits each) at `base`, `base + 1`, ... For tests
/// and the A4.2 harness, which receives raw bytes from the toolchain.
pub def x86_load_bytes (base : Word) (bytes : List Word) (s : X86State) : X86State :=
    match s {
        { regs, flags, rip, memory } =>
            x86_state_mk regs flags rip (load_bytes_into base bytes memory)
    }

/// `#[terminating bytes]`: same transformed-sibling shape as
/// `lib::rv64`'s loader (address advanced, memory accumulated); the
/// measure names the parameter that structurally descends, and it holds.
#[terminating bytes]
def load_bytes_into (addr : Word) (bytes : List Word) (mem : List (Pair Word Word)) : List (Pair Word Word) :=
    match bytes {
        List.empty => mem,
        List.cons b rest =>
            load_bytes_into (word_add addr (wconst 1)) rest (mem_write addr b mem)
    }

/// Set the rip. For tests and the harness.
pub def x86_set_rip (rip : Word) (s : X86State) : X86State :=
    match s {
        { regs, flags, memory, .. } => x86_state_mk regs flags rip memory
    }

/// Write register `i` (full 64-bit write). For tests and the harness.
pub def x86_set_reg (i : Nat) (v : Word) (s : X86State) : X86State :=
    match s {
        { regs, flags, rip, memory } =>
            x86_state_mk (reg_write_w i n64 v regs) flags rip memory
    }

// ── Process model (A4.2) ─────────────────────────────────────────────
// A process wraps the machine with an output channel: byte words written
// by the write syscall. The machine level halts on syscall; the process
// level intercepts the halt reason and dispatches the syscall, so no
// instruction is fetched twice. Scope: write (rax = 1: appends count
// bytes at rsi to the output channel, returns count in rax, continues)
// and exit (rax = 60: halts with the code in rdi); unknown syscalls
// halt. Simplifications, recorded: every fd appends to the one output
// channel, the byte count reads through word_to_nat on the low byte
// (small counts only -- Peano cost is O(value)), and the syscall
// instruction is always the 2-byte 0f 05 form, so the write path
// advances rip by 2.

pub struct X86Process {
    machine : X86State,
    output : List Word
}

pub def x86_proc_mk (machine : X86State) (output : List Word) : X86Process :=
    { machine := machine, output := output }

pub def x86_proc_zero : X86Process := x86_proc_mk x86_state_zero List.empty

def n7 : Nat := Nat.of_i64 7

/// Split the low n*8 bits of `w` into n byte words, least significant
/// first.
def bytes_of (n : Nat) (w : Word) : List Word :=
    match n {
        Nat.zero => List.empty,
        Nat.succ k => List.cons (word_take n8 w) (bytes_of k (word_drop n8 w))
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

/// write(fd=rdi, buf=rsi, count=rdx): read the count bytes at buf and
/// hand them to the count helper. The count word goes through a typed
/// helper because a match binder carries an unresolved type and Copy
/// Word cannot apply to it (the gap `motes/system` records).
def syscall_write (regs : List Word) (flags : X86Flags) (rip : Word)
    (memory : List (Pair Word Word)) (output : List Word) : Pair Bool X86Process :=
    match reg_read n6 regs {
        Pair.pair buf r1 =>
            match reg_read n2 r1 {
                Pair.pair countw r2 =>
                    syscall_write_count buf countw r2 flags rip memory output
            }
    }

def syscall_write_count (buf : Word) (countw : Word) (regs : List Word) (flags : X86Flags)
    (rip : Word) (memory : List (Pair Word Word)) (output : List Word) : Pair Bool X86Process :=
    let count : Nat := word_to_nat (word_take n8 countw) in
    match mem_read_n count buf memory {
        Pair.pair data m1 =>
            let new_bytes : List Word := bytes_of count data in
            let out2 : List Word := List.append output new_bytes in
            Pair.pair false
                (x86_proc_mk
                    (x86_state_mk (reg_write_w Nat.zero n64 countw regs)
                        flags (word_add rip (wconst 2)) m1)
                    out2)
    }

/// Dispatch the syscall in rax. exit (60) halts with the code left in
/// rdi for the harness; write (1) appends to the output channel and
/// continues; anything else halts.
def syscall_dispatch (m : X86State) (output : List Word) : Pair Bool X86Process :=
    match m {
        { regs, flags, rip, memory } =>
            match reg_read Nat.zero regs {
                Pair.pair rax r1 =>
                    let num : Nat := word_to_nat (word_take n8 rax) in
                    match nat_is num 60 {
                        true => Pair.pair true (x86_proc_mk (x86_state_mk r1 flags rip memory) output),
                        false => match nat_is num 1 {
                            true => syscall_write r1 flags rip memory output,
                            false => Pair.pair true (x86_proc_mk (x86_state_mk r1 flags rip memory) output)
                        }
                    }
            }
    }

/// One process step: run the machine step; on a syscall halt, dispatch
/// the syscall instead of stopping. The result pairs whether the
/// PROCESS halted (exit, illegal, divide error, unknown syscall) with
/// the process.
pub def x86_proc_step (p : X86Process) : Pair Bool X86Process :=
    match p {
        { machine, output } =>
            match x86_step machine {
                Pair.pair reason m1 =>
                    match reason {
                        Option.none => Pair.pair false (x86_proc_mk m1 output),
                        Option.some r => match r {
                            X86Halt.x86_halt_syscall => syscall_dispatch m1 output,
                            _ => Pair.pair true (x86_proc_mk m1 output)
                        }
                    }
            }
    }

/// Run the process until it halts or `n` steps elapse.
pub def x86_proc_run_halt (n : Nat) (p : X86Process) : Pair Bool X86Process :=
    match n {
        Nat.zero => Pair.pair false p,
        Nat.succ k => match x86_proc_step p {
            Pair.pair halted p1 => match halted {
                true => Pair.pair true p1,
                false => x86_proc_run_halt k p1
            }
        }
    }

/// Register `i` of the process's machine.
pub def x86_proc_reg (i : Nat) (p : X86Process) : Word :=
    match p {
        { machine, .. } => x86_reg i machine
    }

/// The output channel, as byte words, in write order.
pub def x86_proc_output (p : X86Process) : List Word :=
    match p {
        { output, .. } => output
    }

/// Check the output channel and the exit code (low byte of rdi) in ONE
/// pass -- the process is affine, so inspecting it twice is an error.
pub def x86_proc_expect (expected_out : List Word) (expected_exit : Word) (p : X86Process) : Bool :=
    match p {
        { machine, output } =>
            Bool.and (words_beq expected_out output)
                (word_beq (word_take n8 (x86_reg n7 machine)) expected_exit)
    }

/// Check the output channel against expected byte words in one pass.
pub def x86_proc_output_beq (expected : List Word) (p : X86Process) : Bool :=
    match p {
        { output, .. } => words_beq expected output
    }
