/// Tests for the x86-64 machine model (`src/x86.mo`): hand-written
/// programs run on the model, with registers/rip/flags/memory asserted
/// after the run. A4.2 grows the qemu-x86_64 differential harness;
/// these tests pin the model's own semantics first.
///
/// Every byte sequence below is a real `llvm-mc --arch=x86-64`
/// encoding (checked with objdump), so the decoder is tested against
/// the toolchain's output, not against a test-side encoder that could
/// share a misunderstanding with the model. A4.2 re-checks them
/// end-to-end against qemu and native hardware.
///
/// NOT re-exported by `lib.mo` (a `#[test]` in a hub-re-exported file
/// is undiscoverable). Register indices: rax 0, rcx 1, rdx 2, rbx 3,
/// rsp 4, rbp 5, rsi 6, rdi 7, r8-r15 = 8-15.

use lib::word {
    Word, nat_to_word, word_beq, word_not, word_replicate, word_cat, word_take,
}

use lib::x86 {
    X86State, X86Inst, X86Halt, X86Flags, X86Alu, X86RM, X86Src, X86Process,
    x86_state_zero, x86_decode, x86_run, x86_run_halt,
    x86_rip, x86_mem_read, x86_expect,
    x86_load_bytes, x86_set_reg,
    x86_proc_mk, x86_proc_step, x86_proc_run_halt, x86_proc_expect,
}

// ── Test-side helpers ─────────────────────────────────────────────────

def n0 : Nat := Nat.zero
def n1 : Nat := Nat.of_i64 1
def n2 : Nat := Nat.of_i64 2
def n3 : Nat := Nat.of_i64 3
def n4 : Nat := Nat.of_i64 4
def n8 : Nat := Nat.of_i64 8
def n9 : Nat := Nat.of_i64 9
def n10 : Nat := Nat.of_i64 10
def n11 : Nat := Nat.of_i64 11
def n12 : Nat := Nat.of_i64 12
def n64 : Nat := Nat.of_i64 64

/// A byte literal.
def b (k : I64) : Word := nat_to_word n8 (Nat.of_i64 k)

/// A 64-bit constant word from a small I64 (Peano cost is O(value)).
def w64c (k : I64) : Word := nat_to_word n64 (Nat.of_i64 k)

/// Run `prog` loaded at address 0 for exactly `steps` steps.
def run_prog (steps : I64) (prog : List Word) : Option X86State :=
    x86_run (Nat.of_i64 steps) (x86_load_bytes (w64c 0) prog x86_state_zero)

/// Flags equality, field by field.
def flags_beq (f : X86Flags) (cf : Bool) (zf : Bool) (sf : Bool) (of : Bool) : Bool :=
    Bool.and (f.cf == cf)
        (Bool.and (f.zf == zf) (Bool.and (f.sf == sf) (f.of == of)))

def regs_expect_local (checks : List (Pair Nat Word)) (xs : List Word) : Bool :=
    match checks {
        List.empty => true,
        List.cons c rest => match c {
            Pair.pair i expected =>
                match reg_read_local i xs {
                    Pair.pair v x1 => Bool.and (word_beq v expected) (regs_expect_local rest x1)
                }
        }
    }

def reg_read_local (i : Nat) (xs : List Word) : Pair Word (List Word) :=
    match xs {
        List.empty => Pair.pair (word_replicate n64 false) List.empty,
        List.cons x xt => match i {
            Nat.zero => Pair.pair x (List.cons x xt),
            Nat.succ k =>
                match reg_read_local k xt {
                    Pair.pair v rest => Pair.pair v (List.cons x rest)
                }
        }
    }

/// Check registers, rip and flags in ONE pass (the state is affine).
def expect_full (checks : List (Pair Nat Word)) (expected_rip : Word)
    (cf : Bool) (zf : Bool) (sf : Bool) (of : Bool) (s : X86State) : Bool :=
    match s {
        { regs, flags, rip, .. } =>
            Bool.and (regs_expect_local checks regs)
                (Bool.and (word_beq rip expected_rip) (flags_beq flags cf zf sf of))
    }

// ── Decoder shape cross-checks ────────────────────────────────────────

/// 48 83 f8 03 = cmp $3, %rax: ALU cmp, w=64, dst rax, imm 3, length 4.
/// The typed scrutinee bindings work around the Rust host's unused-
/// import analysis not counting pattern-position constructor uses.
#[test]
def test_decode_cmp_imm_shape : Bool :=
    match x86_decode [b 0x48, b 0x83, b 0xF8, b 0x03] {
        Option.none => false,
        Option.some p => match p {
            Pair.pair inst len =>
                let inst2 : X86Inst := inst in
                Bool.and (Nat.eq len (Nat.of_i64 4))
                    (match inst2 {
                        X86Inst.x86_alu a w dst src =>
                            let a2 : X86Alu := a in
                            let dst2 : X86RM := dst in
                            let src2 : X86Src := src in
                            match a2 {
                                X86Alu.x86_alu_cmp =>
                                    match dst2 {
                                        X86RM.x86_rm_reg r =>
                                            match src2 {
                                                X86Src.x86_src_imm v =>
                                                    Bool.and (Nat.eq w n64)
                                                        (Bool.and (Nat.eq r n0) (word_beq v (w64c 3))),
                                                _ => false
                                            },
                                        _ => false
                                    },
                                _ => false
                            },
                        _ => false
                    })
        }
    }

/// 48 c7 c0 05 00 00 00 = mov $5, %rax: length 7 (REX + opcode + ModRM
/// + imm32).
#[test]
def test_decode_mov_imm_length : Bool :=
    match x86_decode [b 0x48, b 0xC7, b 0xC0, b 0x05, b 0x00, b 0x00, b 0x00] {
        Option.none => false,
        Option.some p => match p {
            Pair.pair inst len => Nat.eq len (Nat.of_i64 7)
        }
    }

/// An unsupported opcode (0f 0b = ud2) fails to decode.
#[test]
def test_decode_unsupported_is_none : Bool :=
    match x86_decode [b 0x0F, b 0x0B] {
        Option.none => true,
        Option.some _ => false
    }

// ── Semantic tests ────────────────────────────────────────────────────

/// mov $5,%rax; mov $3,%rbx; add %rbx,%rax -- rax=8, rip=17.
#[test]
def test_mov_add : Bool :=
    match run_prog 3 [
        b 0x48, b 0xC7, b 0xC0, b 0x05, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xC7, b 0xC3, b 0x03, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x01, b 0xD8
    ] {
        Option.none => false,
        Option.some s =>
            x86_expect [Pair.pair n0 (w64c 8), Pair.pair n3 (w64c 3)] (w64c 17) s
    }

/// mov $5,%rax; cmp $3,%rax; jg +7; mov $99,%rdx -- the branch is
/// taken (5 > 3 signed), rdx stays 0, rip lands past the skipped mov.
/// cmp 5-3: ZF=0 SF=0 OF=0 CF=0.
#[test]
def test_cmp_jg_taken : Bool :=
    match run_prog 3 [
        b 0x48, b 0xC7, b 0xC0, b 0x05, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x83, b 0xF8, b 0x03,
        b 0x7F, b 0x07,
        b 0x48, b 0xC7, b 0xC2, b 0x63, b 0x00, b 0x00, b 0x00
    ] {
        Option.none => false,
        Option.some s =>
            expect_full [Pair.pair n0 (w64c 5), Pair.pair n2 (w64c 0)] (w64c 20)
                false false false false s
    }

/// mov $3,%rax; cmp $5,%rax; jb +7; mov $88,%rdx -- 3 < 5 unsigned, so
/// CF=1 and the branch is taken. cmp 3-5: CF=1 SF=1 (result -2).
#[test]
def test_cmp_jb_borrow : Bool :=
    match run_prog 3 [
        b 0x48, b 0xC7, b 0xC0, b 0x03, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x83, b 0xF8, b 0x05,
        b 0x72, b 0x07,
        b 0x48, b 0xC7, b 0xC2, b 0x58, b 0x00, b 0x00, b 0x00
    ] {
        Option.none => false,
        Option.some s =>
            expect_full [Pair.pair n0 (w64c 3), Pair.pair n2 (w64c 0)] (w64c 20)
                true false true false s
    }

/// mov $5,%rax; cmp $5,%rax; sete %cl -- equal, so ZF=1 and cl=1.
#[test]
def test_sete : Bool :=
    match run_prog 3 [
        b 0x48, b 0xC7, b 0xC0, b 0x05, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x83, b 0xF8, b 0x05,
        b 0x0F, b 0x94, b 0xC1
    ] {
        Option.none => false,
        Option.some s =>
            expect_full [Pair.pair n1 (w64c 1)] (w64c 14)
                false true false false s
    }

/// mov $64,%rbx; mov $42,%rax; mov %rax,(%rbx); mov (%rbx),%r8 --
/// memory round-trip through the ModRM form.
#[test]
def test_memory_roundtrip : Bool :=
    match run_prog 4 [
        b 0x48, b 0xC7, b 0xC3, b 0x40, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xC7, b 0xC0, b 0x2A, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x89, b 0x03,
        b 0x4C, b 0x8B, b 0x03
    ] {
        Option.none => false,
        Option.some s =>
            x86_expect [Pair.pair n8 (w64c 42)] (w64c 20) s
    }

/// The store really wrote the byte at address 64.
#[test]
def test_memory_store_byte : Bool :=
    match run_prog 3 [
        b 0x48, b 0xC7, b 0xC3, b 0x40, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xC7, b 0xC0, b 0x2A, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x89, b 0x03
    ] {
        Option.none => false,
        Option.some s => word_beq (x86_mem_read (w64c 64) s) (b 0x2A)
    }

/// mov $64,%rbx; lea 8(%rbx),%r9 -- r9 = 72, no memory access.
#[test]
def test_lea_disp : Bool :=
    match run_prog 2 [
        b 0x48, b 0xC7, b 0xC3, b 0x40, b 0x00, b 0x00, b 0x00,
        b 0x4C, b 0x8D, b 0x4B, b 0x08
    ] {
        Option.none => false,
        Option.some s => x86_expect [Pair.pair n9 (w64c 72)] (w64c 11) s
    }

/// lea 0(%rip),%r10 at address 0 -- r10 = the next rip = 7.
#[test]
def test_lea_rip_relative : Bool :=
    match run_prog 1 [b 0x4C, b 0x8D, b 0x15, b 0x00, b 0x00, b 0x00, b 0x00] {
        Option.none => false,
        Option.some s => x86_expect [Pair.pair n10 (w64c 7)] (w64c 7) s
    }

/// mov $2,%rbx; mov $3,%rcx; mov %rbx,(%rbx,%rcx,4) -- SIB addressing:
/// the byte 2 is written at 2 + 3*4 = 14.
#[test]
def test_sib_addressing : Bool :=
    match run_prog 3 [
        b 0x48, b 0xC7, b 0xC3, b 0x02, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xC7, b 0xC1, b 0x03, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x89, b 0x1C, b 0x8B
    ] {
        Option.none => false,
        Option.some s => word_beq (x86_mem_read (w64c 14) s) (b 0x02)
    }

/// mov $1,%rax; shl $4,%rax -- rax=16; count > 1 so OF reads false
/// (recorded choice), CF is bit 60 of 1 = 0.
#[test]
def test_shl_imm : Bool :=
    match run_prog 2 [
        b 0x48, b 0xC7, b 0xC0, b 0x01, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xC1, b 0xE0, b 0x04
    ] {
        Option.none => false,
        Option.some s =>
            expect_full [Pair.pair n0 (w64c 16)] (w64c 11)
                false false false false s
    }

/// mov $6,%rax; mov $7,%rbx; imul %rbx,%rax -- rax=42, no overflow.
#[test]
def test_imul_two_operand : Bool :=
    match run_prog 3 [
        b 0x48, b 0xC7, b 0xC0, b 0x06, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xC7, b 0xC3, b 0x07, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x0F, b 0xAF, b 0xC3
    ] {
        Option.none => false,
        Option.some s =>
            expect_full [Pair.pair n0 (w64c 42)] (w64c 18)
                false false false false s
    }

/// mov $100,%rax; cqo; mov $7,%rbx; div %rbx -- rax=14, rdx=2.
#[test]
def test_div_unsigned : Bool :=
    match run_prog 4 [
        b 0x48, b 0xC7, b 0xC0, b 0x64, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0x99,
        b 0x48, b 0xC7, b 0xC3, b 0x07, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xF7, b 0xF3
    ] {
        Option.none => false,
        Option.some s =>
            x86_expect [Pair.pair n0 (w64c 14), Pair.pair n2 (w64c 2)] (w64c 19) s
    }

/// mov $-100,%rax; cqo; mov $7,%rbx; idiv %rbx -- rax=-14, rdx=-2
/// (two's complement: -14 = ~13, -2 = ~1).
#[test]
def test_idiv_signed : Bool :=
    match run_prog 4 [
        b 0x48, b 0xC7, b 0xC0, b 0x9C, b 0xFF, b 0xFF, b 0xFF,
        b 0x48, b 0x99,
        b 0x48, b 0xC7, b 0xC3, b 0x07, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xF7, b 0xFB
    ] {
        Option.none => false,
        Option.some s =>
            x86_expect
                [Pair.pair n0 (word_not (w64c 13)), Pair.pair n2 (word_not (w64c 1))]
                (w64c 19) s
    }

/// mov $-1,%rax; movzbl %al,%ecx; movsbl %al,%edx -- rcx=255 (zero
/// extend); rdx=0xFFFFFFFF: movsbl writes the 32-bit edx, which zero-
/// extends into rdx (the sign extension stops at 32 bits). The
/// constant is built by concatenation -- nat_to_word costs O(value),
/// so a literal 0xFFFFFFFF would be a four-billion-node Peano chain.
#[test]
def test_movzx_movsx : Bool :=
    let low_ones : Word := word_cat (word_replicate (Nat.of_i64 32) true)
        (word_replicate (Nat.of_i64 32) false) in
    match run_prog 3 [
        b 0x48, b 0xC7, b 0xC0, b 0xFF, b 0xFF, b 0xFF, b 0xFF,
        b 0x0F, b 0xB6, b 0xC8,
        b 0x0F, b 0xBE, b 0xD0
    ] {
        Option.none => false,
        Option.some s =>
            x86_expect
                [Pair.pair n1 (w64c 255), Pair.pair n2 low_ones]
                (w64c 13) s
    }

/// mov $-1,%rax; mov $1,%eax -- a 32-bit write zeroes the upper half.
#[test]
def test_mov_eax_zero_extends : Bool :=
    match run_prog 2 [
        b 0x48, b 0xC7, b 0xC0, b 0xFF, b 0xFF, b 0xFF, b 0xFF,
        b 0xB8, b 0x01, b 0x00, b 0x00, b 0x00
    ] {
        Option.none => false,
        Option.some s => x86_expect [Pair.pair n0 (w64c 1)] (w64c 12) s
    }

/// mov $128,%rsp; mov $42,%rax; push %rax; pop %r11 -- r11=42 and rsp
/// is back to 128.
#[test]
def test_push_pop : Bool :=
    match run_prog 4 [
        b 0x48, b 0xC7, b 0xC4, b 0x80, b 0x00, b 0x00, b 0x00,
        b 0x48, b 0xC7, b 0xC0, b 0x2A, b 0x00, b 0x00, b 0x00,
        b 0x50,
        b 0x41, b 0x5B
    ] {
        Option.none => false,
        Option.some s =>
            x86_expect [Pair.pair n11 (w64c 42), Pair.pair n4 (w64c 128)] (w64c 17) s
    }

/// call/ret: mov $128,%rsp; call +3; mov %rax,%r12; func: mov $42,%rax;
/// ret. The call pushes the return address (12) at 120, func runs, ret
/// pops it, and the mov after the call stores 42 in r12.
#[test]
def test_call_ret : Bool :=
    match run_prog 5 [
        b 0x48, b 0xC7, b 0xC4, b 0x80, b 0x00, b 0x00, b 0x00,
        b 0xE8, b 0x03, b 0x00, b 0x00, b 0x00,
        b 0x49, b 0x89, b 0xC4,
        b 0x48, b 0xC7, b 0xC0, b 0x2A, b 0x00, b 0x00, b 0x00,
        b 0xC3
    ] {
        Option.none => false,
        Option.some s =>
            x86_expect
                [Pair.pair n12 (w64c 42), Pair.pair n0 (w64c 42), Pair.pair n4 (w64c 128)]
                (w64c 15) s
    }

/// The call pushed the 8-byte return address 12 at rsp-8 = 120.
#[test]
def test_call_pushes_return_address : Bool :=
    match run_prog 2 [
        b 0x48, b 0xC7, b 0xC4, b 0x80, b 0x00, b 0x00, b 0x00,
        b 0xE8, b 0x03, b 0x00, b 0x00, b 0x00,
        b 0x49, b 0x89, b 0xC4,
        b 0x48, b 0xC7, b 0xC0, b 0x2A, b 0x00, b 0x00, b 0x00,
        b 0xC3
    ] {
        Option.none => false,
        Option.some s => word_beq (x86_mem_read (w64c 120) s) (b 0x0C)
    }

// ── Halt reasons ──────────────────────────────────────────────────────

/// syscall halts with the syscall reason, rip left at the instruction.
/// The typed scrutinee binding works around the Rust host's unused-
/// import analysis not counting pattern-position constructor uses (the
/// gap this comment records; `lib::elf_load`'s `checked_entry` carries
/// the same workaround).
#[test]
def test_syscall_halts : Bool :=
    match x86_run_halt (Nat.of_i64 4) (x86_load_bytes (w64c 0) [b 0x0F, b 0x05] x86_state_zero) {
        Pair.pair reason s =>
            match reason {
                Option.some r =>
                    let r2 : X86Halt := r in
                    match r2 {
                        X86Halt.x86_halt_syscall => word_beq (x86_rip s) (w64c 0),
                        _ => false
                    },
                Option.none => false
            }
    }

/// ud2 (0f 0b) is unsupported: the machine halts illegal.
#[test]
def test_illegal_halts : Bool :=
    match x86_run_halt (Nat.of_i64 4) (x86_load_bytes (w64c 0) [b 0x0F, b 0x0B] x86_state_zero) {
        Pair.pair reason s =>
            match reason {
                Option.some r =>
                    match r {
                        X86Halt.x86_halt_illegal => true,
                        _ => false
                    },
                Option.none => false
            }
    }

/// mov $1,%rax; cqo; mov $0,%rbx; div %rbx -- division by zero halts
/// with the divide error.
#[test]
def test_div_zero_halts : Bool :=
    match x86_run_halt (Nat.of_i64 8)
        (x86_load_bytes (w64c 0) [
            b 0x48, b 0xC7, b 0xC0, b 0x01, b 0x00, b 0x00, b 0x00,
            b 0x48, b 0x99,
            b 0x48, b 0xC7, b 0xC3, b 0x00, b 0x00, b 0x00, b 0x00,
            b 0x48, b 0xF7, b 0xF3
        ] x86_state_zero) {
        Pair.pair reason s =>
            match reason {
                Option.some r =>
                    match r {
                        X86Halt.x86_halt_divide_error => true,
                        _ => false
                    },
                Option.none => false
            }
    }

// ── Process model tests (A4.2) ───────────────────────────────────────

def n6t : Nat := Nat.of_i64 6
def n7t : Nat := Nat.of_i64 7
def buf_addr : Word := w64c 256

def words_beq_local (xs : List Word) (ys : List Word) : Bool :=
    match xs {
        List.empty => match ys {
            List.empty => true,
            _ => false
        },
        List.cons x xt => match ys {
            List.empty => false,
            List.cons y yt => Bool.and (word_beq x y) (words_beq_local xt yt)
        }
    }

def set_regs (pairs : List (Pair Nat Word)) (s : X86State) : X86State :=
    match pairs {
        List.empty => s,
        List.cons c rest => match c {
            Pair.pair i v => set_regs rest (x86_set_reg i v s)
        }
    }

/// A process with one syscall (0f 05) at address 0, rip 0, the given
/// registers set, and `data` loaded at buf_addr.
def proc_setup (regs : List (Pair Nat Word)) (data : List Word) : X86Process :=
    let m1 : X86State := x86_load_bytes (w64c 0) [b 0x0F, b 0x05] x86_state_zero in
    let m2 : X86State := x86_load_bytes buf_addr data m1 in
    let m3 : X86State := set_regs regs m2 in
    x86_proc_mk m3 List.empty

/// Check the output channel, rax's low byte and rip in ONE pass (the
/// process is affine). Expected byte words are 8-bit: word_beq is
/// length-sensitive, so a 64-bit literal never equals a low byte. The write return value lives in rax while the
/// exit code lives in rdi, so this is separate from x86_proc_expect.
def proc_write_expect (expected_out : List Word) (expected_rax : Word) (expected_rip : Word)
    (p : X86Process) : Bool :=
    match p {
        { machine, output } =>
            match machine {
                { regs, rip, .. } =>
                    match reg_read_local n0 regs {
                        Pair.pair rax _ =>
                            Bool.and (words_beq_local expected_out output)
                                (Bool.and (word_beq (word_take n8 rax) expected_rax)
                                    (word_beq rip expected_rip))
                    }
            }
    }

/// write(1, buf, 2) with "AB" at buf: the output gains both bytes,
/// rax returns the count 2, rip advances past the 2-byte syscall, and
/// the process keeps running.
#[test]
def test_proc_write_appends_output : Bool :=
    let p0 : X86Process := proc_setup
        [Pair.pair n0 (w64c 1), Pair.pair n6t buf_addr, Pair.pair n2 (w64c 2),
            Pair.pair n7t (w64c 1)]
        [b 0x41, b 0x42] in
    match x86_proc_step p0 {
        Pair.pair halted p =>
            Bool.and (Bool.not halted)
                (proc_write_expect [b 0x41, b 0x42] (b 2) (w64c 2) p)
    }

/// exit(7) halts the process with the code left in rdi.
#[test]
def test_proc_exit_halts_with_code : Bool :=
    let p0 : X86Process := proc_setup
        [Pair.pair n0 (w64c 60), Pair.pair n7t (w64c 7)] List.empty in
    match x86_proc_run_halt (Nat.of_i64 8) p0 {
        Pair.pair halted p =>
            Bool.and halted (x86_proc_expect List.empty (b 7) p)
    }

/// An unknown syscall number halts (recorded A4.2 scope decision).
#[test]
def test_proc_unknown_syscall_halts : Bool :=
    let p0 : X86Process := proc_setup [Pair.pair n0 (w64c 999)] List.empty in
    match x86_proc_run_halt (Nat.of_i64 8) p0 {
        Pair.pair halted p =>
            Bool.and halted (x86_proc_expect List.empty (b 0) p)
    }
