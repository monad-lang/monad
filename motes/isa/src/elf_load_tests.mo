/// Tests for the A5 ELF loader (`src/elf_load.mo`): handcrafted `Elf`
/// records (no parse, no `Buf` natives -- the loader's purity is the
/// point) loaded into the machine model, with one observation per
/// state, the house pattern (`rv64_expect`, a single `rv64_mem_read`).
///
/// Zero-fill is only observable when it OVERWRITES a byte an earlier
/// segment wrote -- sparse memory reads 0 at unwritten addresses
/// anyway -- so the bss tests use two segments sharing a vaddr.
/// Addresses stay small (256): the I64->Word conversion is Peano and
/// its cost is O(value).

use parsec::binary {Endian}
use elf {Elf, ElfHeader, ProgramHeader}
use lib::word {Word, nat_to_word, word_beq}
use lib::rv64 {
    rv64_run_halt, rv64_pc, rv64_mem_read, rv64_expect,
}
use lib::elf_load {rv64_load_elf}

def n1 : Nat := Nat.of_i64 1
def n64 : Nat := Nat.of_i64 64
def n8 : Nat := Nat.of_i64 8

def base : I64 := 256i64

def w64 (x : I64) : Word := nat_to_word n64 (Nat.of_i64 x)

def w8 (x : I64) : Word := nat_to_word n8 (Nat.of_i64 x)

/// A minimal accepted header; the interesting fields are parameters.
def hdr (endian : Endian) (machine : I64) (file_type : I64) (entry : I64) : ElfHeader :=
    let h : ElfHeader := {
        cls := 2i64, endian := endian, version := 1i64, osabi := 0i64, abiversion := 0i64,
        file_type := file_type, machine := machine, entry := entry, phoff := 64i64,
        shoff := 0i64, flags := 0i64, ehsize := 64i64, phentsize := 56i64, phnum := 1i64,
        shentsize := 64i64, shnum := 0i64, shstrndx := 0i64
    } in h

/// One PT_LOAD program header.
def ph (offset : I64) (vaddr : I64) (filesz : I64) (memsz : I64) : ProgramHeader :=
    let p : ProgramHeader := {
        p_type := 1i64, flags := 5i64, offset := offset, vaddr := vaddr,
        paddr := vaddr, filesz := filesz, memsz := memsz, align := 4096i64
    } in p

def img (h : ElfHeader) (phs : List ProgramHeader) : Elf :=
    let e : Elf := {
        header := h, program_headers := phs,
        sections := List.empty, symbols := List.empty
    } in e

def load_fails (e : Elf) (file : List U8) : Bool :=
    match rv64_load_elf e file {
        Result.err _ => true,
        Result.ok _ => false,
    }

/// The A1 hand literal (addi x1, x0, 5) loaded through the ELF loader
/// and executed from the loaded pc -- loading and execution meet here.
#[test]
def test_load_then_execute : Bool :=
    let e : Elf := img (hdr Endian.little 243i64 2i64 base) [ph 0i64 base 4i64 4i64] in
    let file : List U8 := [0x93u8, 0x00u8, 0x50u8, 0x00u8] in
    match rv64_load_elf e file {
        Result.err _ => false,
        Result.ok s =>
            match rv64_run_halt (Nat.of_i64 1) s {
                Pair.pair _ s1 =>
                    rv64_expect [Pair.pair n1 (w64 5i64)] (w64 (I64.add base 4i64)) s1
            },
    }

/// pc is the entry point straight after loading, before any step.
#[test]
def test_load_sets_pc : Bool :=
    let e : Elf := img (hdr Endian.little 243i64 2i64 base) [ph 0i64 base 4i64 4i64] in
    let file : List U8 := [0x93u8, 0x00u8, 0x50u8, 0x00u8] in
    match rv64_load_elf e file {
        Result.err _ => false,
        Result.ok s => word_beq (rv64_pc s) (w64 base),
    }

/// Two segments share vaddr `base`; the later file offset wins.
#[test]
def test_shared_vaddr_later_segment_wins : Bool :=
    let e : Elf := img (hdr Endian.little 243i64 2i64 base) [
        ph 0i64 base 2i64 2i64,
        ph 2i64 base 2i64 2i64,
    ] in
    let file : List U8 := [0xAAu8, 0xBBu8, 0xCCu8, 0xDDu8] in
    match rv64_load_elf e file {
        Result.err _ => false,
        Result.ok s => word_beq (rv64_mem_read (w64 base) s) (w8 0xCCi64),
    }

/// The bss tail must OVERWRITE an earlier segment's byte: seg1 writes
/// 8 bytes at `base`, seg2 (later file offset) copies 2 and zero-fills
/// 4 -- mem[base+2] was 3, and is 0 only if the zero-fill ran.
#[test]
def test_zero_fill_overwrites : Bool :=
    let e : Elf := img (hdr Endian.little 243i64 2i64 base) [
        ph 0i64 base 8i64 8i64,
        ph 8i64 base 2i64 6i64,
    ] in
    let file : List U8 := [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 0xAAu8, 0xBBu8] in
    match rv64_load_elf e file {
        Result.err _ => false,
        Result.ok s =>
            word_beq (rv64_mem_read (w64 (I64.add base 2i64)) s) (w8 0i64),
    }

/// The zero-fill stops at memsz: mem[base+6] keeps seg1's byte 7.
#[test]
def test_zero_fill_stops_at_memsz : Bool :=
    let e : Elf := img (hdr Endian.little 243i64 2i64 base) [
        ph 0i64 base 8i64 8i64,
        ph 8i64 base 2i64 6i64,
    ] in
    let file : List U8 := [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 0xAAu8, 0xBBu8] in
    match rv64_load_elf e file {
        Result.err _ => false,
        Result.ok s =>
            word_beq (rv64_mem_read (w64 (I64.add base 6i64)) s) (w8 7i64),
    }

// ── Refusals ──────────────────────────────────────────────────────────

#[test]
def test_rejects_wrong_machine : Bool :=
    load_fails (img (hdr Endian.little 62i64 2i64 base) [ph 0i64 base 4i64 4i64])
        [0x93u8, 0x00u8, 0x50u8, 0x00u8]

#[test]
def test_rejects_big_endian : Bool :=
    load_fails (img (hdr Endian.big 243i64 2i64 base) [ph 0i64 base 4i64 4i64])
        [0x93u8, 0x00u8, 0x50u8, 0x00u8]

#[test]
def test_rejects_not_et_exec : Bool :=
    load_fails (img (hdr Endian.little 243i64 3i64 base) [ph 0i64 base 4i64 4i64])
        [0x93u8, 0x00u8, 0x50u8, 0x00u8]

#[test]
def test_rejects_filesz_gt_memsz : Bool :=
    load_fails (img (hdr Endian.little 243i64 2i64 base) [ph 0i64 base 8i64 4i64])
        [0x93u8, 0x00u8, 0x50u8, 0x00u8]

#[test]
def test_rejects_extends_past_end : Bool :=
    load_fails (img (hdr Endian.little 243i64 2i64 base) [ph 0i64 base 8i64 8i64])
        [0x93u8, 0x00u8, 0x50u8, 0x00u8]

#[test]
def test_rejects_offset_past_end : Bool :=
    load_fails (img (hdr Endian.little 243i64 2i64 base) [ph 64i64 base 4i64 4i64])
        [0x93u8, 0x00u8, 0x50u8, 0x00u8]

#[test]
def test_rejects_out_of_order_offsets : Bool :=
    load_fails (img (hdr Endian.little 243i64 2i64 base) [
        ph 4i64 base 2i64 2i64,
        ph 2i64 base 2i64 2i64,
    ]) [1u8, 2u8, 3u8, 4u8, 5u8, 6u8]
