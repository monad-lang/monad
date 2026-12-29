/// ELF loading for the RV64 model (the A5 remainder): a parsed ELF
/// (motes/elf) plus the file's bytes become an `RV64State` -- each
/// PT_LOAD segment copied to its vaddr, the memsz-filesz tail
/// zero-filled, pc = entry.
///
/// The loader is PURE and single-traversal: it takes the parsed `Elf`
/// record and the file as a `List U8`, threading each exactly once, so
/// the native-backed `InputBytes`/`Buf` path (`elf.parse`, `buf_len`,
/// `buf_get_u8`) stays at the CALLER's boundary -- the same trust
/// position the A2 harness gave llvm-objcopy, now held by our own
/// tested mote. Proofs (A3) can build `Elf` records directly and reason
/// about this def; the differential harness feeds it ld.lld output.
///
/// Scope decisions, recorded in the plan rather than discovered later:
///   - Only little-endian ELF64 RISC-V ET_EXEC images are accepted
///     (e_machine 243, EI_CLASS 2, EI_DATA 1, e_type 2); p_vaddr is
///     used as-is, which is what ET_EXEC means (no load base).
///   - PT_LOAD file ranges must be disjoint and in increasing p_offset
///     order; segments are applied in that order, so a later segment
///     overwrites an earlier one at a shared vaddr. ld.lld emits
///     exactly this shape (its headers LOAD and .text LOAD share
///     vaddr 0x1000), and it matches qemu's program-header-order
///     loading for that output.
///   - Non-PT_LOAD program headers are ignored. Addresses convert
///     through `Nat` (Peano cost O(value)); the claims ledger records
///     the measured per-fixture cost.
use parsec::binary {Endian}
use elf {Elf, ElfHeader, ProgramHeader}
use lib::word {Word, nat_to_word, word_add}
use lib::rv64 {RV64State, rv64_state_zero, rv64_set_pc, rv64_write_byte}

def n8 : Nat := Nat.of_i64 8
def n64 : Nat := Nat.of_i64 64

/// A non-negative I64 as a 64-bit word. ELF address fields are
/// non-negative for any userspace image; `Nat.of_i64` clamps negatives
/// to zero, which the header checks make unreachable for the fields
/// that matter.
def i64_to_word (x : I64) : Word := nat_to_word n64 (Nat.of_i64 x)

def byte_to_word (b : U8) : Word := nat_to_word n8 (Nat.of_i64 (U8.to_i64 b))

def zero_word : Word := nat_to_word n8 Nat.zero

def one_word : Word := i64_to_word 1i64

/// Why an image is refused, or its entry point. `h` is `Copy`, so the
/// repeated field reads are licensed. Keep the `ed` annotation: monad-rs's
/// unused-import analysis does not count pattern constructor uses, and
/// without it the host warns on the `Endian` import.
def checked_entry (h : ElfHeader) : Result String I64 :=
    let ed : Endian := h.endian in
    match ed {
        Endian.big => Result.err "big-endian image (the model fetches little-endian)",
        Endian.little =>
            if Bool.not (I64.beq h.machine 243i64) then
                Result.err "not a RISC-V image (e_machine != 243)"
            else if Bool.not (I64.beq h.cls 2i64) then
                Result.err "not an ELF64 image (EI_CLASS != 2)"
            else if Bool.not (I64.beq h.file_type 2i64) then
                Result.err "not an ET_EXEC image (no load base is modelled)"
            else Result.ok h.entry,
    }

/// Drop `n` bytes; `none` when the list is shorter.
def drop_bytes (n : Nat) (xs : List U8) : Option (List U8) :=
    match n {
        Nat.zero => Option.some xs,
        Nat.succ k => match xs {
            List.empty => Option.none,
            List.cons _ rest => drop_bytes k rest,
        },
    }

/// Take `n` bytes as (taken, remaining suffix); `none` when the list
/// is shorter -- this is the loader's bounds check.
def take_bytes (n : Nat) (xs : List U8) : Option (Pair (List U8) (List U8)) :=
    match n {
        Nat.zero => Option.some (Pair.pair List.empty xs),
        Nat.succ k => match xs {
            List.empty => Option.none,
            List.cons b rest =>
                match take_bytes k rest {
                    Option.none => Option.none,
                    Option.some p => match p {
                        Pair.pair taken suffix =>
                            Option.some (Pair.pair (List.cons b taken) suffix),
                    },
                },
        },
    }

/// Write `xs` at `addr`, `addr + 1`, ... as byte words.
def copy_bytes (xs : List U8) (addr : Word) (s : RV64State) : RV64State :=
    match xs {
        List.empty => s,
        List.cons b rest =>
            copy_bytes rest (word_add addr one_word) (rv64_write_byte addr (byte_to_word b) s),
    }

/// Zero-fill `n` bytes at `addr` -- the .bss tail of a segment.
def zero_fill (n : Nat) (addr : Word) (s : RV64State) : RV64State :=
    match n {
        Nat.zero => s,
        Nat.succ k =>
            zero_fill k (word_add addr one_word) (rv64_write_byte addr zero_word s),
    }

/// Copy one PT_LOAD's bytes to its vaddr and zero-fill the memsz tail.
/// `p` is `Copy`, so the repeated field reads are licensed.
def write_seg (p : ProgramHeader) (bytes : List U8) (s : RV64State) : RV64State :=
    let vaddr : Word := i64_to_word p.vaddr in
    let s1 : RV64State := copy_bytes bytes vaddr s in
    zero_fill (Nat.of_i64 (I64.sub p.memsz p.filesz))
        (word_add vaddr (i64_to_word p.filesz)) s1

/// Apply one program header: validate, slice its bytes out of the file
/// suffix, write them, and return the advanced (suffix, offset, state).
/// `p` is `Copy`; the file suffix and state are threaded exactly once.
def load_one (p : ProgramHeader) (file : List U8) (pos : I64) (s : RV64State)
    : Result String (Pair (List U8) (Pair I64 RV64State)) :=
    if I64.lt p.offset pos then
        Result.err "PT_LOAD file ranges out of order (offset moves backwards)"
    else if I64.gt p.filesz p.memsz then
        Result.err "PT_LOAD filesz > memsz"
    else
        match drop_bytes (Nat.of_i64 (I64.sub p.offset pos)) file {
            Option.none => Result.err "PT_LOAD offset past end of file",
            Option.some file1 =>
                match take_bytes (Nat.of_i64 p.filesz) file1 {
                    Option.none => Result.err "PT_LOAD extends past end of file",
                    Option.some sliced => match sliced {
                        Pair.pair bytes file2 =>
                            let s1 : RV64State := write_seg p bytes s in
                            Result.ok (Pair.pair file2
                                (Pair.pair (I64.add p.offset p.filesz) s1)),
                    },
                },
        }

/// Walk the program headers once, threading the file suffix and the
/// machine state; non-PT_LOAD headers are skipped without advancing.
def load_segs (phs : List ProgramHeader) (file : List U8) (pos : I64) (s : RV64State)
    : Result String RV64State :=
    match phs {
        List.empty => Result.ok s,
        List.cons p rest =>
            if I64.beq p.p_type 1i64 then
                match load_one p file pos s {
                    Result.err msg => Result.err msg,
                    Result.ok r => match r {
                        Pair.pair f2 r2 => match r2 {
                            Pair.pair p2 s2 => load_segs rest f2 p2 s2,
                        },
                    },
                }
            else load_segs rest file pos s,
    }

/// Load a parsed ELF image into a fresh machine state. `file` must be
/// the same bytes `e` was parsed from. See the module header for the
/// accepted image shape and the segment-ordering restriction.
pub def rv64_load_elf (e : Elf) (file : List U8) : Result String RV64State :=
    match e {
        { header, program_headers, .. } =>
            match checked_entry header {
                Result.err msg => Result.err msg,
                Result.ok entry =>
                    match load_segs program_headers file 0i64 rv64_state_zero {
                        Result.err msg => Result.err msg,
                        Result.ok s => Result.ok (rv64_set_pc (i64_to_word entry) s),
                    },
            },
    }
