/// The sparse byte memory shared by the machine models (`lib::rv64`,
/// `lib::x86`): an association list `List (Pair Word Word)` mapping an
/// address word to an 8-bit byte word. Real addresses never become Peano
/// Nats, which is what makes a flat `List` memory impossible; lookup is a
/// linear scan, honest for a reference model. Reads of unwritten addresses
/// return zero.
///
/// Extracted from `lib::rv64` (A4.1) so both machine models share one
/// memory implementation; the rv64 call sites are unchanged.

use lib::word {
    Word, word_of_bits, nat_to_word, word_replicate, word_beq,
    word_add, word_cat, word_take, word_drop,
}

def n1 : Nat := Nat.of_i64 1
def n8 : Nat := Nat.of_i64 8

/// A 64-bit constant word from a small I64 (Peano cost is O(value)).
def wconst (n : I64) : Word := nat_to_word (Nat.of_i64 64) (Nat.of_i64 n)

/// Read the byte at `addr`, returning the memory unchanged. One
/// traversal; capture-and-keep is licensed by `Copy Word`.
pub def mem_read (addr : Word) (mem : List (Pair Word Word)) : Pair Word (List (Pair Word Word)) :=
    match mem {
        List.empty => Pair.pair (word_replicate n8 false) List.empty,
        List.cons entry rest => match entry {
            Pair.pair a b => mem_read_entry addr a b rest
        }
    }

/// The scan continues in the entry helper so the compared key and the
/// rebuilt entry are typed PARAMETERS (Copy Word licenses their second
/// use); a match binder would carry an unresolved type and the affine
/// walk would reject the rebuild.
///
/// `#[terminating rest]`: the size-change rule scans positions left to
/// right and demands the FIRST non-self argument be a subterm of its
/// parameter, but here the key/value positions change laterally (a2, b2
/// come from the list, not from a, b) and only `rest` descends -- the
/// accumulator shape the rule cannot state (lang/src/termination.mo's
/// own comment sends such defs to a verified measure). The measure
/// holds: every call passes rest2, a strict subterm of rest. The call
/// sits in a let, not a match scrutinee, because check_body does not
/// descend into scrutinees -- a call hidden there would be unjudged.
#[terminating rest]
def mem_read_entry (addr : Word) (a : Word) (b : Word)
    (rest : List (Pair Word Word)) : Pair Word (List (Pair Word Word)) :=
    match word_beq addr a {
        true => Pair.pair b (List.cons (Pair.pair a b) rest),
        false => match rest {
            List.empty => Pair.pair (word_replicate n8 false) (List.cons (Pair.pair a b) List.empty),
            List.cons entry2 rest2 => match entry2 {
                Pair.pair a2 b2 =>
                    let r : Pair Word (List (Pair Word Word)) := mem_read_entry addr a2 b2 rest2 in
                    match r {
                        Pair.pair v m => Pair.pair v (List.cons (Pair.pair a b) m)
                    }
            }
        }
    }

pub def mem_write (addr : Word) (v : Word) (mem : List (Pair Word Word)) : List (Pair Word Word) :=
    match mem {
        List.empty => List.cons (Pair.pair addr v) List.empty,
        List.cons entry rest => match entry {
            Pair.pair a b => mem_write_entry addr v a b rest
        }
    }

/// Same shape and same measure as `mem_read_entry` above: the key/value
/// positions move laterally, only `rest` descends, and the measure holds.
#[terminating rest]
def mem_write_entry (addr : Word) (v : Word) (a : Word) (b : Word)
    (rest : List (Pair Word Word)) : List (Pair Word Word) :=
    match word_beq addr a {
        true => List.cons (Pair.pair a v) rest,
        false => match rest {
            List.empty => List.cons (Pair.pair a b) (List.cons (Pair.pair addr v) List.empty),
            List.cons entry2 rest2 => match entry2 {
                Pair.pair a2 b2 =>
                    let m : List (Pair Word Word) := mem_write_entry addr v a2 b2 rest2 in
                    List.cons (Pair.pair a b) m
            }
        }
    }

/// Read `n` bytes at `addr`, little-endian: the byte at `addr` is the
/// least significant. The result is exactly n*8 bits wide.
pub def mem_read_n (n : Nat) (addr : Word) (mem : List (Pair Word Word)) : Pair Word (List (Pair Word Word)) :=
    match n {
        Nat.zero => Pair.pair (word_of_bits List.empty) mem,
        Nat.succ k =>
            match mem_read addr mem {
                Pair.pair b m1 =>
                    match mem_read_n k (word_add addr (wconst 1)) m1 {
                        Pair.pair hi m2 => Pair.pair (word_cat b hi) m2
                    }
            }
    }

/// Write the low n*8 bits of `v` at `addr`, little-endian.
pub def mem_write_n (n : Nat) (addr : Word) (v : Word) (mem : List (Pair Word Word)) : List (Pair Word Word) :=
    match n {
        Nat.zero => mem,
        Nat.succ k =>
            mem_write_n k (word_add addr (wconst 1)) (word_drop n8 v)
                (mem_write addr (word_take n8 v) mem)
    }
