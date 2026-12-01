/// Byte-level helpers for the floor's packed payloads. Pure: no IO, no
/// natives, so it is the one part of `sys` that can be tested without a
/// platform.

/// Split on ASCII space, dropping empty fields (the C packs single spaces,
/// but a stray trailing one must not yield a phantom field).
pub def Text.words (s : String) : List String :=
    Text.words_go s 0 0 (String.length s) List.empty

#[terminating]
def Text.words_go (s : String) (i : I64) (start : I64) (n : I64) (acc : List String) : List String :=
    if I64.lt i n
    then
        if Text.is_space (String.get s i)
        then Text.words_go s (i + 1) (i + 1) n (Text.push s start i acc)
        else Text.words_go s (i + 1) start n acc
    else List.reverse (Text.push s start n acc)

def Text.is_space (b : Option U8) : Bool :=
    match b {
        Option.some c => I64.beq (U8.to_i64 c) 32,
        Option.none => false,
    }

def Text.push (s : String) (start : I64) (stop : I64) (acc : List String) : List String :=
    if I64.lt start stop then List.cons (String.slice s start (stop - start)) acc else acc

/// A decimal `I64`, or `Result.err` naming the offending text.
pub def Text.parse_i64 (s : String) : Result String I64 :=
    let n : I64 := String.length s in
    if I64.lt n 1 then Result.err "empty number"
    else Text.parse_digits s 0 n 1 0

#[terminating]
def Text.parse_digits (s : String) (i : I64) (n : I64) (sign : I64) (acc : I64) : Result String I64 :=
    if I64.beq i n
    then Result.ok (sign * acc)
    else match String.get s i {
        Option.some c =>
            // One read of the byte: `c` is affine.
            let cv : I64 := U8.to_i64 c in
            let d : I64 := cv - 48 in
            // A leading '-' is byte 45; comparing the DIGIT would read a
            // leading '3' as a sign (measured: "33188" parsed as -3188).
            if I64.beq i 0 && I64.beq cv 45 && I64.gt n 1
            then Text.parse_digits s (i + 1) n (0 - 1) 0
            else if I64.lt d 0 || I64.gt d 9
            then Result.err ("not a number: " ++ s)
            else Text.parse_digits s (i + 1) n sign (acc * 10 + d),
        Option.none => Result.err ("not a number: " ++ s),
    }

/// Split on one byte value (NUL for the floor's list-of-names encoding),
/// dropping empty fields so a trailing separator yields no phantom entry.
pub def Text.split_byte (s : String) (sep : U8) : List String :=
    Text.split_byte_go s sep 0 0 (String.length s) List.empty

#[terminating]
def Text.split_byte_go (s : String) (sep : U8) (i : I64) (start : I64) (n : I64) (acc : List String) : List String :=
    if I64.lt i n
    then
        if Text.is_byte (String.get s i) sep
        then Text.split_byte_go s sep (i + 1) (i + 1) n (Text.push s start i acc)
        else Text.split_byte_go s sep (i + 1) start n acc
    else List.reverse (Text.push s start n acc)

def Text.is_byte (b : Option U8) (want : U8) : Bool :=
    match b {
        Option.some c => U8.beq c want,
        Option.none => false,
    }

/// Ascending byte order. Stable merge sort, O(n log n): directory listings
/// are not always small (`/tmp` runs to tens of thousands of entries), and
/// insertion sort there was quadratic. It keeps the floor on `init` alone
/// (`List.sort_by` lives in `std`). Sorting HERE rather than in either
/// backend is what makes a compiled binary and the interpreter agree:
/// readdir order is filesystem-dependent.
pub def Text.sort (xs : List String) : List String :=
    Text.sort_go xs

#[partial]
def Text.sort_go (xs : List String) : List String :=
    match xs {
        List.empty => List.empty,
        List.cons x rest =>
            match rest {
                List.empty => List.cons x List.empty,
                List.cons y rest2 =>
                    match Text.split_halves x y rest2 {
                        Pair.pair left right => Text.merge (Text.sort_go left) (Text.sort_go right),
                    },
            },
    }

/// Alternate elements onto two accumulators, then reverse each into source
/// order: no length pass, and every element is consumed exactly once.
def Text.split_halves (x : String) (y : String) (rest : List String) : Pair (List String) (List String) :=
    Text.split_halves_go rest (List.cons y List.empty) (List.cons x List.empty)

#[partial]
def Text.split_halves_go (rest : List String) (right : List String) (left : List String) : Pair (List String) (List String) :=
    match rest {
        List.empty => Pair.pair (List.reverse left) (List.reverse right),
        List.cons a rest1 =>
            match rest1 {
                List.empty => Pair.pair (List.reverse (List.cons a left)) (List.reverse right),
                List.cons b rest2 => Text.split_halves_go rest2 (List.cons b right) (List.cons a left),
            },
    }

/// Merge two sorted lists. A tie takes the LEFT element first, so equal
/// strings keep their relative order (the sort stays stable).
#[partial]
def Text.merge (left : List String) (right : List String) : List String :=
    match left {
        List.empty => right,
        List.cons x xs =>
            match right {
                List.empty => List.cons x xs,
                List.cons y ys =>
                    if String.lt y x
                    then List.cons y (Text.merge (List.cons x xs) ys)
                    else List.cons x (Text.merge xs (List.cons y ys)),
            },
    }
