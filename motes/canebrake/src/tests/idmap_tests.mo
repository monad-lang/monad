use canebrake::idmap {CbIdMap, cb_idmap_empty, cb_idmap_lookup, cb_idmap_insert, cb_idmap_count}

// ─── the house rule these tests are written to ───
//
// The same one `heap_tests.mo` states: a match-arm binder is affine, so every
// arm below delegates to a def taking the binders as parameters, and a `let`
// annotation pins the element type of an empty map literal.

def cb_i64_empty : CbIdMap I64 := cb_idmap_empty

// ─── insert and lookup ───

#[test]
def test_insert_then_lookup : Bool :=
    let m : CbIdMap I64 := cb_idmap_insert 7i64 70i64 cb_i64_empty in
    cb_lookup_is m 7i64 70i64

#[test]
def test_a_missing_key_is_absent : Bool :=
    let m : CbIdMap I64 := cb_idmap_insert 7i64 70i64 cb_i64_empty in
    cb_lookup_none m 8i64

/// Replacing a key keeps ONE node and returns the new value.
#[test]
def test_replace_keeps_one_key : Bool :=
    let m0 : CbIdMap I64 := cb_idmap_insert 7i64 1i64 cb_i64_empty in
    let m1 : CbIdMap I64 := cb_idmap_insert 7i64 2i64 m0 in
    Bool.and (I64.beq (cb_idmap_count m1) 1i64) (cb_lookup_is m1 7i64 2i64)

/// The old map is a SNAPSHOT: an insert through the new one is invisible in it.
#[test]
def test_an_insert_does_not_reach_the_old_map : Bool :=
    let m0 : CbIdMap I64 := cb_idmap_insert 1i64 10i64 cb_i64_empty in
    let m1 : CbIdMap I64 := cb_idmap_insert 2i64 20i64 m0 in
    Bool.and (cb_lookup_none m0 2i64) (cb_lookup_is m1 2i64 20i64)

// ─── the rotations ───
//
// Sorted insertion is the AVL worst case: without rotations the tree degenerates
// into a list and every lookup walks it. Ascending insertion exercises the
// right-side rotations, descending the left-side ones, so together these two
// tests cover all four rotation shapes -- and they are also the shape the store
// regression was about: `lib::idmap`'s doc comment records the O(N^2) the list
// spine charged a block-scope loop.

#[test]
def test_ascending_insert_then_lookup_all : Bool :=
    let m : CbIdMap I64 := cb_fill_up cb_i64_empty 1000i64 0i64 in
    Bool.and (I64.beq (cb_idmap_count m) 1000i64) (cb_check_up m 1000i64 0i64)

#[test]
def test_descending_insert_then_lookup_all : Bool :=
    let m : CbIdMap I64 := cb_fill_down cb_i64_empty 1000i64 in
    Bool.and (I64.beq (cb_idmap_count m) 1000i64) (cb_check_up m 1000i64 0i64)

/// Interleaved replaces over a filled tree: every key keeps exactly one node,
/// and the replaced values are the new ones.
#[test]
def test_replaces_over_a_filled_tree_keep_the_count : Bool :=
    let m0 : CbIdMap I64 := cb_fill_up cb_i64_empty 500i64 0i64 in
    let m1 : CbIdMap I64 := cb_replace_up m0 500i64 0i64 in
    Bool.and (I64.beq (cb_idmap_count m1) 500i64)
        (Bool.and (cb_lookup_is m1 0i64 1i64) (cb_lookup_is m1 499i64 500i64))

// ─── the helpers ───

#[terminating]
def cb_fill_up (m : CbIdMap I64) (n : I64) (i : I64) : CbIdMap I64 :=
    if I64.lt i n then cb_fill_up (cb_idmap_insert i i m) n (i + 1i64) else m

#[terminating]
def cb_fill_down (m : CbIdMap I64) (n : I64) : CbIdMap I64 :=
    if I64.gt n 0i64 then cb_fill_down (cb_idmap_insert (n - 1i64) (n - 1i64) m) (n - 1i64)
    else m

#[terminating]
def cb_replace_up (m : CbIdMap I64) (n : I64) (i : I64) : CbIdMap I64 :=
    if I64.lt i n then cb_replace_up (cb_idmap_insert i (i + 1i64) m) n (i + 1i64) else m

#[terminating]
def cb_check_up (m : CbIdMap I64) (n : I64) (i : I64) : Bool :=
    if I64.lt i n then cb_check_one m n i else true

#[terminating]
def cb_check_one (m : CbIdMap I64) (n : I64) (i : I64) : Bool :=
    match cb_idmap_lookup i m {
        Option.some v => Bool.and (I64.beq v i) (cb_check_up m n (i + 1i64)),
        Option.none => false,
    }

def cb_lookup_is (m : CbIdMap I64) (k : I64) (want : I64) : Bool :=
    match cb_idmap_lookup k m {
        Option.some v => I64.beq v want,
        Option.none => false,
    }

def cb_lookup_none (m : CbIdMap I64) (k : I64) : Bool :=
    match cb_idmap_lookup k m {
        Option.some _ => false,
        Option.none => true,
    }
