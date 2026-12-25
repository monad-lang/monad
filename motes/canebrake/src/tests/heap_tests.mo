use canebrake::heap {
    CbStore, CbCell, CbObj, cb_store_empty, cb_store_next, cb_store_get, cb_store_set,
    cb_heap_object, cb_store_obj, cb_store_parent, cb_store_keys, cb_store_size,
    cb_own, cb_heap_put, cb_heap_put_cell, cb_heap_delete, cb_heap_env,
    cb_env_parent, cb_env_own, cb_env_bind, cb_env_declare, cb_store_cell_count,
}
use canebrake::value {CbVal, cb_number_of_i64, cb_object}

// ─── the house rule these tests are written to ───
//
// A `match`-arm BINDER is affine even when its type has a `Copy` instance: the
// checker reports "`id` is used 2 times but is affine" for an `I64` arm binder,
// and a `Copy I64` instance does not help. A PARAMETER is not affine in that
// way -- passing a value in moves it, so the callee may name it as often as it
// likes. So every test below delegates its arm binders to an `..._at` def
// taking them as parameters. This is `heap.mo`'s `cb_heap_object_at` for the
// same reason, and it is the discipline the interpreter is written to.

/// A store with one object in it, and the handle.
def one_object : Pair I64 CbStore := cb_heap_object cb_store_empty -1i64

/// A store with one environment in it, and the handle.
def one_env : Pair I64 CbStore := cb_heap_env cb_store_empty -1i64

// ─── allocation ───

#[test]
def test_an_object_allocates_with_a_fresh_id : Bool :=
    match one_object {
        Pair.pair id _ => I64.beq id 0i64,
    }

#[test]
def test_the_counter_advances : Bool :=
    match one_object {
        Pair.pair _ s => I64.beq (cb_store_next s) 1i64,
    }

/// A second object gets a DIFFERENT id: the whole point of a handle.
#[test]
def test_two_objects_get_two_ids : Bool :=
    match one_object {
        Pair.pair id s => second_is_one id s,
    }

def second_is_one (first : I64) (s : CbStore) : Bool :=
    match cb_heap_object s -1i64 {
        Pair.pair second _ => Bool.and (I64.beq first 0i64) (I64.beq second 1i64),
    }

#[test]
def test_a_fresh_object_has_no_properties : Bool :=
    match one_object {
        Pair.pair id s => I64.beq (cb_store_size s id) 0i64,
    }

/// The store is EMPTY of a name it never had.
#[test]
def test_an_unset_property_is_absent : Bool :=
    match one_object {
        Pair.pair id s => absent s id "nope",
    }

// ─── properties ───

#[test]
def test_put_then_get : Bool :=
    match one_object {
        Pair.pair id s => put_then_get_at id s,
    }

def put_then_get_at (id : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_heap_put s id "x" (cb_number_of_i64 42i64) in
    has_number s1 id "x" 42i64

/// Insertion order is observable (`Object.keys`), so a new property goes last.
#[test]
def test_keys_keep_insertion_order : Bool :=
    match one_object {
        Pair.pair id s => keys_order_at id s,
    }

def keys_order_at (id : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_heap_put s id "a" CbVal.cb_null in
    let s2 : CbStore := cb_heap_put s1 id "b" CbVal.cb_null in
    let s3 : CbStore := cb_heap_put s2 id "c" CbVal.cb_null in
    String.beq (String.concat_list (cb_store_keys s3 id)) "abc"

/// Re-assigning `a` after `b` existed must NOT move `a` to the end.
#[test]
def test_a_reassignment_keeps_position : Bool :=
    match one_object {
        Pair.pair id s => reassign_at id s,
    }

def reassign_at (id : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_heap_put s id "a" CbVal.cb_null in
    let s2 : CbStore := cb_heap_put s1 id "b" CbVal.cb_null in
    let s3 : CbStore := cb_heap_put s2 id "a" (cb_number_of_i64 1i64) in
    String.beq (String.concat_list (cb_store_keys s3 id)) "ab"

/// The old store is a SNAPSHOT: a write through the new one is invisible in
/// it. This is the property that makes the whole design affine-clean.
#[test]
def test_a_write_does_not_reach_the_old_store : Bool :=
    match one_object {
        Pair.pair id s => snapshot_at id s,
    }

def snapshot_at (id : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_heap_put s id "x" CbVal.cb_null in
    Bool.and (absent s id "x") (Bool.not (absent s1 id "x"))

/// Aliasing: two VALUES naming the same handle see one write, which is what a
/// mutable-object language requires and a store-threaded design has to deliver.
#[test]
def test_two_handles_see_one_write : Bool :=
    match one_object {
        Pair.pair id s => alias_at id s,
    }

def alias_at (id : I64) (s : CbStore) : Bool :=
    let alias : CbVal := cb_object id 0i64 in
    let s1 : CbStore := cb_heap_put s id "shared" (cb_number_of_i64 7i64) in
    match CbVal.as_object alias {
        Option.some p => alias_reads p s1,
        Option.none => false,
    }

def alias_reads (p : Pair I64 I64) (s : CbStore) : Bool :=
    match p {
        Pair.pair id _ => has_number s id "shared" 7i64,
    }

#[test]
def test_delete_removes_the_name : Bool :=
    match one_object {
        Pair.pair id s => delete_at id s,
    }

def delete_at (id : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_heap_put s id "x" CbVal.cb_null in
    let s2 : CbStore := cb_heap_delete s1 id "x" in
    Bool.and (Bool.not (absent s1 id "x")) (absent s2 id "x")

/// An object's parent is its prototype.
#[test]
def test_an_object_keeps_its_prototype : Bool :=
    match cb_heap_object cb_store_empty -1i64 {
        Pair.pair proto s => prototype_at proto s,
    }

def prototype_at (proto : I64) (s : CbStore) : Bool :=
    match cb_heap_object s proto {
        Pair.pair obj s1 => I64.beq (cb_store_parent s1 obj) proto,
    }

/// A non-object id has no parent and no keys, rather than crashing: a program
/// can `Object.keys(1)`.
#[test]
def test_a_value_id_is_not_an_object : Bool :=
    match one_env {
        Pair.pair env s => non_object_at env s,
    }

def non_object_at (env : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_env_bind s env "x" CbVal.cb_null in
    Bool.and (I64.beq (cb_store_parent s1 999i64) -1i64)
        (I64.beq (cb_store_size s1 999i64) 0i64)

// ─── environments: the TDZ distinction ───

/// A TDZ declaration is PRESENT but holds no value: `cb_own` finds it and the
/// cell says so, which is how a read can throw the right error.
#[test]
def test_a_declared_binding_is_present_but_empty : Bool :=
    match one_env {
        Pair.pair env s => declare_at env s,
    }

def declare_at (env : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_env_declare s env "x" in
    match cb_env_own s1 env "x" {
        Option.some c => is_tdz c,
        Option.none => false,
    }

#[test]
def test_a_bound_binding_has_its_value : Bool :=
    match one_env {
        Pair.pair env s => bind_at env s,
    }

def bind_at (env : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_env_declare s env "x" in
    let s2 : CbStore := cb_env_bind s1 env "x" (cb_number_of_i64 5i64) in
    has_number s2 env "x" 5i64

/// An environment's parent is the enclosing scope handle.
#[test]
def test_an_environment_keeps_its_parent : Bool :=
    match one_env {
        Pair.pair outer s => parent_at outer s,
    }

def parent_at (outer : I64) (s : CbStore) : Bool :=
    match cb_heap_env s outer {
        Pair.pair inner s1 => I64.beq (cb_env_parent s1 inner) outer,
    }

/// Two environments do not share bindings, which is what makes a nested scope
/// a scope rather than a flat namespace.
#[test]
def test_a_child_scope_shadows_its_parent : Bool :=
    match one_env {
        Pair.pair outer s => shadow_at outer s,
    }

def shadow_at (outer : I64) (s : CbStore) : Bool :=
    match cb_heap_env s outer {
        Pair.pair inner s1 => shadow_bind outer inner s1,
    }

def shadow_bind (outer : I64) (inner : I64) (s : CbStore) : Bool :=
    let s1 : CbStore := cb_env_bind s outer "x" (cb_number_of_i64 1i64) in
    let s2 : CbStore := cb_env_bind s1 inner "x" (cb_number_of_i64 2i64) in
    Bool.and (has_number s2 inner "x" 2i64) (has_number s2 outer "x" 1i64)

// ─── the assertion vocabulary ───

def absent (s : CbStore) (id : I64) (name : String) : Bool :=
    match cb_own s id name {
        Option.some _ => false,
        Option.none => true,
    }

def has_number (s : CbStore) (id : I64) (name : String) (n : I64) : Bool :=
    match cb_own s id name {
        Option.some c => cell_is_number c n,
        Option.none => false,
    }

def cell_is_number (c : CbCell) (n : I64) : Bool :=
    match c {
        CbCell.cb_slot_val v => val_is_number v n,
        _ => false,
    }

def val_is_number (v : CbVal) (n : I64) : Bool :=
    match CbVal.as_number v {
        Option.some m => F64.beq m (I64.to_f64 n),
        Option.none => false,
    }

def is_tdz (c : CbCell) : Bool :=
    match c {
        CbCell.cb_slot_tdz => true,
        _ => false,
    }

// ─── a write must not grow the store ───

/// A repeated write to ONE id must not grow the store.
///
/// This is the property that makes a long-running script possible at all. The store used
/// to shadow: every write consed a new cell and kept every earlier one, so a binding
/// assigned in a loop retained one cell per iteration and every lookup walked the whole
/// history. `cb_store_set` now REPLACES, and this is the assertion that it still does --
/// it fails against the shadowing version, which is how it was checked. The cells live
/// in `lib::idmap`'s tree, which guarantees one node per key structurally; the test
/// stays as the regression guard against a write path that ever reintroduces shadowing.
#[test]
def test_a_repeated_write_does_not_grow_the_store : Bool :=
    match cb_heap_object cb_store_empty (-1i64) {
        Pair.pair id s0 =>
            let start : Pair I64 CbStore := Pair.pair id s0 in
            let after : Pair I64 CbStore := cb_rewrite start 1010i64 0i64 in
            cb_store_stays_small after,
    }

/// Rewrite one id `n` times. The id and the store travel as a `Pair` because a def's
/// parameters are affine and the id would otherwise be a second use of an arm binder.
#[terminating]
def cb_rewrite (state : Pair I64 CbStore) (n : I64) (i : I64) : Pair I64 CbStore :=
    if I64.lt i n then cb_rewrite (cb_rewrite_once state i) n (i + 1i64) else state

/// One write, re-pairing the id. Split out so `id` is a PARAMETER (which may be named
/// twice) rather than an arm binder (which may not).
def cb_rewrite_once (state : Pair I64 CbStore) (i : I64) : Pair I64 CbStore :=
    match state {
        Pair.pair id s => cb_write_and_keep id s i,
    }

def cb_write_and_keep (id : I64) (s : CbStore) (i : I64) : Pair I64 CbStore :=
    Pair.pair id (cb_heap_put s id "x" (cb_number_of_i64 i))

/// After 1010 writes to one id the store holds the one object cell, so "small" is
/// generous at 10. Under the old shadowing write this was 1011.
def cb_store_stays_small (state : Pair I64 CbStore) : Bool :=
    match state {
        Pair.pair _ s => I64.lt (cb_store_cell_count s) 10i64,
    }
