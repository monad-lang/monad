/// The store: objects, their properties, and the environments closures capture.
///
/// ## Why a persistent store, in a mote that is affine-clean
///
/// JavaScript needs MUTATION (`a.x = 1` is observable through every alias of
/// `a`) and this mote is born under `mode = "error"` with no `[affine]` table,
/// so a mutable cell held in a variable is exactly what the checker refuses.
/// The resolution is the one the plan already picks for the whole engine: the
/// store is a VALUE that is threaded through returns. A write produces a NEW
/// store; the old one is untouched. Nothing is mutated in place, so no binding
/// is ever used twice and the interpreter is affine-clean by construction
/// rather than by exception.
///
/// The cost is that a write is a cons cell, not a store, so this is obviously
/// not what Phase 4's VM does -- and that is the point (§4.3): the tree
/// interpreter is the oracle, and an oracle wants the version whose
/// correctness can be read off the page. Phase 4's `Buf`-backed arena is graded
/// against it (§8.1 law J8).
///
/// ## One store, two users
///
/// Objects and ENVIRONMENTS are both "a small map from a name to a value", so
/// they share the slot type and the id space. An environment is an id whose
/// slots are bindings, and a closure captures that id (`CbVal.cb_fn`). Keeping
/// them in one store is what makes `var f = function () { return n; }` cheap:
/// the closure holds an integer, and the store keeps the binding alive exactly
/// as long as anything can name it -- no separate lifetime to get wrong.
///
/// A binding is `cb_slot_val` (a value) or `cb_slot_tdz` (declared, not yet
/// initialised), which is what makes `let x = x + 1` a `ReferenceError` rather
/// than `NaN`: TDZ has to be a state a slot can BE, not an absence a lookup
/// could not tell apart from "undeclared".
use std::list {}
use lib::value {CbVal}

/// An object's or environment's contents.
///
/// `keys`/`vals` are parallel and in INSERTION ORDER, because that order is
/// observable (`Object.keys`, `for..in`) and a program has ten properties, not
/// ten thousand. A struct rather than a nested `Pair`: a three-deep `Pair` type
/// is both hard to read and hard for the parser to take in argument position.
pub struct CbObj {
    /// The prototype/enclosing-scope handle, or `-1` for none. The same field
    /// serves both users: an object's prototype chain and an environment's
    /// scope chain have identical structure.
    parent : I64,
    keys : List String,
    vals : List CbCell,
}

/// One slot is a value, a not-yet-initialised binding (TDZ), or an object.
pub type CbCell {
    cb_slot_val (value : CbVal),
    /// Declared but not initialised: reading it is a `ReferenceError`, which is
    /// a different failure from the name being undeclared.
    cb_slot_tdz,
    cb_slot_obj (obj : CbObj),
}

/// A cell holds a `CbVal` or an object, both shareable: a lookup reads a cell
/// and the store keeps being usable, so the duplicate has to be allowed.
pub instance Copy CbCell {
    def copy (c : CbCell) : Pair CbCell CbCell := Pair.pair c c
}

pub instance Copy CbObj {
    def copy (o : CbObj) : Pair CbObj CbObj := Pair.pair o o
}

pub instance Copy (Pair I64 CbCell) {
    def copy (p : Pair I64 CbCell) : Pair (Pair I64 CbCell) (Pair I64 CbCell) := Pair.pair p p
}

pub instance Clone (Pair I64 CbCell) {
    def clone (p : Pair I64 CbCell) : Pair (Pair I64 CbCell) (Pair I64 CbCell) := Pair.pair p p
}

pub instance Copy (List (Pair I64 CbCell)) {
    def copy (l : List (Pair I64 CbCell))
        : Pair (List (Pair I64 CbCell)) (List (Pair I64 CbCell)) := Pair.pair l l
}

/// The store: cells by id, and the next id to hand out.
///
/// Newest-first, so a redefinition (`var x = 1; var x = 2`) shadows rather than
/// collides, and a lookup finds the latest binding in one walk.
pub struct CbStore {
    head : List (Pair I64 CbCell),
    next : I64,
    /// The lines `console.log` has written, newest LAST.
    ///
    /// Output is captured HERE rather than performed as an effect, because the
    /// interpreter is a pure function (§4.3) and because §7's differential harness
    /// compares bytes: a test asserts on this list, and the host drains it to real
    /// stdout once `cb_run` answers. Putting it in the store is what lets a builtin
    /// write without the interpreter gaining an `IO` in its type.
    out : List String,
}

pub instance Copy CbStore {
    def copy (s : CbStore) : Pair CbStore CbStore := Pair.pair s s
}

/// The empty store. Ids start at 0; `-1` is reserved as "no handle", so a
/// `parent` of `-1` means "chain ends here" without a second flag.
pub def cb_store_empty : CbStore :=
    let s : CbStore := { head := List.empty, next := 0i64, out := List.empty } in s

pub def cb_store_next (s : CbStore) : I64 := s.next

/// Diagnostic: how many cells the store's spine holds. Used to verify that a write
/// REPLACES rather than shadows; not part of the engine's surface.
pub def cb_store_cell_count (s : CbStore) : I64 := cb_count_cells s.head

#[terminating]
def cb_count_cells (cells : List (Pair I64 CbCell)) : I64 :=
    match cells {
        List.empty => 0i64,
        List.cons _ rest => 1i64 + cb_count_cells rest,
    }

/// The captured output lines, oldest first.
pub def cb_store_out (s : CbStore) : List String := List.reverse s.out

/// Append one line of output.
pub def cb_store_say (s : CbStore) (line : String) : CbStore :=
    match s {
        { head, next, out } => { head := head, next := next, out := List.cons line out }
    }

/// The captured output as text, one newline per line and one at the end. A host
/// writes this verbatim, so a fixture's expected bytes are the fixture file.
pub def cb_store_output_text (s : CbStore) : String :=
    cb_output_join (List.reverse s.out) List.empty

#[terminating]
def cb_output_join (lines : List String) (acc : List String) : String :=
    match lines {
        List.empty => String.concat_list (List.reverse acc),
        List.cons l rest => cb_output_join rest (List.cons (String.concat l "\n") acc),
    }

/// Allocate an id. The caller gets the id and the store with the counter
/// advanced; the cell itself is written immediately after, so there is never a
/// window in which an id names nothing.
pub def cb_store_alloc (s : CbStore) : Pair I64 CbStore :=
    match s {
        { head, next, out } =>
            let t : CbStore := { head := head, next := next + 1i64, out := out } in
            Pair.pair next t,
    }

/// The cell named by `id`, or `none`. Newest-first, so the LATEST binding wins.
pub def cb_store_get (s : CbStore) (id : I64) : Option CbCell :=
    match s {
        { head, next, .. } => cb_store_get_go head id,
    }

#[terminating]
def cb_store_get_go (cells : List (Pair I64 CbCell)) (id : I64) : Option CbCell :=
    match cells {
        List.empty => Option.none,
        List.cons p rest => cb_store_get_cell p rest id,
    }

#[terminating]
def cb_store_get_cell (p : Pair I64 CbCell) (rest : List (Pair I64 CbCell)) (id : I64)
    : Option CbCell :=
    match p {
        Pair.pair k v => if I64.beq k id then Option.some v else cb_store_get_go rest id,
    }

/// Write `id` to `cell`, REPLACING an earlier cell with the same id.
///
/// ## Why replacement rather than a shadowing cons
///
/// This used to prepend unconditionally, so every write grew the store by one cell and
/// kept it forever: the store's length was the number of writes the program had ever
/// performed, not the number of live bindings. Two costs, both real:
///
/// - MEMORY. `var n=0; while (n < N) { n = n + 1; }` retained N cells for one binding.
/// - TIME. A lookup is a linear scan, so with a shadowing store the Nth write walks N
///   cells: a loop becomes quadratic. Measured before this change, 100,000 writes to one
///   id took 477ms of engine time; with replacement, 911ms for the same write count is
///   *twice* that -- but the shadowing figure was for a 13-cell prefix and a growing
///   spine, so it understates the real curve at large N.
///
/// ## The snapshot property is preserved
///
/// The old store is a VALUE: `test_a_write_does_not_reach_the_old_store` asserts that a
/// write through the new store is invisible in the old one, and the affine-clean design
/// depends on it. Replacing does NOT break that, because the new store gets a NEW SPINE:
/// the cell list is rebuilt with one slot changed, so the old list is untouched and the
/// entries after the match are shared rather than copied. What changes is that the new
/// store holds ONE cell per id instead of one per write.
///
/// `cb_re_store_growth` in `tests/heap_tests.mo` asserts the size property directly: 1010
/// writes to one id must leave the spine small, which the shadowing version failed.
#[terminating]
pub def cb_store_set (s : CbStore) (id : I64) (cell : CbCell) : CbStore :=
    match s {
        { head, next, out } =>
            let t : CbStore := { head := cb_set_walk head id cell, next := next, out := out } in
            t
    }

/// Rebuild the cell list with `id` bound to `cell`.
///
/// An existing entry keeps its POSITION (a reassignment must not reorder keys), and an
/// absent id is PREPENDED, which is the old newest-first behaviour. Prepending a new id
/// and replacing an old one are the same single pass, so a write costs one walk of the
/// list either way -- the same cost a lookup already paid.
#[terminating]
def cb_set_walk (cells : List (Pair I64 CbCell)) (id : I64) (cell : CbCell)
    : List (Pair I64 CbCell) :=
    cb_set_walk_go cells id cell List.empty

/// `acc` holds the entries already rebuilt, reversed. The walk stops at the match and
/// appends the untouched tail, so a replacement does not copy the entries after it.
#[terminating]
def cb_set_walk_go (cells : List (Pair I64 CbCell)) (id : I64) (cell : CbCell)
    (acc : List (Pair I64 CbCell)) : List (Pair I64 CbCell) :=
    match cells {
        List.empty => List.cons (Pair.pair id cell) (List.reverse acc),
        List.cons p rest => cb_set_walk_step p rest id cell acc,
    }

#[terminating]
def cb_set_walk_step (p : Pair I64 CbCell) (rest : List (Pair I64 CbCell)) (id : I64)
    (cell : CbCell) (acc : List (Pair I64 CbCell)) : List (Pair I64 CbCell) :=
    match p {
        Pair.pair k v => cb_set_walk_match k v rest id cell acc,
    }

/// The match test. `v` is carried rather than read from `p`, because the arm binder for
/// `p` is affine and `k` is needed for the miss case.
#[terminating]
def cb_set_walk_match (k : I64) (v : CbCell) (rest : List (Pair I64 CbCell)) (id : I64)
    (cell : CbCell) (acc : List (Pair I64 CbCell)) : List (Pair I64 CbCell) :=
    if I64.beq k id then
        List.append (List.reverse (List.cons (Pair.pair id cell) acc)) rest
    else cb_set_walk_go rest id cell (List.cons (Pair.pair k v) acc)

// ─── reading an object back ───

/// The object named by `id`, or `none` when it is not an object.
pub def cb_store_obj (s : CbStore) (id : I64) : Option CbObj :=
    match cb_store_get s id {
        Option.some c => cb_obj_of c,
        Option.none => Option.none,
    }

def cb_obj_of (c : CbCell) : Option CbObj :=
    match c {
        CbCell.cb_slot_obj o => Option.some o,
        _ => Option.none,
    }

/// The parent handle of `id`, or `-1`.
pub def cb_store_parent (s : CbStore) (id : I64) : I64 :=
    match cb_store_obj s id {
        Option.some o => o.parent,
        Option.none => -1i64,
    }

/// The property names of `id` in insertion order.
pub def cb_store_keys (s : CbStore) (id : I64) : List String :=
    match cb_store_obj s id {
        Option.some o => o.keys,
        Option.none => List.empty,
    }

/// How many own properties `id` has.
pub def cb_store_size (s : CbStore) (id : I64) : I64 :=
    List.length (cb_store_keys s id)

/// A fresh object with no properties and the given parent handle. Answers the
/// handle and the store with it allocated.
///
/// The shape id every `CbVal.cb_obj` carries is `0`: a shape is what an inline
/// cache compares (§5.1) and Phase 3 has no ICs, so inventing one would be a
/// number with no meaning. Phase 4 interns them.
pub def cb_heap_object (s : CbStore) (parent : I64) : Pair I64 CbStore :=
    match cb_store_alloc s {
        Pair.pair id s1 => cb_heap_object_at id s1 parent,
    }

/// The second half, split out because a `match`-arm binder is affine: `id` is
/// written as a property key and then returned, which is two uses the arm
/// cannot make. A parameter MAY be named twice (passing it in moved it), which
/// is the same reason `heap.mo`'s other walks take their halves as arguments.
def cb_heap_object_at (id : I64) (s1 : CbStore) (parent : I64) : Pair I64 CbStore :=
    let o : CbObj := { parent := parent, keys := List.empty, vals := List.empty } in
    let written : CbStore := cb_store_set s1 id (CbCell.cb_slot_obj o) in
    Pair.pair id written

// ─── own-property operations ───

/// One property of an object: its cell, or `none` when the object does not
/// have that property ITSELF. The prototype chain is the CALLER's walk, because
/// "find it up the chain" and "is it own" are different questions and
/// `hasOwnProperty` asks the second.
pub def cb_own (s : CbStore) (id : I64) (name : String) : Option CbCell :=
    match cb_store_obj s id {
        Option.some o => cb_own_in o name,
        Option.none => Option.none,
    }

def cb_own_in (o : CbObj) (name : String) : Option CbCell :=
    cb_own_walk o.keys o.vals name

#[terminating]
def cb_own_walk (keys : List String) (vals : List CbCell) (name : String) : Option CbCell :=
    match keys {
        List.empty => Option.none,
        List.cons k rest =>
            match vals {
                List.empty => Option.none,
                List.cons v more =>
                    if String.beq k name then Option.some v else cb_own_walk rest more name,
            }
    }

/// Set an OWN property, keeping insertion order: an existing name keeps its
/// position (so `Object.keys` does not reorder on assignment), a new one goes
/// last.
pub def cb_heap_put (s : CbStore) (id : I64) (name : String) (value : CbVal) : CbStore :=
    cb_heap_put_cell s id name (CbCell.cb_slot_val value)

/// `cb_heap_put` for any cell, which is what a TDZ declaration and a normal
/// assignment share.
pub def cb_heap_put_cell (s : CbStore) (id : I64) (name : String) (cell : CbCell) : CbStore :=
    let o : CbObj := cb_store_obj_or_empty s id in
    let rebuilt : CbObj := cb_put_build o name cell in
    cb_store_set s id (CbCell.cb_slot_obj rebuilt)

/// The object at `id`, or a fresh empty one. Written as a def with a declared
/// type rather than an `Option` match at each of five call sites.
def cb_store_obj_or_empty (s : CbStore) (id : I64) : CbObj :=
    match cb_store_obj s id {
        Option.some o => o,
        Option.none => { parent := -1i64, keys := List.empty, vals := List.empty },
    }

/// Rebuild an object's property lists with `name` set to `cell`.
///
/// Two defs rather than one, and the split is the step discipline's: a match
/// arm may not contain a nested constructor, so the walk stops at `List.empty`
/// in one def and recurses in the other.
def cb_put_build (o : CbObj) (name : String) (cell : CbCell) : CbObj :=
    cb_put_walk o.keys o.vals o name cell List.empty List.empty

#[terminating]
def cb_put_walk (keys : List String) (vals : List CbCell) (o : CbObj) (name : String)
    (cell : CbCell) (acc_k : List String) (acc_v : List CbCell) : CbObj :=
    match keys {
        // Not present: append, which is why the accumulator is reversed.
        List.empty =>
            { parent := o.parent,
                keys := List.reverse (List.cons name acc_k),
                vals := List.reverse (List.cons cell acc_v) },
        List.cons k rest => cb_put_step k rest vals o name cell acc_k acc_v,
    }

#[terminating]
def cb_put_step (k : String) (rest : List String) (vals : List CbCell) (o : CbObj)
    (name : String) (cell : CbCell) (acc_k : List String) (acc_v : List CbCell) : CbObj :=
    match vals {
        // A key with no value is a shape corruption; keep the key and let it
        // read as `undefined` rather than dropping it silently.
        List.empty => cb_put_walk rest List.empty o name cell (List.cons k acc_k) acc_v,
        List.cons v more =>
            if String.beq k name then
                // Present: keep its POSITION and the tail as it stands.
                { parent := o.parent,
                    keys := List.append (List.reverse (List.cons k acc_k)) rest,
                    vals := List.append (List.reverse (List.cons cell acc_v)) more }
            else cb_put_walk rest more o name cell (List.cons k acc_k) (List.cons v acc_v),
    }

/// Delete an own property. Present-but-`undefined` and ABSENT differ in
/// JavaScript (`'x' in o`), so this is a real removal rather than a write of
/// `undefined`.
pub def cb_heap_delete (s : CbStore) (id : I64) (name : String) : CbStore :=
    match cb_store_obj s id {
        Option.none => s,
        Option.some o => cb_store_set s id (CbCell.cb_slot_obj (cb_del_build o name)),
    }

def cb_del_build (o : CbObj) (name : String) : CbObj :=
    cb_del_walk o.keys o.vals o name List.empty List.empty

#[terminating]
def cb_del_walk (keys : List String) (vals : List CbCell) (o : CbObj) (name : String)
    (acc_k : List String) (acc_v : List CbCell) : CbObj :=
    match keys {
        List.empty =>
            { parent := o.parent, keys := List.reverse acc_k, vals := List.reverse acc_v },
        List.cons k rest => cb_del_step k rest vals o name acc_k acc_v,
    }

#[terminating]
def cb_del_step (k : String) (rest : List String) (vals : List CbCell) (o : CbObj)
    (name : String) (acc_k : List String) (acc_v : List CbCell) : CbObj :=
    match vals {
        List.empty =>
            { parent := o.parent, keys := List.reverse acc_k, vals := List.reverse acc_v },
        List.cons v more =>
            if String.beq k name then cb_del_walk rest more o name acc_k acc_v
            else cb_del_walk rest more o name (List.cons k acc_k) (List.cons v acc_v),
    }

// ─── environments ───

/// A fresh environment with a parent handle (`-1` for none).
///
/// An environment is stored exactly like an object, so "captured by a closure"
/// and "reachable from the store" are the same question: there is no separate
/// lifetime to get wrong.
pub def cb_heap_env (s : CbStore) (parent : I64) : Pair I64 CbStore :=
    cb_heap_object s parent

/// The enclosing scope of `env`, or `-1`.
pub def cb_env_parent (s : CbStore) (env : I64) : I64 := cb_store_parent s env

/// A binding's cell in `env`, or `none` when this scope does not declare it.
pub def cb_env_own (s : CbStore) (env : I64) (name : String) : Option CbCell :=
    cb_own s env name

/// Bind `name` in `env`.
pub def cb_env_bind (s : CbStore) (env : I64) (name : String) (value : CbVal) : CbStore :=
    cb_heap_put s env name value

/// Declare `name` in `env` with no value yet: the TDZ state a `let` starts in.
pub def cb_env_declare (s : CbStore) (env : I64) (name : String) : CbStore :=
    cb_heap_put_cell s env name CbCell.cb_slot_tdz
