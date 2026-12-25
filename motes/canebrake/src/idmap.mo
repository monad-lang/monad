/// An I64-keyed persistent map: the store's cell spine.
///
/// ## Why this exists
///
/// `heap.mo`'s store used to keep its cells in a newest-first association
/// list. A write walked the list and rebuilt it, and writing a FRESH id walked
/// the WHOLE list rebuilding every entry -- so a loop whose body opens a block
/// scope (every iteration allocates one environment cell) copied an
/// i-entry spine on iteration i: O(N^2) boxes for N iterations. MEASURED
/// (2026-12-24, `while (n < 10000) { n = n + 1; }`): 2.8 GB peak RSS and an
/// OOM kill, where the same loop without braces -- which allocates no cell --
/// peaked at 54 MB. The gate's fuel test failed intermittently for exactly
/// this reason, and any real Test262 loop over a block body would have.
///
/// The fix is a balanced tree keyed by the id: lookup, insert and replace are
/// all O(log n) with path copying, so a write costs a root-to-leaf path, not
/// a spine. Ids are allocated monotonically and never reused, so keys are
/// unique and "newest-first" ordering carried no meaning the tree does not
/// keep better.
///
/// ## Why not `std::map`'s `BTreeMap`
///
/// Three reasons, in decreasing importance. The `Map` class's instance
/// resolution has known bugs in the self-hosted compiler (AGENTS.md, style
/// rule 6), and this map sits on every identifier read. `BTreeMap`'s
/// recursive helpers are package-private to `std`, so using them would mean
/// editing a compiler-surface mote for a canebrake-internal need. And the
/// generic version pays for constraints this use does not have: keys here are
/// always `I64`, which is `Copy` and compares directly, so none of the
/// `Copy.copy` owner-splitting dance the generic insert needs appears here.
///
/// ## The affine discipline this is written to
///
/// The same one `heap.mo` and `std::map` are written to, stated here because
/// this file is the next reader's template:
///
/// - Branches combine by MAX: `if c then x else x` uses `x` once.
/// - A call argument and a match scrutinee are READS; a constructor field and
///   a return position are OWNING uses. One owning use per path is legal.
/// - A match-arm binder may not be referenced through the scrutinee again, so
///   every arm delegates its binders to a `..._go`/`..._node` def that takes
///   them as PARAMETERS, and an arm that needs the empty case rebuilds
///   `CbIdMap.empty` rather than naming the scrutinee.
/// - `CbIdMap V` is `Copy` (the instance above: an immutable persistent tree,
///   the same judgment `heap.mo` makes for the store that contains it), so
///   tree-shaped binders may be mentioned freely. `V` itself is a bare type
///   variable and is NOT `Copy` (the gate fails closed): `val` may be stored
///   into a node at most once per path. Every def below satisfies that by
///   construction -- the replace arm stores `val` and drops the old `v`, and
///   every other path only passes values as call arguments.

/// A persistent AVL tree from `I64` to `V`. `height` is stored per node so
/// balancing never re-walks a subtree.
pub type CbIdMap V {
    empty,
    node (key : I64) (val : V) (left : CbIdMap V) (right : CbIdMap V) (height : I64),
}

/// A persistent tree is immutable, so duplicating the pointer is
/// unobservable -- the same judgment `heap.mo` already makes for `CbStore`,
/// `CbCell` and `CbObj`, which are `Copy` for the same reason (the store
/// itself contains this tree and is `Copy`). Without the instance, every
/// helper that reads a subtree's height and then passes the subtree on mentions
/// it twice, which the affine rule refuses; the let-rebinding idiom
/// `std::map` uses to dodge that rides the checker's fail-open for
/// unattributed binder types, and this mote does not build on that hole.
pub instance {V : Type} Copy (CbIdMap V) {
    def copy (m : CbIdMap V) : Pair (CbIdMap V) (CbIdMap V) := Pair.pair m m
}

/// The empty map. Written as a def so the `V` of a literal always has an
/// expected type to infer from at the call site.
pub def cb_idmap_empty {V : Type} : CbIdMap V := CbIdMap.empty

/// The value at `key`, or `none`.
#[terminating]
pub def cb_idmap_lookup {V : Type} (key : I64) (m : CbIdMap V) : Option V :=
    match m {
        CbIdMap.empty => Option.none,
        CbIdMap.node k v left right _ => cb_idmap_lookup_go key k v left right,
    }

#[terminating]
def cb_idmap_lookup_go {V : Type} (key : I64) (k : I64) (v : V)
    (left : CbIdMap V) (right : CbIdMap V) : Option V :=
    if I64.lt key k then cb_idmap_lookup key left
    else if I64.gt key k then cb_idmap_lookup key right
    else Option.some v

/// Bind `key` to `val`, REPLACING the earlier value when the key is present.
/// One node per key, always: this is the property the list spine needed a
/// walk to guarantee and the tree guarantees structurally.
#[terminating]
pub def cb_idmap_insert {V : Type} (key : I64) (val : V) (m : CbIdMap V) : CbIdMap V :=
    match m {
        CbIdMap.empty => CbIdMap.node key val CbIdMap.empty CbIdMap.empty 1i64,
        CbIdMap.node k v left right h => cb_idmap_insert_go key val k v left right h,
    }

#[terminating]
def cb_idmap_insert_go {V : Type} (key : I64) (val : V) (k : I64) (v : V)
    (left : CbIdMap V) (right : CbIdMap V) (h : I64) : CbIdMap V :=
    if I64.lt key k then
        cb_idmap_balance k v (cb_idmap_insert key val left) right
    else if I64.gt key k then
        cb_idmap_balance k v left (cb_idmap_insert key val right)
    else
        CbIdMap.node k val left right h

/// How many keys the map holds. Diagnostic: `heap.mo`'s cell count and the
/// tests' growth assertions read through it.
#[terminating]
pub def cb_idmap_count {V : Type} (m : CbIdMap V) : I64 :=
    match m {
        CbIdMap.empty => 0i64,
        CbIdMap.node _key _val left right _height =>
            1i64 + cb_idmap_count left + cb_idmap_count right,
    }

// ─── balancing ───
//
// The rotations are `std::map`'s AVL rotations specialized to I64 keys and
// written in this mote's direct-match discipline instead of `with_node`'s
// closure form: a closure captures its free variables, and the default argument
// `with_node` evaluates on every call would spend a second use of each capture.

def cb_idmap_height {V : Type} (m : CbIdMap V) : I64 :=
    match m {
        CbIdMap.empty => 0i64,
        CbIdMap.node _key _val _left _right h => h,
    }

/// A node whose height is computed from its children.
def cb_idmap_mknode {V : Type} (key : I64) (val : V)
    (left : CbIdMap V) (right : CbIdMap V) : CbIdMap V :=
    let lh : I64 := cb_idmap_height left in
    let rh : I64 := cb_idmap_height right in
    if I64.gt lh rh then CbIdMap.node key val left right (lh + 1i64)
    else CbIdMap.node key val left right (rh + 1i64)

/// Rebalance a node whose children may differ in height by two.
def cb_idmap_balance {V : Type} (key : I64) (val : V)
    (left : CbIdMap V) (right : CbIdMap V) : CbIdMap V :=
    let lh : I64 := cb_idmap_height left in
    let rh : I64 := cb_idmap_height right in
    if I64.gt lh (rh + 1i64) then cb_idmap_balance_left key val left right
    else if I64.gt rh (lh + 1i64) then cb_idmap_balance_right key val left right
    else cb_idmap_mknode key val left right

def cb_idmap_balance_left {V : Type} (key : I64) (val : V)
    (left : CbIdMap V) (right : CbIdMap V) : CbIdMap V :=
    match left {
        CbIdMap.empty => cb_idmap_mknode key val CbIdMap.empty right,
        CbIdMap.node lk lv ll lr _ => cb_idmap_balance_left_go key val lk lv ll lr right,
    }

def cb_idmap_balance_left_go {V : Type} (key : I64) (val : V) (lk : I64) (lv : V)
    (ll : CbIdMap V) (lr : CbIdMap V) (right : CbIdMap V) : CbIdMap V :=
    let llh : I64 := cb_idmap_height ll in
    let lrh : I64 := cb_idmap_height lr in
    if I64.gt lrh llh then cb_idmap_rotate_lr key val lk lv ll lr right
    else cb_idmap_rotate_ll key val lk lv ll lr right

def cb_idmap_balance_right {V : Type} (key : I64) (val : V)
    (left : CbIdMap V) (right : CbIdMap V) : CbIdMap V :=
    match right {
        CbIdMap.empty => cb_idmap_mknode key val left CbIdMap.empty,
        CbIdMap.node rk rv rl rr _ => cb_idmap_balance_right_go key val left rk rv rl rr,
    }

def cb_idmap_balance_right_go {V : Type} (key : I64) (val : V) (left : CbIdMap V)
    (rk : I64) (rv : V) (rl : CbIdMap V) (rr : CbIdMap V) : CbIdMap V :=
    let rlh : I64 := cb_idmap_height rl in
    let rrh : I64 := cb_idmap_height rr in
    if I64.gt rlh rrh then cb_idmap_rotate_rl key val left rk rv rl rr
    else cb_idmap_rotate_rr key val rk rv left rl rr

/// Left-left single rotation.
def cb_idmap_rotate_ll {V : Type} (key : I64) (val : V) (lk : I64) (lv : V)
    (ll : CbIdMap V) (lr : CbIdMap V) (right : CbIdMap V) : CbIdMap V :=
    cb_idmap_mknode lk lv ll (cb_idmap_mknode key val lr right)

/// Right-right single rotation.
def cb_idmap_rotate_rr {V : Type} (key : I64) (val : V) (rk : I64) (rv : V)
    (left : CbIdMap V) (rl : CbIdMap V) (rr : CbIdMap V) : CbIdMap V :=
    cb_idmap_mknode rk rv (cb_idmap_mknode key val left rl) rr

/// Left-right double rotation.
def cb_idmap_rotate_lr {V : Type} (key : I64) (val : V) (lk : I64) (lv : V)
    (ll : CbIdMap V) (lr : CbIdMap V) (right : CbIdMap V) : CbIdMap V :=
    match lr {
        CbIdMap.empty =>
            cb_idmap_mknode key val (cb_idmap_mknode lk lv ll CbIdMap.empty) right,
        CbIdMap.node lrk lrv lrl lrr _ =>
            cb_idmap_rotate_lr_go key val lk lv ll lrk lrv lrl lrr right,
    }

def cb_idmap_rotate_lr_go {V : Type} (key : I64) (val : V) (lk : I64) (lv : V)
    (ll : CbIdMap V) (lrk : I64) (lrv : V) (lrl : CbIdMap V) (lrr : CbIdMap V)
    (right : CbIdMap V) : CbIdMap V :=
    cb_idmap_mknode lrk lrv
        (cb_idmap_mknode lk lv ll lrl)
        (cb_idmap_mknode key val lrr right)

/// Right-left double rotation.
def cb_idmap_rotate_rl {V : Type} (key : I64) (val : V) (left : CbIdMap V)
    (rk : I64) (rv : V) (rl : CbIdMap V) (rr : CbIdMap V) : CbIdMap V :=
    match rl {
        CbIdMap.empty =>
            cb_idmap_mknode key val left (cb_idmap_mknode rk rv CbIdMap.empty rr),
        CbIdMap.node rlk rlv rll rlr _ =>
            cb_idmap_rotate_rl_go key val left rk rv rlk rlv rll rlr rr,
    }

def cb_idmap_rotate_rl_go {V : Type} (key : I64) (val : V) (left : CbIdMap V)
    (rk : I64) (rv : V) (rlk : I64) (rlv : V) (rll : CbIdMap V) (rlr : CbIdMap V)
    (rr : CbIdMap V) : CbIdMap V :=
    cb_idmap_mknode rlk rlv
        (cb_idmap_mknode key val left rll)
        (cb_idmap_mknode rk rv rlr rr)
