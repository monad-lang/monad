/// Key-value map type class. Types implementing Map provide ordered
/// key-value storage with insertion, lookup, and deletion.
///
/// `:= HashMap` -- a declared default carrier, matching
/// `class FromListLiteral (L : Type -> Type := List)`'s own convention
/// -- so a NULLARY call like `Map.empty` (no args to infer a carrier
/// from at all) can still resolve via
/// `resolve_class_method_call_d4_default_carrier` (`lang/scope.mo`)
/// instead of giving up. Confirmed via `bootstrap compile cli/src/main.mo
/// monad`: `lang/module.mo`'s `module_scope_cache_empty`'s own struct-
/// literal field `entries := Map.empty` (declared field type `HashMap
/// ModulePath ScopeData`, `ModuleScopeCache`) hit exactly this -- that
/// caller has since been deleted as dead code, but the gap it found is
/// real and this default is what closes it --
/// `HashMap` is already this codebase's own preferred `Map` instance
/// (see `filter_reachable_decls`'s own doc comment on why), so it's the
/// correct default here too.
pub class Map (M : (K : Type) -> (V : Type) -> Type := HashMap) {
    def empty : M K V
    def insert (key : K) (val : V) (m : M K V) : M K V
    def lookup (key : K) (m : M K V) : Option V
    def delete (key : K) (m : M K V) : M K V
}

/// Balanced binary search tree (AVL) key-value map.
pub type BTreeMap K V {
    empty,
    node (key : K) (val : V) (left : BTreeMap K V) (right : BTreeMap K V) (height : I64)
}

/// `a ⊆ b`: every key of `a` maps to the same value in `b`.
def BTreeMap.subset [BOrd K, Copy K, BEq V] (a b : BTreeMap K V) : Bool :=
    BTreeMap.fold (fn r ka va =>
        r && Map.lookup ka b == some va
    ) true a

/// Equal contents, as mutual inclusion: an AVL tree's shape depends on the
/// insertion order, so the trees themselves are not compared.
def BTreeMap.beq [BOrd K, Copy K, BEq V] (a b : BTreeMap K V) : Bool :=
    let sa := a in
    let sb := b in
    BTreeMap.subset (sa) (sb) && BTreeMap.subset (sb) (sa)

pub instance [BOrd K, Copy K, BEq V] BEq (BTreeMap K V) {
    def beq (a b : BTreeMap K V) : Bool := BTreeMap.beq a b
}

/// Eliminator: apply a function if the tree is a node, otherwise return default.
def BTreeMap.with_node (m : BTreeMap K V) (f : K -> V -> BTreeMap K V -> BTreeMap K V -> I64 -> A) (default : A) : A :=
    match m {
        BTreeMap.node k v l r h => f k v l r h,
        BTreeMap.empty => default
    }

/// Return the height of a tree. Empty tree has height 0.
def BTreeMap.height_of (m : BTreeMap K V) : I64 :=
    BTreeMap.with_node m (fn k v l r h => h) 0

/// Create a node, computing the height from children.
def BTreeMap.create_node {K V : Type} (key : K) (val : V) (left : BTreeMap K V) (right : BTreeMap K V) : BTreeMap K V :=
    let l := left in
    let r := right in
    let lh := BTreeMap.height_of (l) in
    let rh := BTreeMap.height_of (r) in
    if I64.gt lh rh
    then BTreeMap.node key val (l) (r) (lh + 1)
    else BTreeMap.node key val (l) (r) (rh + 1)

/// Balance a key-value pair with left and right children.
/// Detects AVL imbalance and applies rotations inline.
def BTreeMap.balance {K V : Type} (key : K) (val : V) (left : BTreeMap K V) (right : BTreeMap K V) : BTreeMap K V :=
    let l := left in
    let r := right in
    let lh := BTreeMap.height_of (l) in
    let rh := BTreeMap.height_of (r) in
    if I64.gt lh (rh + 1)
    then BTreeMap.balance_left_heavy key val (l) (r)
    else if I64.gt rh (lh + 1)
    then BTreeMap.balance_right_heavy key val (l) (r)
    else BTreeMap.create_node key val (l) (r)

/// Handle left-heavy imbalance: check children heights and apply LL or LR rotation.
def BTreeMap.balance_left_heavy {K V : Type} (key : K) (val : V) (left : BTreeMap K V) (right : BTreeMap K V) : BTreeMap K V :=
    let k := key in
    let v := val in
    let l := left in
    let r := right in
    BTreeMap.with_node (l)
        (fn lk lv ll lr _ =>
            let llh := BTreeMap.height_of ll in
            let lrh := BTreeMap.height_of lr in
            if I64.gt lrh llh
            then BTreeMap.rotate_lr (k) (v) lk lv ll lr (r)
            else BTreeMap.rotate_ll (k) (v) lk lv ll lr (r))
        (BTreeMap.create_node (k) (v) (l) (r))

/// Left-right double rotation.
def BTreeMap.rotate_lr {K V : Type} (root_key : K) (root_val : V) (l_key : K) (l_val : V) (ll : BTreeMap K V) (lr : BTreeMap K V) (right : BTreeMap K V) : BTreeMap K V :=
    let rk := root_key in
    let rv := root_val in
    let lk := l_key in
    let lv := l_val in
    let sll := ll in
    let r := right in
    BTreeMap.with_node lr
        (fn lrk lrv lrl lrr _ =>
            let new_left := BTreeMap.create_node (lk) (lv) (sll) lrl in
            BTreeMap.create_node lrk lrv new_left (BTreeMap.create_node (rk) (rv) lrr (r)))
        (BTreeMap.create_node (rk) (rv) (BTreeMap.create_node (lk) (lv) (sll) BTreeMap.empty) (r))

/// Left-left single rotation.
def BTreeMap.rotate_ll {K V : Type} (root_key : K) (root_val : V) (l_key : K) (l_val : V) (ll : BTreeMap K V) (lr : BTreeMap K V) (right : BTreeMap K V) : BTreeMap K V :=
    BTreeMap.create_node l_key l_val ll (BTreeMap.create_node root_key root_val lr right)

/// Handle right-heavy imbalance: check children heights and apply RR or RL rotation.
def BTreeMap.balance_right_heavy {K V : Type} (key : K) (val : V) (left : BTreeMap K V) (right : BTreeMap K V) : BTreeMap K V :=
    let k := key in
    let v := val in
    let l := left in
    let r := right in
    BTreeMap.with_node (r)
        (fn rk rv rl rr _ =>
            let rlh := BTreeMap.height_of rl in
            let rrh := BTreeMap.height_of rr in
            if I64.gt rlh rrh
            then BTreeMap.rotate_rl (k) (v) (l) rk rv rl rr
            else BTreeMap.rotate_rr (k) (v) (l) rk rv rl rr)
        (BTreeMap.create_node (k) (v) (l) (r))

/// Right-left double rotation.
def BTreeMap.rotate_rl {K V : Type} (root_key : K) (root_val : V) (left : BTreeMap K V) (r_key : K) (r_val : V) (rl : BTreeMap K V) (rr : BTreeMap K V) : BTreeMap K V :=
    let rk := root_key in
    let rv := root_val in
    let l := left in
    let rk2 := r_key in
    let rv2 := r_val in
    let srr := rr in
    BTreeMap.with_node rl
        (fn rlk rlv rll rlr _ =>
            let new_right := BTreeMap.create_node (rk2) (rv2) rlr (srr) in
            BTreeMap.create_node rlk rlv (BTreeMap.create_node (rk) (rv) (l) rll) new_right)
        (BTreeMap.create_node (rk) (rv) (l) (BTreeMap.create_node (rk2) (rv2) BTreeMap.empty (srr)))

/// Right-right single rotation.
def BTreeMap.rotate_rr {K V : Type} (root_key : K) (root_val : V) (left : BTreeMap K V) (r_key : K) (r_val : V) (rl : BTreeMap K V) (rr : BTreeMap K V) : BTreeMap K V :=
    BTreeMap.create_node r_key r_val (BTreeMap.create_node root_key root_val left rl) rr

/// Find the leftmost (minimum) node in the tree.
#[partial]
def BTreeMap.min_node (m : BTreeMap K V) : BTreeMap K V :=
    let s := m in
    BTreeMap.with_node (s)
        (fn k v left right h =>
            BTreeMap.with_node left
                (fn lk lv ll lr lh => BTreeMap.min_node left)
                (s))
        BTreeMap.empty

/// Fold over the map in ascending key order.
def BTreeMap.fold (f : A -> K -> V -> A) (init : A) (m : BTreeMap K V) : A :=
    // A tree has TWO subtrees per node, so a recursive fold would carry `f` into
    // two recursive calls -- an affine violation, and a function type has no
    // `Copy`, so it cannot be cloned. Fold the ascending pair list instead: a
    // list recurses ONE way, so one carry of `f` per step is exactly its budget.
    BTreeMap.fold_pairs f init (BTreeMap.to_list m)

/// `#[terminating pairs]`: the recursion descends `pairs`, but position 1 is
/// `f init k v` -- a COMPUTED accumulator, not `init` itself and not a subterm
/// of it. The size-change rule stops at the first position that is not
/// unchanged, so it refuses this call; the measure names the position that
/// really does shrink, which is what makes it a checked claim rather than an
/// assertion.
#[terminating pairs]
def BTreeMap.fold_pairs (f : A -> K -> V -> A) (init : A)
    (pairs : List (Pair K V)) : A :=
    match pairs {
        List.empty => init,
        List.cons p rest =>
            match p {
                Pair.pair k v => BTreeMap.fold_pairs f (f init k v) rest,
            }
    }

/// Convert the map to a list of (key, value) pairs in ascending key order.
pub def BTreeMap.to_list {K V : Type} (m : BTreeMap K V) : List (Pair K V) :=
    BTreeMap.to_list_asc m (List.empty : List (Pair K V))

def BTreeMap.to_list_asc (m : BTreeMap K V) (acc : List (Pair K V)) : List (Pair K V) :=
    match m {
        BTreeMap.empty => acc,
        BTreeMap.node k v left right _ =>
            let acc1 := BTreeMap.to_list_asc right acc in
            let acc2 := List.cons (Pair.pair k v) acc1 in
            BTreeMap.to_list_asc left acc2
    }

/// Recursive insert helper. The key/value are OWNED: the leaf stores them
/// directly, and the one borrow handle is for the comparisons only -- a
/// search key is compared at every level before it is stored, so the
/// handle keeps those mentions free while the store itself stays a move
/// (`borrowed_value_escapes`, S1).
///
/// Written as a direct `match` rather than `with_node`: `with_node`'s
/// default argument is evaluated on every call, which would build the leaf
/// node (and move the key/value) even when the tree is not empty.
#[terminating]
def BTreeMap.insert_loop [BOrd K, Copy K] {K V : Type} (key : K) (val : V) (m : BTreeMap K V) : BTreeMap K V :=
    // `BOrd.lt` is called, not passed: a comparator held as a closure parameter
    // cannot be used at two levels (a function type has no `Copy`). Calling the
    // class method is what makes one comparison per level lawful.
    match m {
        BTreeMap.empty =>
            BTreeMap.node key val BTreeMap.empty BTreeMap.empty 1,
        BTreeMap.node k v left right h =>
            // `BOrd.lt` and `BOrd.gt` each CONSUME their key, and the use count
            // is STATIC, so every branch that names `key` needs its own owner --
            // including the two recursion arms, which are counted separately even
            // though only one can run. `Copy K` makes that cheap.
            match Copy.copy key {
                Pair.pair key_lt key_r1 =>
                    match Copy.copy key_r1 {
                        Pair.pair key_gt key_r2 =>
                            match Copy.copy key_r2 {
                                Pair.pair key_left key_r3 =>
                                    match Copy.copy key_r3 {
                                        Pair.pair key_right key_store =>
                                            if BOrd.lt key_lt k
                                            then BTreeMap.balance k v
                                                (BTreeMap.insert_loop key_left val left) right
                                            else if BOrd.gt key_gt k
                                            then BTreeMap.balance k v left
                                                (BTreeMap.insert_loop key_right val right)
                                            else BTreeMap.node key_store val left right h,
                                    },
                            },
                    },
            },
    }

/// Recursive lookup helper.
#[terminating]
def BTreeMap.lookup_loop [BOrd K, Copy K] {K V : Type} (key : K) (m : BTreeMap K V) : Option V :=
    match m {
        BTreeMap.empty => Option.none,
        BTreeMap.node k v left right _ =>
            match Copy.copy key {
                Pair.pair key_rest key_rec =>
                    match Copy.copy key_rest {
                        Pair.pair key_lt key_gt =>
                            if BOrd.lt key_lt k then BTreeMap.lookup_loop key_rec left
                            else if BOrd.gt key_gt k then BTreeMap.lookup_loop key_rec right
                            else Option.some v,
                    },
            }
    }

/// Recursive delete helper.
#[partial]
def BTreeMap.delete_loop [BOrd K, Copy K] {K V : Type} (key : K) (m : BTreeMap K V) : BTreeMap K V :=
    // A direct match, not `with_node`: the closure form hands the key to two
    // recursive calls plus two comparisons, and no shape of that uses one
    // binder once. `Copy.copy key` supplies the four owners up front.
    match m {
        BTreeMap.empty => BTreeMap.empty,
        BTreeMap.node k v left right h =>
            match Copy.copy key {
                Pair.pair key_cmp key_rest =>
                    match Copy.copy key_rest {
                        Pair.pair key_rest2 key_r =>
                            match Copy.copy key_rest2 {
                                Pair.pair key_l key_other =>
                                    if BOrd.lt key_l k
                                    then BTreeMap.balance k v (BTreeMap.delete_loop key_r left) right
                                    else if BOrd.gt key_other k
                                    then BTreeMap.balance k v left (BTreeMap.delete_loop key_r right)
                                    else BTreeMap.delete_merge left right,
                            },
                    },
            },
    }

/// The node's key matched: splice in the successor. Takes `left` by value and
/// `right` by value, so each is used once.
def BTreeMap.delete_merge [BOrd K, Copy K] {K V : Type} (left : BTreeMap K V) (right : BTreeMap K V) : BTreeMap K V :=
    // `min_node` reads `right` and `delete_min` consumes it. No `Copy` for a
    // tree, so the successor is taken from `delete_min`'s own recursion instead:
    // one traversal that both removes the least node and reports it.
    BTreeMap.delete_min_into left right

/// Remove the least node of `right`, balancing it into `left`, and report the
/// pair it carried. One pass, one use of each tree.
#[partial]
def BTreeMap.delete_min_into [BOrd K, Copy K] {K V : Type} (left : BTreeMap K V) (right : BTreeMap K V)
    : BTreeMap K V :=
    match right {
        BTreeMap.empty => left,
        BTreeMap.node mk mv rl rr _ =>
            // `rl` is the match SCRUTINEE and the arm also recurses on it, which
            // would be two uses of one binder. Binding the fields and rebuilding
            // the node inside the arm gives the recursion its own owner.
            match rl {
                BTreeMap.empty => BTreeMap.balance mk mv left rr,
                BTreeMap.node ra rb rc rd re =>
                    // Descend into the LEFT child: the minimum of `right` is
                    // found down its left spine, while `rr` stays `mk`'s right
                    // child. Passing them the other way round recurred into
                    // `rr` with the left subtree as the accumulator, which
                    // dropped a whole node of the spine -- `test_delete_two_
                    // children` caught it as a missing key.
                    BTreeMap.balance mk mv
                        (BTreeMap.delete_min_into left (BTreeMap.node ra rb rc rd re)) rr,
            },
    }

/// Drop the least node of a non-empty tree.
#[partial]
def BTreeMap.delete_min [BOrd K, Copy K] {K V : Type} (m : BTreeMap K V) : BTreeMap K V :=
    match m {
        BTreeMap.empty => BTreeMap.empty,
        BTreeMap.node k v left right h =>
            match left {
                BTreeMap.empty => right,
                // Same reason as `delete_min_into`: rebuild so the recursive
                // `delete_min left` does not reuse the scrutinee binder.
                BTreeMap.node la lb lc ld le =>
                    BTreeMap.balance k v (BTreeMap.delete_min (BTreeMap.node la lb lc ld le)) right,
            },
    }
/// Instance: BTreeMap implements the Map type class.
pub instance [BOrd K, Copy K] Map BTreeMap {
    def empty : BTreeMap K V := BTreeMap.empty

    // The recursive helpers own the recursion. They take `[BOrd K]` and CALL
    // `BOrd.lt`, rather than receiving a comparator closure: a closure parameter
    // is used at several levels and a function type has no `Copy` instance.
    #[terminating]
    def insert (key : K) (val : V) (m : BTreeMap K V) : BTreeMap K V :=
        BTreeMap.insert_loop key val m

    #[terminating]
    def lookup (key : K) (m : BTreeMap K V) : Option V :=
        BTreeMap.lookup_loop key m

    #[terminating]
    def delete (key : K) (m : BTreeMap K V) : BTreeMap K V :=
        BTreeMap.delete_loop key m
}

/// ─── HashMap ────────────────────────────────────────────────

/// Compute bucket index (0-255) from a hash value.
///
/// 256, not 16. The table is two LEVELS of the same 16-way dispatch
/// (`Bucket16` below), so widening cost no new dispatch code -- and the
/// old 16 was badly under-provisioned for how this codebase actually
/// uses `HashMap`: the compiler keeps ~4,200 def names and ~2,700
/// reachability entries in one map, which at 16 buckets is ~260 entries
/// per bucket, and `HashMap.bucket_lookup_str` scans a bucket LINEARLY. That made
/// every lookup ~130 key comparisons on the hottest paths in the
/// backend. At 256 the same maps sit at ~16 per bucket.
pub def HashMap.bucket_of (hash : U64) : U64 := U64.mod hash 256u64

/// One level of 16-way dispatch, generic in what a slot holds.
///
/// Generic in `P` specifically so it can nest: a `HashMap`'s table is
/// `Bucket16 (Bucket16 (List (Pair K V)))`, which is 256 buckets built
/// from ONE 16-arm dispatch written once, rather than a 256-field
/// constructor and two 256-arm chains.
pub type Bucket16 P {
    buckets (
        b0 b1 b2 b3 b4 b5 b6 b7
        b8 b9 b10 b11 b12 b13 b14 b15
        : P)
}

/// Hash map type: 256-bucket chaining hash table, as 16x16.
pub type HashMap K V {
    map (Bucket16 (Bucket16 (List (Pair K V))))
}

/// Every slot, in index order -- the basis for the whole-table folds
/// (`to_list`, `is_empty`) that used to be written out 16 ways.
def Bucket16.to_list {P : Type} (b : Bucket16 P) : List P :=
    match b {
        Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
            [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
    }

/// All 16 slots set to the same value.
def Bucket16.replicate {P : Type} (e : P) : Bucket16 P :=
    let s := e in
    Bucket16.buckets
        (s) (s) (s) (s)
        (s) (s) (s) (s)
        (s) (s) (s) (s)
        (s) (s) (s) (s)

/// Slot-wise combine of two levels -- what `merge_buckets` is.
def Bucket16.map2 {P : Type} (f : P -> P -> P) (x : Bucket16 P) (y : Bucket16 P) : Bucket16 P :=
    match x {
        Bucket16.buckets a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
            match y {
                Bucket16.buckets c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
                    Bucket16.buckets
                        (f a0 c0) (f a1 c1) (f a2 c2) (f a3 c3)
                        (f a4 c4) (f a5 c5) (f a6 c6) (f a7 c7)
                        (f a8 c8) (f a9 c9) (f a10 c10) (f a11 c11)
                        (f a12 c12) (f a13 c13) (f a14 c14) (f a15 c15)
            }
    }

/// 16 empty buckets.
pub def HashMap.empty_buckets {K V : Type} : Bucket16 (Bucket16 (List (Pair K V))) :=
    Bucket16.replicate (Bucket16.replicate (List.empty : List (Pair K V)))

/// One 16-way step per level. The index is a flat 0-255 so that every
/// caller -- `str_map_*` (`lang/codegen/util.mo`), `modpath_map_*` and
/// `alias_map_*` (`lang/scope.mo`) -- keeps working unchanged against
/// `bucket_of`/`get_bucket`/`set_bucket`; the two-level shape is an
/// implementation detail of this file.
def Bucket16.get {P : Type} (b : Bucket16 P) (idx : U64) : P :=
    match b {
        Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
            if U64.beq 0u64 idx then b0 else
            if U64.beq 1u64 idx then b1 else
            if U64.beq 2u64 idx then b2 else
            if U64.beq 3u64 idx then b3 else
            if U64.beq 4u64 idx then b4 else
            if U64.beq 5u64 idx then b5 else
            if U64.beq 6u64 idx then b6 else
            if U64.beq 7u64 idx then b7 else
            if U64.beq 8u64 idx then b8 else
            if U64.beq 9u64 idx then b9 else
            if U64.beq 10u64 idx then b10 else
            if U64.beq 11u64 idx then b11 else
            if U64.beq 12u64 idx then b12 else
            if U64.beq 13u64 idx then b13 else
            if U64.beq 14u64 idx then b14 else b15
    }

def Bucket16.set {P : Type} (b : Bucket16 P) (idx : U64) (v : P) : Bucket16 P :=
    match b {
        Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
            if U64.beq 0u64 idx then Bucket16.buckets v b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 1u64 idx then Bucket16.buckets b0 v b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 2u64 idx then Bucket16.buckets b0 b1 v b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 3u64 idx then Bucket16.buckets b0 b1 b2 v b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 4u64 idx then Bucket16.buckets b0 b1 b2 b3 v b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 5u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 v b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 6u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 v b7 b8 b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 7u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 v b8 b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 8u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 v b9 b10 b11 b12 b13 b14 b15 else
            if U64.beq 9u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 v b10 b11 b12 b13 b14 b15 else
            if U64.beq 10u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 v b11 b12 b13 b14 b15 else
            if U64.beq 11u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 v b12 b13 b14 b15 else
            if U64.beq 12u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 v b13 b14 b15 else
            if U64.beq 13u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 v b14 b15 else
            if U64.beq 14u64 idx then Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 v b15 else
            Bucket16.buckets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 v
    }

pub def HashMap.get_bucket {K V : Type} (b : Bucket16 (Bucket16 (List (Pair K V)))) (idx : U64) : List (Pair K V) :=
    Bucket16.get (Bucket16.get b (U64.div idx 16u64)) (U64.mod idx 16u64)

pub def HashMap.set_bucket {K V : Type} (b : Bucket16 (Bucket16 (List (Pair K V)))) (idx : U64) (new_val : List (Pair K V)) : Bucket16 (Bucket16 (List (Pair K V))) :=
    let s := b in
    let hi : U64 := U64.div idx 16u64 in
    let lo : U64 := U64.mod idx 16u64 in
    Bucket16.set (s) hi (Bucket16.set (Bucket16.get (s) hi) lo new_val)

/// Instance: HashMap implements the Map type class using hashing + ordering-based equality.
/// NOTE: uses BOrd K instead of BEq K due to evaluator instance resolution limitation.
/// The evaluator's resolve_class_method_instance picks the first registered instance
/// (BOrd I64 is correctly first for I64 keys, but BEq Bool is first for BEq, producing
/// wrong instance when abstract K is concrete I64 at runtime).
pub instance [Hashable K, BOrd K, Copy K] Map HashMap {
    def empty : HashMap K V := HashMap.map HashMap.empty_buckets

    // `Hashable.hash` reads the key and the bucket insert then stores it, so the
    // key needs two owners: `Copy.copy` supplies them.
    #[terminating]
    def insert (key : K) (val : V) (m : HashMap K V) : HashMap K V :=
        match Copy.copy key {
            Pair.pair k_hash k_store =>
                HashMap.insert_into k_hash k_store val m,
        }

    #[terminating]
    def lookup (key : K) (m : HashMap K V) : Option V :=
        HashMap.bucket_lookup key (HashMap.bucket_at m (HashMap.bucket_of (Hashable.hash key)))

    #[terminating]
    def delete (key : K) (m : HashMap K V) : HashMap K V :=
        match Copy.copy key {
            Pair.pair k_idx k_del =>
                HashMap.delete_from k_idx k_del m,
        }
}

/// The bucket-table inside a map, named once so the helpers below can read it
/// without destructuring the map twice.
def HashMap.table {K V : Type} (buckets : HashMap K V) : Bucket16 (Bucket16 (List (Pair K V))) :=
    match buckets { HashMap.map s => s }

/// The bucket `idx` holds.
def HashMap.bucket_at {K V : Type} (buckets : HashMap K V) (idx : U64) : List (Pair K V) :=
    HashMap.get_bucket (HashMap.table buckets) idx

/// Replace the bucket `idx` holds.
def HashMap.put_bucket {K V : Type} (buckets : HashMap K V) (idx : U64) (b : List (Pair K V))
    : HashMap K V :=
    HashMap.map (HashMap.set_bucket (HashMap.table buckets) idx b)

/// Insert `val` under `k_store`'s key, into the bucket `k_hash` selects.
def HashMap.insert_into [Hashable K, BOrd K, Copy K] {K V : Type} (k_hash : K) (k_store : K) (val : V)
    (buckets : HashMap K V) : HashMap K V :=
    let idx : U64 := HashMap.bucket_of (Hashable.hash k_hash) in
    // `buckets` is READ by `bucket_at` and WRITTEN by `put_bucket`, and a
    // HashMap has no `Copy`. Destructure the record so the two readers are the
    // record's FIELDS (each a parameter of the helper) rather than two reads of
    // one linear binder.
    match buckets {
        HashMap.map table => HashMap.insert_into_go k_store val idx table,
    }

/// Project bucket `idx` out of `table` and insert into it. The projection is
/// its own def so `table` is read ONCE by this binder chain; see `bucket_step`
/// for why that matters.
def HashMap.insert_into_go [BOrd K, Copy K] {K V : Type} (k_store : K) (val : V) (idx : U64)
    (table : Bucket16 (Bucket16 (List (Pair K V)))) : HashMap K V :=
    // `table` is read ONCE here; the projected bucket and the table both flow to
    // the writing half as parameters. (A `Bucket16` has no `Copy`/`Clone`, so a
    // second read of the same binder is not lawful.)
    // `let tbl := table` rebinds the SAME owner under a name the usage counter
    // treats as aliasable (`Copy`-exempt), so `tbl` may be read twice below even
    // though `table` itself is a linear binder with no `Copy` instance.
    let tbl := table in
    HashMap.map (HashMap.insert_got idx k_store val (HashMap.get_bucket tbl idx) tbl)

/// The writing half of `insert_into_go`: `table` is read exactly once.
def HashMap.insert_got [BOrd K, Copy K] {K V : Type} (idx : U64) (k_store : K) (val : V)
    (bucket : List (Pair K V)) (table : Bucket16 (Bucket16 (List (Pair K V))))
    : Bucket16 (Bucket16 (List (Pair K V))) :=
    HashMap.set_bucket table idx (HashMap.bucket_insert k_store val bucket)

/// Delete `k_del` from the bucket `k_idx` selects.
def HashMap.delete_from [Hashable K, BOrd K, Copy K] {K V : Type} (k_idx : K) (k_del : K)
    (buckets : HashMap K V) : HashMap K V :=
    let idx : U64 := HashMap.bucket_of (Hashable.hash k_idx) in
    match buckets {
        HashMap.map table => HashMap.delete_from_go k_del idx table,
    }

def HashMap.delete_from_go [BOrd K, Copy K] {K V : Type} (k_del : K) (idx : U64)
    (table : Bucket16 (Bucket16 (List (Pair K V)))) : HashMap K V :=
    let tbl := table in
    HashMap.map (HashMap.delete_got idx k_del (HashMap.get_bucket tbl idx) tbl)

def HashMap.delete_got [BOrd K, Copy K] {K V : Type} (idx : U64) (k_del : K)
    (bucket : List (Pair K V)) (table : Bucket16 (Bucket16 (List (Pair K V))))
    : Bucket16 (Bucket16 (List (Pair K V))) :=
    HashMap.set_bucket table idx (HashMap.bucket_delete k_del bucket)

/// Project bucket `idx` out of `buckets` and insert into it. Split out so each
/// read of the map is its own binder; see `insert_into`.
def HashMap.insert_bucket [BOrd K, Copy K] {K V : Type} (key : K) (val : V)
    (buckets : HashMap K V) (idx : U64) : List (Pair K V) :=
    HashMap.bucket_insert key val (HashMap.bucket_at buckets idx)

/// Put `bucket` at `idx` of `table`, in map form.
///
/// `table` is used twice below (projected, then written). Both uses are of a
/// PARAMETER, which `Clone`/`Copy` can duplicate -- but a `Bucket16` has no
/// `Copy`, so the projection is hoisted into the caller by `insert_into_go`
/// and only the WRITE happens here.
def HashMap.put_projected {K V : Type} (table : Bucket16 (Bucket16 (List (Pair K V))))
    (idx : U64) (bucket : List (Pair K V)) : HashMap K V :=
    HashMap.map (HashMap.set_bucket table idx bucket)

/// Delete `k_del` from an already-projected bucket.
def HashMap.delete_via [BOrd K, Copy K] {K V : Type} (bucket : List (Pair K V)) (k_del : K)
    : List (Pair K V) :=
    HashMap.bucket_delete k_del bucket

/// As `insert_bucket`, for deletion.
def HashMap.delete_bucket [BOrd K, Copy K] {K V : Type} (k_del : K)
    (buckets : HashMap K V) (idx : U64) : List (Pair K V) :=
    HashMap.bucket_delete k_del (HashMap.bucket_at buckets idx)

/// Same shape as `bucket_insert_str`: the key/value are OWNED and stored
/// into the `Pair` directly; the handle is for the comparisons only.
/// One bucket step: `same` decides, and the two arms are the caller's.
///
/// The bucket entry arrives as PARAMETERS, not as match binders, because
/// `[Copy K]` licenses repeated reads of a parameter and NOT of a binder: a
/// `match { k }` binder read twice is two uses of a linear value even when its
/// type is `Copy`.
#[terminating]
def HashMap.bucket_step [BOrd K, Copy K] {K V : Type} (key : K) (val : V) (k : K) (v : V)
    (rest : List (Pair K V)) : List (Pair K V) :=
    if Bool.not (BOrd.lt key k) && Bool.not (BOrd.gt key k)
    then List.cons (Pair.pair key val) rest
    else List.cons (Pair.pair k v) (HashMap.bucket_insert key val rest)

pub def HashMap.bucket_insert [BOrd K, Copy K] {K V : Type} (key : K) (val : V)
    (bucket : List (Pair K V)) : List (Pair K V) :=
    match bucket {
        List.empty => List.cons (Pair.pair key val) List.empty,
        List.cons pair rest =>
            match pair {
                Pair.pair k v => HashMap.bucket_step key val k v rest,
            }
    }

/// `HashMap.bucket_lookup`/`bucket_insert` specialised to `String` keys,
/// calling `String.beq` directly instead of taking it as a parameter.
///
/// Passing a comparator is what a compiled binary pays dearly for. A
/// `gdb` backtrace from a self-compile stuck in Stage 0c showed every
/// single map probe going
/// `str_map_lookup -> alloc_closure -> GC_malloc_kind -> GC_clear_stack`
/// to build the `String.beq` closure, then reaching the comparison
/// itself through `apply_closure2 -> apply_closure_dispatch ->
/// String.beq_closure_shim` -- one GC allocation and an indirect call
/// per bucket entry, for a function whose identity is known statically.
/// The Rust host pays none of this, which is most of why that pass ran
/// ~20x worse compiled than interpreted rather than the usual ~4x.
///
/// `String` because that is what every hot map in the compiler is keyed
/// by: `llvm/src/strmap.mo`'s `str_map_*` (re-exported by
/// `lang/codegen/util.mo`, where they used to live) and `lang/scope.mo`'s
/// `alias_map_*`.
#[terminating]
pub def HashMap.bucket_lookup_str {V : Type} (key : String) (bucket : List (Pair String V)) : Option V :=
    match bucket {
        List.empty => Option.none,
        List.cons pair rest =>
            match pair {
                Pair.pair k v =>
                    if String.beq key k then Option.some v
                    else HashMap.bucket_lookup_str key rest
            }
    }

#[terminating]
pub def HashMap.bucket_insert_str {V : Type} (key : String) (val : V) (bucket : List (Pair String V)) : List (Pair String V) :=
    match bucket {
        List.empty => List.cons (Pair.pair key val) List.empty,
        List.cons pair rest =>
            match pair {
                Pair.pair k v =>
                    if String.beq key k
                    then List.cons (Pair.pair key val) rest
                    else List.cons pair (HashMap.bucket_insert_str key val rest)
            }
    }

/// Look up a key in a single bucket.
/// One lookup step; see `bucket_step` for why the entry is a parameter.
#[terminating]
def HashMap.lookup_step [BOrd K, Copy K] {K V : Type} (key : K) (k : K) (v : V)
    (rest : List (Pair K V)) : Option V :=
    if Bool.not (BOrd.lt key k) && Bool.not (BOrd.gt key k)
    then Option.some v
    else HashMap.bucket_lookup key rest

pub def HashMap.bucket_lookup [BOrd K, Copy K] {K V : Type} (key : K)
    (bucket : List (Pair K V)) : Option V :=
    match bucket {
        List.empty => Option.none,
        List.cons pair rest =>
            match pair {
                Pair.pair k v => HashMap.lookup_step key k v rest,
            }
    }

/// One delete step; see `bucket_step` for why the entry is a parameter.
#[terminating]
def HashMap.delete_step [BOrd K, Copy K] {K V : Type} (key : K) (k : K) (v : V)
    (rest : List (Pair K V)) : List (Pair K V) :=
    if Bool.not (BOrd.lt key k) && Bool.not (BOrd.gt key k)
    then rest
    else List.cons (Pair.pair k v) (HashMap.bucket_delete key rest)

#[terminating]
def HashMap.bucket_delete [BOrd K, Copy K] {K V : Type} (key : K)
    (bucket : List (Pair K V)) : List (Pair K V) :=
    match bucket {
        List.empty => List.empty,
        List.cons pair rest =>
            match pair {
                Pair.pair k v => HashMap.delete_step key k v rest,
            }
    }

/// Concatenate two `List (Pair K V)`s — a local helper rather than
/// reaching for the prelude's own `List.append` (curried differently,
/// per `lang/scope.mo`'s/`lang/module.mo`'s own local `list_append`
/// helpers and their doc comments).
#[terminating]
def HashMap.concat_lists {K V : Type} (a : List (Pair K V)) (b : List (Pair K V)) : List (Pair K V) :=
    match a {
        List.empty => b,
        List.cons x rest => List.cons x (HashMap.concat_lists rest b)
    }

#[terminating]
def HashMap.concat_all {K V : Type} (lists : List (List (Pair K V))) : List (Pair K V) :=
    match lists {
        List.empty => List.empty,
        List.cons hd rest => HashMap.concat_lists hd (HashMap.concat_all rest)
    }

/// Convert the map to a list of (key, value) pairs — unlike
/// `BTreeMap.to_list`, in NO particular order (buckets are visited
/// 0..15, each bucket's own chain in insertion order, which has no
/// relationship to key order for a hash table).
pub def HashMap.to_list {K V : Type} (m : HashMap K V) : List (Pair K V) :=
    match m {
        HashMap.map outer => HashMap.concat_inners (Bucket16.to_list outer)
    }

/// Flatten one outer level: each slot is itself 16 buckets.
def HashMap.concat_inners {K V : Type} (inners : List (Bucket16 (List (Pair K V)))) : List (Pair K V) :=
    match inners {
        List.empty => List.empty,
        List.cons inner rest =>
            HashMap.concat_lists (HashMap.concat_all (Bucket16.to_list inner))
                (HashMap.concat_inners rest)
    }

/// Emptiness without walking entries. Recursive over the two levels
/// rather than two 8-wide `&&` chains: the chain-length rule that shaped
/// the old `buckets_all_empty_lo`/`_hi` pair does not scale to 256, and
/// the recursion short-circuits on the first non-empty bucket anyway.
/// Kept cheap because `lang/module.mo`'s `merge_scope_data` uses it to
/// skip a `to_list`-then-reinsert merge entirely.
def HashMap.lists_all_empty {K V : Type} (ls : List (List (Pair K V))) : Bool :=
    match ls {
        List.empty => true,
        List.cons l rest => if List.is_empty l then HashMap.lists_all_empty rest else false
    }

def HashMap.inners_all_empty {K V : Type} (inners : List (Bucket16 (List (Pair K V)))) : Bool :=
    match inners {
        List.empty => true,
        List.cons inner rest =>
            if HashMap.lists_all_empty (Bucket16.to_list inner)
            then HashMap.inners_all_empty rest
            else false
    }

pub def HashMap.is_empty {K V : Type} (m : HashMap K V) : Bool :=
    match m {
        HashMap.map outer => HashMap.inners_all_empty (Bucket16.to_list outer)
    }

/// NOTE: a generic `HashMap.insert_all [Hashable K, BOrd K] (pairs: List
/// (Pair K V)) (acc: HashMap K V) : HashMap K V` (fold-inserting `pairs`
/// into `acc`, the natural building block for a `HashMap.merge`) was
/// tried here and removed — it doesn't work. This is a *broader* form of
/// the limitation `HashMap`'s own `instance` block already documents for
/// `Map.insert` specifically: from a standalone `[Constraint]`-annotated
/// function (as opposed to directly inside an `instance ... { }` body),
/// EVERY class-method call misbehaves, not just generic `Map` dispatch —
/// confirmed empirically by bisection:
///   - Calling generic `Map.insert k v acc` from such a function raises
///     `unresolved global: Map.insert` at runtime.
///   - Calling `HashMap`'s own concrete bucket primitives instead
///     (`Hashable.hash k`, `BOrd.lt`/`BOrd.gt` — the exact calls the
///     `Map HashMap` instance's own `insert` body makes, and the
///     workaround that fixed the above) still fails, but differently:
///     a function no more complex than `match acc { HashMap.map _ =>
///     true }` plus one `Hashable.hash k` call in the same body returns
///     an under-applied `Closure` instead of its declared `Bool`, i.e.
///     the call site ends up with fewer arguments than the compiled
///     function expects — apparently from however constraint
///     dictionaries get threaded through the class-method calls, not
///     from `match` itself (a `[Constraint]`-annotated function that
///     never calls a class method, e.g. `qux` in the bisection, matches
///     `acc` against `HashMap.map _` with no issue).
///   - The exact same code, monomorphic (no `[Constraint]` list, all
///     types concrete — e.g. specialized to a single key type instead of
///     generic `K`) works with no issue, calling ordinary `Map.insert`/
///     `Map.lookup` exactly like `bench/scope_lookup.mo`'s
///     `hashmap_build`/`hashmap_lookup_range` already do successfully.
/// Net: this evaluator's class-method dispatch is reliable inside
/// `instance` bodies and inside monomorphic call sites, not inside
/// generic `[Constraint]`-annotated helper functions. Callers needing a
/// `HashMap` fold/merge should write a monomorphic version specialized
/// to their concrete key/value types (see `lang/scope.mo`'s
/// `merge_def_refs`) rather than a generic one here.
///
/// `HashMap.merge_buckets` just below takes a different, better
/// approach for the actual real-world need (`lang/module.mo`'s
/// `merge_scope_data`, merging `ScopeData.def_refs`) — it needs no
/// `[Constraint]` list at all, so it sidesteps this whole limitation
/// rather than working around it.

/// Merge two `HashMap`s bucket-by-bucket, WITHOUT re-hashing any key —
/// safe specifically because both sides already used the SAME hash
/// function to place their entries, so a key that landed in bucket `i`
/// on one side always lands in bucket `i` on the other too. `m1`'s
/// entries come FIRST in each merged bucket's list, so `m1` wins over
/// `m2` on a duplicate key (matches `HashMap.bucket_lookup`'s own
/// head-first linear scan — same "first argument wins" precedence
/// `merge_scope_data`/`list_append`'s own callers already rely on).
/// Needs no `[Hashable K, BOrd K]` constraint (unlike a `to_list`+
/// refold merge through `Map.insert`) since it never calls
/// `Hashable.hash`/`BOrd.lt`/`BOrd.gt` — just 16 `List.append` calls,
/// one per bucket, however many entries each side holds. Measurably
/// cheaper than the `to_list`+refold pattern this replaces in
/// `lang/module.mo`'s `merge_scope_data` (that pattern rebuilds the
/// WHOLE combined map via one `Map.insert`-equivalent call per entry,
/// re-walking/reallocating a bucket on every single insert; this does a
/// fixed 16 bucket-pair appends regardless of N) — see AGENTS.md's
/// performance section for the measured before/after.
pub def HashMap.merge_buckets {K V : Type} (m1 : HashMap K V) (m2 : HashMap K V) : HashMap K V :=
    match m1 {
        HashMap.map a =>
            match m2 {
                HashMap.map b =>
                    HashMap.map (Bucket16.map2 (Bucket16.map2 List.append) a b)
            }
    }
