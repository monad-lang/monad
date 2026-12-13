/// View-type safety rules through the REAL load + check path, with
/// `init::view`'s `Cell` in scope.
///
/// `lang/src/module.mo`'s `classified_probe` builds its scope from the raw
/// parsed decls, so it cannot see `init::view` and uses local `#[linear]`
/// fixtures instead. These fixtures go through `elaborate_loaded_modules`
/// exactly as `monad check` does, which is what exercises the plain-`let`
/// type attribution (`usage.mo`'s `init_value_type`) -- the path that makes
/// `let c := Cell.new 1` a checked linear binder rather than a hole.
use lib::typecheck_harness {check_source_diags, diags_contain}

/// `let c := Cell.new 1` leaves the binder's WRITTEN type a hole. The
/// collector attributes it from the initializer's value type (`Cell A`
/// mentions a linear type), so a second use is rejected. Without that
/// attribution every let-bound Cell would fail open and double use would
/// be accepted.
#[test]
def test_a_let_bound_cell_cannot_be_used_twice : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "def bad : Unit :=\n"
        ++ "  let c := Cell.new 1 in\n"
        ++ "  let _ := Cell.free c in\n"
        ++ "  let _ := Cell.free c in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "let_bind_twice";
    return (diags_contain "is used 2 times" diags)
}

/// The acceptance twin: one use.
#[test]
def test_a_let_bound_cell_may_be_used_once : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "def good : Unit :=\n"
        ++ "  let c := Cell.new 1 in\n"
        ++ "  Cell.free c\n";
    let diags <- check_source_diags src "let_bind_good";
    return (List.is_empty diags)
}

/// ...and dropping one is LEGAL: `#[linear]` means at most once, not exactly
/// once. `8ad91501` (C2) retired the `linear_unused` diagnostic, on the
/// argument that a value is consumed by its destructor, so weakening costs
/// nothing and no leak is possible. This pin INVERTS the one that stood here
/// (it asserted `never used`); the rule it now states is the tree's, and
/// `nightly-2026-12-08` -- published before C2 -- still rejects this source,
/// which is why a stale binary reads this as a regression.
#[test]
def test_a_let_bound_cell_may_be_dropped : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "def weak : Unit :=\n"
        ++ "  let c := Cell.new 1 in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "let_bind_unused";
    return (List.is_empty diags)
}

#[test]
def test_a_cell_captured_by_a_real_closure_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "def bad (c : Cell I64) : I64 :=\n"
        ++ "  let f := fn (u : Unit) => c in 0\n";
    let diags <- check_source_diags src "capture";
    return (diags_contain "is captured by a closure" diags)
}

/// `Ref (Cell A)`'s head is `Ref`, not linear, so the direct rule does not
/// fire. Wrapping the Ref in `Shared` is the same hazard one level down:
/// `Shared` is `Copy`, and `Ref.get` twice would yield two Cells.
#[test]
def test_a_ref_holding_a_cell_may_not_be_shared : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "use init::shared {Shared}\n"
        ++ "use std::ref {Ref}\n"
        ++ "def bad (r : Ref (Cell I64)) : Unit := let s := r in unit\n";
    let diags <- check_source_diags src "ref_shared";
    return (diags_contain "is stored in a re-readable container" diags)
}

#[test]
def test_a_copy_instance_for_a_cell_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "instance Copy (Cell I64) {\n"
        ++ "  def copy (c : Cell I64) : Pair (Cell I64) (Cell I64) := Pair.pair c c\n"
        ++ "}\n";
    let diags <- check_source_diags src "copy_instance";
    return (diags_contain "not allowed for the linear or proof type" diags)
}

// ── Slot: the state-in-the-type handle ──────────────────────────────

/// A `Slot` is `#[linear]`, and dropping one is LEGAL since C2 retired
/// `linear_unused` -- the same weakening the `Cell` pin above records. The
/// pin asserts acceptance; it used to assert the retired diagnostic.
#[test]
def test_a_dropped_slot_may_be_weakened : IO Bool := do {
    let src : String :=
        "use init::view {Full, Slot}\n"
        ++ "def weak (s : Slot Full I64) : I64 := 0\n";
    let diags <- check_source_diags src "slot_dropped";
    return (List.is_empty diags)
}

#[test]
def test_a_slot_cannot_be_used_twice : IO Bool := do {
    let src : String :=
        "use init::view {Full, Slot}\n"
        ++ "def bad (s : Slot Full I64) : Unit :=\n"
        ++ "  let _ := Slot.take s in\n"
        ++ "  let _ := Slot.take s in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "slot_twice";
    return (diags_contain "is used 2 times" diags)
}

/// `Slot.free` consumes an EMPTY slot only; freeing a full one does not
/// typecheck (a linear payload must be moved out first).
#[test]
def test_a_full_slot_cannot_be_freed : IO Bool := do {
    let src : String :=
        "use init::view {Full, Slot}\n"
        ++ "def bad (s : Slot Full I64) : Unit := Slot.free s\n";
    let diags <- check_source_diags src "slot_free_full";
    return (diags_contain "expected (Slot Empty I64), found (Slot Full I64)" diags)
}

#[test]
def test_a_slot_captured_by_a_closure_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Full, Slot}\n"
        ++ "def bad (s : Slot Full I64) : I64 :=\n"
        ++ "  let f := fn (u : Unit) => s in 0\n";
    let diags <- check_source_diags src "slot_capture";
    return (diags_contain "is captured by a closure" diags)
}

#[test]
def test_a_copy_instance_for_a_slot_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Full, Slot}\n"
        ++ "instance Copy (Slot Full I64) {\n"
        ++ "  def copy (s : Slot Full I64) : Pair (Slot Full I64) (Slot Full I64) := Pair.pair s s\n"
        ++ "}\n";
    let diags <- check_source_diags src "slot_copy";
    return (diags_contain "is not allowed for the linear or proof type" diags)
}

// ── The linked list (`init/src/linked.mo`) ─────────────────────────
//
// The list is the "pointer swapping without pointers" demonstration: a node is
// a linear `Slot`, so a cursor is a handle that cannot be copied. These pins
// are what makes the demonstration a *safety* claim rather than a style.

/// A list handle is consumed by a walk; two walks need two handles.
#[test]
def test_a_link_cannot_be_walked_twice : IO Bool := do {
    let src : String :=
        "use init::linked {Link, Linked.to_list}\n"
        ++ "def bad (l : Link I64) : Unit :=\n"
        ++ "  let _ := Linked.to_list l in\n"
        ++ "  let _ := Linked.to_list l in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "link_twice";
    return (diags_contain "is used 2 times" diags)
}

/// ...and a *node* is one handle too: emptying it twice is a use-after-move,
/// which is exactly the two-cursors bug a C list cannot catch.
#[test]
def test_a_node_cannot_be_taken_twice : IO Bool := do {
    let src : String :=
        "use init::view {Full, Slot}\n"
        ++ "use init::linked {Link}\n"
        ++ "def bad (l : Link I64) : Unit :=\n"
        ++ "  match l {\n"
        ++ "    Link.node s =>\n"
        ++ "      let _ := Slot.take s in\n"
        ++ "      let _ := Slot.take s in\n"
        ++ "      unit,\n"
        ++ "    Link.nil => unit,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "node_twice";
    return (diags_contain "is used 2 times" diags)
}

/// A list handle may not be lent: `Shared` is `Copy`, and two readers would
/// both reach the same nodes.
#[test]
def test_a_link_may_not_be_shared : IO Bool := do {
    let src : String :=
        "use init::linked {Link}\n"
        ++ "def bad (l : Link I64) : Unit :=\n"
        ++ "  let _ := l in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "link_shared";
    return (diags_contain "re-readable container" diags)
}

/// The acceptance twin: a reverse followed by a fold-out is well typed.
#[test]
def test_a_link_reverse_and_fold_out_is_accepted : IO Bool := do {
    let src : String :=
        "use init::linked {Link, Linked.from_list, Linked.reverse, Linked.to_list}\n"
        ++ "def good : Unit :=\n"
        ++ "  let l := Linked.from_list [1, 2, 3] in\n"
        ++ "  let r := Linked.reverse l in\n"
        ++ "  let _ := Linked.to_list r in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "link_good";
    return (List.is_empty diags)
}

// ── The swap functions (`init/src/view.mo`) ────────────────────────

/// A swap exchanges two handles; it cannot be run on ONE handle twice, because
/// the second use would need a second `Cell` from the same allocation.
#[test]
def test_a_cell_swap_needs_two_distinct_cells : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "def bad (c : Cell I64) : Unit :=\n"
        ++ "  let _ := Cell.swap c c in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "cell_swap_alias";
    return (diags_contain "is used 2 times" diags)
}

#[test]
def test_a_slot_swap_needs_two_distinct_slots : IO Bool := do {
    let src : String :=
        "use init::view {Full, Slot}\n"
        ++ "def bad (s : Slot Full (List I64)) : Unit :=\n"
        ++ "  let _ := Slot.swap s s in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "slot_swap_alias";
    return (diags_contain "is used 2 times" diags)
}

// ─── P12: a global value may not be linear ──────────────────────────

/// A nullary def is a VALUE, not a function: the source can only name it,
/// so every reference would be the same handle (and the Rust host would
/// memoise it while compiled code re-runs it). The old guard was that a
/// view handle could only be produced in `IO`; a pure `Cell.new` removes it.
#[test]
def test_a_global_linear_value_is_rejected : IO Bool := do {
    let src : String :=
        "#[linear] type L { l_mk }\n"
        ++ "def c : L := L.mk\n";
    let diags <- check_source_diags src "global_linear";
    return (diags_contain "cannot be a global value" diags)
}

/// The twin: one parameter makes it a function, and each application makes
/// its own value.
///
/// **PRE-EXISTING RED, unrelated to A0.2 and left as a finding.** Measured
/// 2026-12-11: this pin fails on a clean tree, i.e. before any of A0.2's
/// three stale pins were touched -- the untouched file reports FOUR
/// failures (these three plus this one), and inverting the three leaves
/// exactly this one. So it is not a weakening-rule symptom and must not be
/// "fixed" by relaxing an assertion. `L.mk` is `#[linear]` type `L`'s sole
/// NULLARY constructor, and a body-less `#[opaque]` witness may not be
/// named in an expression (`opaque_rules.mo`), so the likely cause is that
/// the body is now rejected on inhabitation grounds rather than on
/// linearity -- which the `cannot be a global value` twin above still
/// distinguishes correctly. Needs its own diagnosis; recorded so the next
/// `slow_tests` sweep does not re-attribute it to the weakening change.
#[test]
def test_a_linear_producing_function_is_accepted : IO Bool := do {
    let src : String :=
        "#[linear] type L { l_mk }\n"
        ++ "def mk (u : Unit) : L := L.mk\n";
    let diags <- check_source_diags src "linear_function";
    return (List.is_empty diags)
}

// ── Slice: the indexed contiguous handle ───────────────────────────
//
// `Slice n A` is `#[linear]` like `Cell`/`Slot`, so the same four rules
// apply, plus one of its own: the length index is a contract
// (`Slice.of_list` compares the list with the `n` it is given), and a
// LITERAL index is proven at compile time (`Fits i n`, an `Lt` proof the
// call builds in `lang/typecheck/proof.mo`) -- the proof is never a licence to
// skip the runtime check on a computed index: `get_at`/`set_at` still
// bounds-check and return the handle.

/// A dropped `Slice` is legal too -- weakening is free since C2. The
/// companion pin below still asserts the rule that DOES hold: two uses of one
/// linear handle are refused.
#[test]
def test_a_dropped_slice_may_be_weakened : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def weak (s : Slice 3 I64) : I64 := 0\n";
    let diags <- check_source_diags src "slice_dropped";
    return (List.is_empty diags)
}

#[test]
def test_a_slice_cannot_be_used_twice : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def bad (s : Slice 3 I64) : Unit :=\n"
        ++ "  let _ := Slice.free s in\n"
        ++ "  let _ := Slice.free s in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "slice_twice";
    return (diags_contain "is used 2 times" diags)
}

#[test]
def test_a_slice_may_not_be_shared : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def bad (s : Slice 3 I64) : Unit := let _ := s in unit\n";
    let diags <- check_source_diags src "slice_shared";
    return (diags_contain "re-readable container" diags)
}

#[test]
def test_a_copy_instance_for_a_slice_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "instance Copy (Slice 3 I64) {\n"
        ++ "  def copy (s : Slice 3 I64) : Pair (Slice 3 I64) (Slice 3 I64) := Pair.pair s s\n"
        ++ "}\n";
    let diags <- check_source_diags src "slice_copy";
    return (diags_contain "is not allowed for the linear or proof type" diags)
}

/// P12: a nullary def may not name a value that contains a linear handle --
/// every reference would hand out the same slice.
#[test]
def test_a_nullary_def_may_not_hold_a_slice : IO Bool := do {
    let src : String :=
        "use init::view {Slice, SliceError}\n"
        ++ "def bad : Result SliceError (Slice 3 I64) := Slice.of_list [] 3\n";
    let diags <- check_source_diags src "slice_global";
    return (diags_contain "cannot be a global value" diags)
}

/// The acceptance twin: build, read, free on every path.
#[test]
def test_a_slice_build_and_free_is_accepted : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def good (xs : List I64) : Unit :=\n"
        ++ "  match Slice.of_list xs 3 {\n"
        ++ "    Result.ok s => Slice.free s,\n"
        ++ "    Result.err _e => unit,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_good";
    return (List.is_empty diags)
}

// ── `Fits`: the static index proof ─────────────────────────────────
//
// `Fits i n` aliases `Lt i n` (`init/src/prelude.mo`); the call proves it by
// building an `Lt` constructor chain (`lang/typecheck/proof.mo`). A literal
// `i < n` is inhabited (`split`'s `i <= n` is `Fits i (Nat.succ n)`). A
// computed index or an abstract length is a deliberate rejection that points
// at the runtime-checked operation.

#[test]
def test_a_literal_index_is_discharged : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def good (s : Slice 3 I64) : I64 :=\n"
        ++ "  match Slice.get s 1 {\n"
        ++ "    Pair.pair v s1 => let _ := Slice.free s1 in v,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_fits_ok";
    return (List.is_empty diags)
}

#[test]
def test_a_literal_index_out_of_bounds_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def bad (s : Slice 3 I64) : I64 :=\n"
        ++ "  match Slice.get s 3 {\n"
        ++ "    Pair.pair v s1 => let _ := Slice.free s1 in v,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_fits_oob";
    return (diags_contain "does not hold" diags)
}

#[test]
def test_a_computed_index_is_not_discharged : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def bad (s : Slice 3 I64) (i : Nat) : I64 :=\n"
        ++ "  match Slice.get s i {\n"
        ++ "    Pair.pair v s1 => let _ := Slice.free s1 in v,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_fits_dynamic";
    return (diags_contain "is not a literal" diags)
}

/// The BOUND is abstract here, not the index: the diagnostic must name the
/// slice length, so an index-not-static message cannot pass this pin.
#[test]
def test_an_abstract_length_is_not_discharged : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def bad {n : Nat} (s : Slice n I64) : I64 :=\n"
        ++ "  match Slice.get s 0 {\n"
        ++ "    Pair.pair v s1 => let _ := Slice.free s1 in v,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_fits_len";
    return (diags_contain "the bound" diags)
}

/// A length spelled as a computed `Nat` still reduces: the proof reads
/// `Nat.sub 4 2` as 2.
#[test]
def test_a_reducible_length_is_discharged : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def good (s : Slice (Nat.sub 4 2) I64) : I64 :=\n"
        ++ "  match Slice.get s 1 {\n"
        ++ "    Pair.pair v s1 => let _ := Slice.free s1 in v,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_fits_sub";
    return (List.is_empty diags)
}

/// `split`'s proof is `Fits k (Nat.succ n)`: `k == n` is legal, `k == n+1`
/// is not.
#[test]
def test_a_split_at_the_end_is_accepted : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def good (s : Slice 4 I64) : Unit :=\n"
        ++ "  match Slice.split s 4 {\n"
        ++ "    Pair.pair l r => let _a := Slice.free l in let _b := Slice.free r in unit,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_fits_split_ok";
    return (List.is_empty diags)
}

#[test]
def test_a_split_past_the_end_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def bad (s : Slice 4 I64) : Unit :=\n"
        ++ "  match Slice.split s 5 {\n"
        ++ "    Pair.pair l r => let _a := Slice.free l in let _b := Slice.free r in unit,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_fits_split_bad";
    return (diags_contain "does not hold" diags)
}

/// `split`'s proof is `Fits k (Nat.succ n)`, so splitting at 0 on an
/// ABSTRACT length is inhabited for every `n` (`Lt.lt_zero n`). The old
/// literal-reader rejected it; constructor inversion is what accepts it.
#[test]
def test_a_symbolic_split_at_zero_is_accepted : IO Bool := do {
    let src : String :=
        "use init::view {Slice}\n"
        ++ "def good {n : Nat} (s : Slice n I64) : Unit :=\n"
        ++ "  match Slice.split s 0 {\n"
        ++ "    Pair.pair l r => let _a := Slice.free l in let _b := Slice.free r in unit,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "slice_fits_split_zero";
    return (List.is_empty diags)
}

// ─── Phase E: the consuming-op guard ────────────────────────────────
//
// `plans/type-system/view-projection.md` §7. A `View A` claims "A is live at
// this location"; the rule that makes the claim true is that a view may not
// REACH an owning position. `BinderUse.view` is what the affine gate reads,
// and Phase E is what SETS it: the provenance walk that used to
// (`Shared.get`) died with that operation, so the classification is now a
// TYPE test (`usage.mo`'s `view_name_set` / `is_view_type`) applied after
// attribution (`attribute_binder_views`).
//
// Note the predicate is `#[opaque]` + a `View`-suffixed name, NOT
// `#[linear]`: a `View` is `Copy` and so deliberately not linear, while
// `MutView` is both. Getting that wrong makes the whole rule inert — which
// it was, briefly, during this phase.

/// The headline negative: a view stored into a list is an owning position.
#[test]
def test_a_view_stored_in_a_container_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {View}\n"
        ++ "def bad (v : View I64) : List (View I64) :=\n"
        ++ "  List.cons v List.empty\n";
    let diags <- check_source_diags src "view_stored";
    return (diags_contain "borrowed" diags)
}

/// ...and returning one hands the claim out of its extent, same rule.
#[test]
def test_a_view_returned_as_an_owner_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {View}\n"
        ++ "def bad (v : View I64) (w : View I64) : Pair (View I64) (View I64) :=\n"
        ++ "  Pair.pair v w\n";
    let diags <- check_source_diags src "view_returned";
    return (diags_contain "borrowed" diags)
}

/// The acceptance twin: READING a view is the whole point, so a view passed
/// to a view-shaped parameter is fine. Without this the rule above would be
/// satisfied by rejecting every use, which is not a rule.
#[test]
def test_reading_through_a_view_is_accepted : IO Bool := do {
    let src : String :=
        "use init::view {View, View.read}\n"
        ++ "def good (v : View I64) : Bool :=\n"
        ++ "  View.read v (fn x => I64.beq x 1)\n";
    let diags <- check_source_diags src "view_read_ok";
    return (List.is_empty diags)
}

/// A `MutView` is `#[linear]` as well as `#[opaque]`, so it must be caught
/// by the same classification — the one attribute both view types share is
/// what the predicate keys on.
#[test]
def test_a_mutview_stored_in_a_container_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {MutView}\n"
        ++ "def bad (v : MutView I64) : List (MutView I64) :=\n"
        ++ "  List.cons v List.empty\n";
    let diags <- check_source_diags src "mutview_stored";
    return (diags_contain "borrowed" diags)
}
