/// Adversarial probes for `View.read` / `View.scope` soundness.
///
/// **STATUS: these tests document a LIVE soundness hole.** Six of the seven
/// attacks below typecheck with zero errors under the affine checker
/// (`check_source_diags`); the seventh (direct identity return) is caught by
/// a partial guard that does not extend to any indirect variant. The ordinary
/// checker (`monad check`) accepts ALL seven with zero errors.
///
/// The hole: `View.read (v : View A) (f : A -> B) : B` hands the payload to
/// `f` as an ORDINARY affine binder. The usage collector (`usage.mo`) has no
/// special case for `view_read` — the continuation's parameter `x : A` is
/// not classified as a borrowed view (`is_view_type` checks the binder's
/// TYPE, which is `A`, not `View A`). So when `A` is linear (e.g. `Cell I64`):
///
///   1. `View.read v (fn x => x)` unifies `B` with `A` and returns the
///      payload as an OWNED value — affine-clean, since `x` is used once.
///   2. `View A` is `Copy` regardless of `A`, so the extraction can be
///      repeated: two owned handles to one allocation -> double free.
///   3. The runtime (`view_scope_impl`, which `view_read` maps to in
///      `codegen/src/natives.mo:273`) passes `c->payload` straight to the
///      closure — no copy, no poison. The original cell still holds it.
///
/// The comment in `init/src/view.mo` claims "a `B` that mentions `A` is the
/// caller's business, not a hole this primitive opens." That is incorrect:
/// `B = A` is exactly the hole.
///
/// `Shared.read` is NOT exploitable the same way because `Shared (Cell I64)`
/// is rejected by the re-readable-container rule (`Shared` may not wrap a
/// linear type). `View (Cell I64)` has no such guard.
///
/// When the fix lands, invert every `List.is_empty diags` below to assert
/// the expected diagnostic and delete this header.
use lib::typecheck_harness {check_source_diags, diags_contain}

// ── Attack 1: identity extraction returned directly ────────────────────

/// `View.read v (fn x => x)` where `v : View (Cell I64)`, returned directly
/// from the function. The affine checker's partial guard catches THIS shape
/// (the return type is linear and derived from the view). This test pins
/// that the guard fires — the hole is that it does not fire for any of the
/// indirect variants below.
#[test]
def test_view_read_identityDirect_is_caught : IO Bool := do {
    let src : String :=
        "use init::view {View, View.read}\n"
        ++ "def bad (v : View (Cell I64)) : Cell I64 :=\n"
        ++ "  View.read v (fn x => x)\n";
    let diags <- check_source_diags src "vr_identity_direct";
    // The affine checker DOES produce a diagnostic here. Pin that it does.
    return (Bool.not (List.is_empty diags))
}

// ── Attack 2: identity extraction bound to a local (HOLE) ──────────────

/// Same extraction, but the result is bound to a `let` instead of returned
/// directly. The affine checker's guard does NOT fire here — the binder `a`
/// is an ordinary affine binder used once (freed). This is the same
/// extraction as Attack 1 with one indirection, and it sails through.
#[test]
def test_view_read_identityBound_is_accepted_HOLE : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.read}\n"
        ++ "def bad (v : View (Cell I64)) : Unit :=\n"
        ++ "  let a := View.read v (fn x => x) in\n"
        ++ "  Cell.free a\n";
    let diags <- check_source_diags src "vr_identity_bound";
    // HOLE: accepted with zero errors.
    return (List.is_empty diags)
}

// ── Attack 3: double extraction via `Copy (View A)` (HOLE) ─────────────

/// `View A` is `Copy` regardless of `A`. Two `View.read` calls with
/// identity yield two owned `Cell I64` handles to the SAME allocation.
/// Freeing both is a double free.
#[test]
def test_view_read_double_extraction_HOLE : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.read}\n"
        ++ "def bad (v : View (Cell I64)) : Unit :=\n"
        ++ "  let a := View.read v (fn x => x) in\n"
        ++ "  let b := View.read v (fn x => x) in\n"
        ++ "  let _ := Cell.free a in\n"
        ++ "  let _ := Cell.free b in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "vr_double_extract";
    // HOLE: accepted with zero errors.
    return (List.is_empty diags)
}

// ── Attack 4: nested extraction from `Cell (Cell I64)` (HOLE) ──────────

/// `Cell.view c` gives `Pair (Cell (Cell I64)) (View (Cell I64))`. The view
/// names the INNER cell. `View.read` with identity extracts the inner cell
/// as an owner while the outer cell still holds it as its payload.
#[test]
def test_view_read_nested_cell_extraction_HOLE : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.read}\n"
        ++ "def bad (c : Cell (Cell I64)) : Unit :=\n"
        ++ "  match Cell.view c {\n"
        ++ "    Pair.pair _owner v =>\n"
        ++ "      let inner := View.read v (fn x => x) in\n"
        ++ "      let _ := Cell.free inner in\n"
        ++ "      unit,\n"
        ++ "  }\n";
    let diags <- check_source_diags src "vr_nested_extract";
    // HOLE: accepted with zero errors.
    return (List.is_empty diags)
}

// ── Attack 5: `View.scope` with identity in `IO` (HOLE) ────────────────

/// `View.scope (c : Cell A) (f : A -> RawIO B) : IO B`. With `B = A` and
/// `f = fn x => IO.pure x`, the payload escapes as an owner inside `IO`.
/// The runtime `view_scope_impl` does NOT poison the cell — it only reads
/// `c->payload`. The `RawIO B` wrapper was meant to prevent this, but `B`
/// can still be `A`.
#[test]
def test_view_scope_identity_extracts_payload_HOLE : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.scope}\n"
        ++ "def bad (c : Cell (Cell I64)) : IO (Cell I64) :=\n"
        ++ "  View.scope c (fn x => IO.pure x)\n";
    let diags <- check_source_diags src "vr_scope_extract";
    // HOLE: accepted with zero errors.
    return (List.is_empty diags)
}

// ── Attack 6: store the extracted payload in a `List` (HOLE) ───────────

/// Even where the direct return is caught, storing the payload in a
/// container is the same escape and is not caught.
#[test]
def test_view_read_store_extracted_in_list_HOLE : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.read}\n"
        ++ "def bad (v : View (Cell I64)) : Unit :=\n"
        ++ "  let xs := View.read v (fn x => List.cons x List.empty) in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "vr_store_list";
    // HOLE: accepted with zero errors.
    return (List.is_empty diags)
}

// ── Attack 7: extract a `Slot Full A` (HOLE) ───────────────────────────

/// `Slot Full A` is linear with the state in the type. Extracting it via
/// `View.read` identity gives an owned full slot while the original cell
/// still holds it — two owners of one slot.
#[test]
def test_view_read_extracts_slot_HOLE : IO Bool := do {
    let src : String :=
        "use init::view {Cell, Full, Slot, View, View.read}\n"
        ++ "def bad (v : View (Slot Full I64)) : Unit :=\n"
        ++ "  let s := View.read v (fn x => x) in\n"
        ++ "  let _ := Slot.take s in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "vr_extract_slot";
    // HOLE: accepted with zero errors.
    return (List.is_empty diags)
}

// ── Attack 8: `Shared.read_with` identity on a linear payload ──────────
//
// `Shared (Cell I64)` is rejected by the re-readable-container rule before
// `Shared.read_with` is even reached. This test confirms the guard fires at
// `Shared` construction, closing the loop on the Shared API surface.

#[test]
def test_shared_read_with_linear_payload_is_caught : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "use init::shared {Shared, Shared.read_with}\n"
        ++ "def bad (s : Shared (Cell I64)) : Cell I64 :=\n"
        ++ "  Shared.read_with (fn x => x) s\n";
    let diags <- check_source_diags src "vr_shared_read_with_linear";
    // The re-readable-container rule rejects Shared (Cell I64).
    return (Bool.not (List.is_empty diags))
}
