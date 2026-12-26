/// Adversarial probes for the `View`/`Shared` read surface.
///
/// **STATUS: these tests pin the HOLES CLOSED.** Every probe below was
/// ACCEPTED with zero errors before the `view-read-map.md` migration; each one
/// now asserts the diagnostic that rejects it. The header this file used to
/// carry documented the opposite (it listed seven accepted attacks and said the
/// seventh was caught by a partial guard).
///
/// The holes, and what closed them:
///
///   1. `View.read (v : View A) (f : A -> B) : B` was an ELIMINATION: it handed
///      the payload to `f` as an ordinary affine binder and returned a bare `B`,
///      so `View.read v (fn x => x)` extracted the payload as an OWNER. `View A`
///      is `Copy` regardless of `A`, so two calls gave two owners of one
///      allocation. **Closed by deleting `View.read` entirely.**
///
///   2. `View.scope (c : Cell A) (f : A -> RawIO B) : IO B` had the same shape in
///      `IO` clothing, and the `Cell` was still usable afterwards (the runtime
///      never poisoned it). **Closed by replacing it with `View.scope_with
///      [Copy B]`, which wraps the result in a fresh `View B` and returns the
///      consuming handle.**
///
///   3. `Shared.read (s : Shared A) (f : A -> B) : B` returned a bare `B` too.
///      The re-readable-container rule rejects `Shared` over a *linear* payload,
///      but not over a `List`, a map or a struct: `Shared.read s (fn xs => xs)`
///      twice on a `Shared (List I64)` produced two owning aliases. **Closed in
///      two steps: first the `[Copy B]` gate, then DELETION once every call site
///      moved onto `Shared.read_with`/`Shared.with_view` (the general read, which
///      hands out the `View` and never an owner).**
///
/// Each test below states which of the three it pins.
use lib::typecheck_harness {check_source_diags, diags_contain}

// ── Probe 1: the deleted elimination, in its direct form ────────────────

/// `View.read` no longer exists, so the extraction cannot even be named. This
/// probe pins the DELETION (the load fails on the `use` line) rather than a
/// typing rule, which is stronger: there is no spelling of the hole left.
#[test]
def test_view_read_is_gone : IO Bool := do {
    let src : String :=
        "use init::view {View, View.read}\n"
        ++ "def bad (v : View (Cell I64)) : Cell I64 :=\n"
        ++ "  View.read v (fn x => x)\n";
    let diags <- check_source_diags src "vr_read_gone";
    return (Bool.not (List.is_empty diags))
}

// ── Probe 2: the extraction bound to a local, which defeated the affine guard ─

/// The old affine checker caught the DIRECT identity return but not this one,
/// so this is the shape the hole actually lived in. It is rejected now because
/// the callee does not exist.
#[test]
def test_view_read_identityBound_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.read}\n"
        ++ "def bad (v : View (Cell I64)) : Unit :=\n"
        ++ "  let a := View.read v (fn x => x) in\n"
        ++ "  Cell.free a\n";
    let diags <- check_source_diags src "vr_read_identity_bound";
    return (Bool.not (List.is_empty diags))
}

// ── Probe 3: double extraction, which `Copy (View A)` licensed ───────────

/// `View A` is `Copy` regardless of `A`, so before the migration two
/// extractions of one view gave two owned `Cell I64` handles to ONE allocation
/// and freeing both was a double free. Now `View.read` is gone.
#[test]
def test_view_double_extraction_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.read}\n"
        ++ "def bad (v : View (Cell I64)) : Unit :=\n"
        ++ "  let a := View.read v (fn x => x) in\n"
        ++ "  let b := View.read v (fn x => x) in\n"
        ++ "  let _ := Cell.free a in\n"
        ++ "  let _ := Cell.free b in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "vr_double_extract";
    return (Bool.not (List.is_empty diags))
}

// ── Probe 4: nested extraction from `Cell (Cell I64)` ────────────────────

/// `Cell.view c` gives `Pair (Cell (Cell I64)) (View (Cell I64))`; the view
/// names the INNER cell, which the old `View.read` identity handed out as an
/// owner while the outer cell still held it.
#[test]
def test_view_nested_cell_extraction_is_rejected : IO Bool := do {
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
    return (Bool.not (List.is_empty diags))
}

// ── Probe 5: `View.scope`'s `IO`-clothed elimination ─────────────────────

/// `View.scope` no longer exists. Its replacement is `View.scope_with
/// [Copy B]`, whose result is a `View B` -- so even when it is applicable the
/// payload comes back wrapped.
#[test]
def test_view_scope_identity_extracts_payload_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.scope}\n"
        ++ "def bad (c : Cell (Cell I64)) : IO (Cell I64) :=\n"
        ++ "  View.scope c (fn x => IO.pure x)\n";
    let diags <- check_source_diags src "vr_scope_extract";
    return (Bool.not (List.is_empty diags))
}

/// The replacement's own gate: `View.scope_with` is `[Copy B]`, so extracting a
/// linear payload as the RESULT is untypeable even though the def exists.
#[test]
def test_view_scope_with_linear_result_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.scope_with}\n"
        ++ "def bad (c : Cell (Cell I64))\n"
        ++ "    : Pair (View (Cell I64)) (Cell (Cell I64)) :=\n"
        ++ "  View.scope_with c (fn x => x)\n";
    let diags <- check_source_diags src "vr_scope_with_linear";
    return (Bool.not (List.is_empty diags))
}

// ── Probe 6: storing the extracted payload in a container ───────────────

/// A container is the same escape as a return, and the old affine guard did not
/// follow it. Rejected now because the callee does not exist.
#[test]
def test_view_read_store_extracted_in_list_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.read}\n"
        ++ "def bad (v : View (Cell I64)) : Unit :=\n"
        ++ "  let xs := View.read v (fn x => List.cons x List.empty) in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "vr_store_list";
    return (Bool.not (List.is_empty diags))
}

// ── Probe 7: extracting a `Slot Full A` ─────────────────────────────────

/// `Slot Full A` is linear with its state in the type; the old identity
/// extraction gave an owned full slot while the cell still held it.
#[test]
def test_view_read_extracts_slot_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell, Full, Slot, View, View.read}\n"
        ++ "def bad (v : View (Slot Full I64)) : Unit :=\n"
        ++ "  let s := View.read v (fn x => x) in\n"
        ++ "  let _ := Slot.take s in\n"
        ++ "  unit\n";
    let diags <- check_source_diags src "vr_extract_slot";
    return (Bool.not (List.is_empty diags))
}

// ── Probe 8: the `Shared` side ───────────────────────────────────────────

/// `Shared (Cell I64)` is rejected by the re-readable-container rule before any
/// read is reached. The rule is DEEP: it also catches
/// `Shared (List (Cell I64))`, which was measured as part of this migration.
#[test]
def test_shared_linear_payload_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "use init::shared {Shared, Shared.read_with}\n"
        ++ "def bad (s : Shared (Cell I64)) : Cell I64 :=\n"
        ++ "  Shared.read_with (fn x => x) s\n";
    let diags <- check_source_diags src "vr_shared_linear";
    return (Bool.not (List.is_empty diags))
}

/// The same rule at one level of nesting.
#[test]
def test_shared_nested_linear_payload_is_rejected : IO Bool := do {
    let src : String :=
        "use init::view {Cell}\n"
        ++ "use init::shared {Shared}\n"
        ++ "def bad (s : Shared (List (Cell I64))) : I64 := 0i64\n";
    let diags <- check_source_diags src "vr_shared_nested_linear";
    return (Bool.not (List.is_empty diags))
}

// ── Probe 9: the live `Shared.read` hole, now deleted ───────────────────

/// This is the probe that mattered most, and the one the old header got wrong.
/// It claimed `Shared.read` was "NOT exploitable the same way" as `View.read`
/// because the container rule rejects `Shared (Cell I64)`. It is not exploitable
/// for a LINEAR payload -- but `Shared (List I64)` is a perfectly legal handle
/// over a non-`Copy` payload, and `Shared.read s (fn xs => xs)` twice gave two
/// owning aliases of one list. Measured ACCEPTED with 0 errors before this
/// migration.
///
/// `Shared.read` is now DELETED, not merely gated: the identity extraction has
/// no spelling at all, so this probe pins a load failure on the `use` line.
#[test]
def test_shared_read_is_gone : IO Bool := do {
    let src : String :=
        "use init::shared {Shared, Shared.read}\n"
        ++ "def two (s : Shared (List I64)) : Pair (List I64) (List I64) :=\n"
        ++ "  Pair.pair (Shared.read s (fn xs => xs)) (Shared.read s (fn xs => xs))\n";
    let diags <- check_source_diags src "vr_shared_read_gone";
    return (Bool.not (List.is_empty diags))
}

/// The `read_with` spelling of the same probe, so the gate is pinned on the def
/// the migration rewrote every call site onto.
#[test]
def test_shared_read_with_identity_on_non_copy_payload_is_rejected : IO Bool := do {
    let src : String :=
        "use init::shared {Shared, Shared.read_with}\n"
        ++ "def two (s : Shared (List I64)) : Pair (List I64) (List I64) :=\n"
        ++ "  Pair.pair (Shared.read_with (fn xs => xs) s) (Shared.read_with (fn xs => xs) s)\n";
    let diags <- check_source_diags src "vr_shared_read_with_identity";
    return (Bool.not (List.is_empty diags))
}

// ── Positive controls: what MUST still work ─────────────────────────────

/// The `[Copy B]` gate is a gate, not a wall: reading a `Copy` value out of a
/// non-`Copy` payload is the whole point, and must be accepted.
#[test]
def test_shared_read_with_copy_scalar_is_accepted : IO Bool := do {
    let src : String :=
        "use init::shared {Shared, Shared.read_with}\n"
        ++ "def good (s : Shared (List I64)) : I64 :=\n"
        ++ "  Shared.read_with (fn xs => List.length xs) s\n";
    let diags <- check_source_diags src "vr_shared_read_with_ok";
    return (List.is_empty diags)
}

/// `Shared.with_view` is the general read and is sound for EVERY payload,
/// because it hands out the `View` and never an owner.
#[test]
def test_shared_with_view_is_accepted_for_any_payload : IO Bool := do {
    let src : String :=
        "use init::shared {Shared, Shared.with_view}\n"
        ++ "use init::view {View, View.read_with}\n"
        ++ "def good (s : Shared (List I64)) : I64 :=\n"
        ++ "  Shared.with_view s (fn v => View.read_with (fn xs => List.length xs) v)\n";
    let diags <- check_source_diags src "vr_shared_with_view_ok";
    return (List.is_empty diags)
}

/// `View.map` transforms a LINEAR payload without ever extracting it: the result
/// is a `View B`, so `B = A` is still wrapped and still sound.
#[test]
def test_view_map_linear_payload_is_accepted : IO Bool := do {
    let src : String :=
        "use init::view {Cell, View, View.map}\n"
        ++ "def good (v : View (Cell I64)) : View (Cell I64) :=\n"
        ++ "  View.map (fn x => x) v\n";
    let diags <- check_source_diags src "vr_map_linear_ok";
    return (List.is_empty diags)
}
