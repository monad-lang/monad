/// Pins on Monad's LINEAR fragment: one per measured gap between "linear
/// logic" and what the checker actually enforces.
///
/// Each pin asserts the CURRENT (unsound) behaviour, in the shape the
/// memory-rules conformance suite uses: the day the rule lands, the assertion
/// fails and names the inversion to make. A pin that asserted the DESIRED
/// behaviour would fail from the day it was written and be deleted or
/// `#[ignore]`d, which is how a soundness list rots.
///
/// Why source-level and not `harness.mo`'s term-level `rejected`: the affine
/// rule runs on the DECLARATION WALK (`module.mo`'s classified check), not
/// inside `type_check`, so a hand-built `Term` never reaches it. These pins
/// go through `check_file_cached_from_source_ranged` -- the real elaboration
/// + per-declaration walk `monad check` uses -- exactly as
/// `proofs/src/checker/data_props.mo` does.
///
/// The four gaps, in the order they appear below:
///
/// 1. **Weakening is free (C2).** A `#[linear]` binder never used is legal,
///    so "exactly once" is really "at most once". This is DELIBERATE
///    (`8ad91501`, and `ownership-regions-memory` O4 depends on it), so this
///    pin is documentation of a decision rather than a bug -- it is here so
///    the decision cannot be reversed by accident.
/// 2. **`⊗`-elimination may discard a component.** `A ⊗ B ⊸ A` is not a
///    linear-logic theorem, yet it type-checks, which makes `Ten`
///    indistinguishable from `&`.
/// 3. **Linearity does not propagate through a struct FIELD.** A struct
///    holding a `#[linear]` value is affine, so it can be dropped -- a leak
///    that `#[linear]` reads as prevented.
/// 4. **`0` has no eliminator.** `match z { }` is a parse error.
use lang::module {
    Diagnostic, check_file_cached_from_source_ranged, diagnostic_message,
    module_info_cache_empty, ranged_file_diagnostics,
}
use std::path {Path}
use std::process {exec_cmd, process_id}
use std::test {Test.write_fixture}
open IO {println}

#[terminating]
def messages_of (ds : List Diagnostic) : List String :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (diagnostic_message d) (messages_of rest),
    }

#[terminating]
def joined (msgs : List String) : String :=
    match msgs {
        List.empty => "",
        List.cons m rest => String.concat m (String.concat "\n  " (joined rest)),
    }

/// Is `needle` a substring of any diagnostic?
#[terminating]
def any_contains (needle : String) (msgs : List String) : Bool :=
    match msgs {
        List.empty => false,
        List.cons m rest => String.contains m needle || any_contains needle rest,
    }

def probe_dir : String := "/tmp/monad_linear_props_" ++ I64.to_string process_id

/// A UNIQUE path per probe, and that is not tidiness: the whole suite shares
/// one process, and a shared path lets a previous test's result be read back
/// for the next fixture. Measured 2026-12-11 -- with one path for every
/// probe, `test_falsity_has_no_eliminator` saw a predecessor's diagnostics
/// and the pin failed while the source was in fact rejected.
def probe_path (tag : String) : String :=
    String.concat probe_dir (String.concat "/probe_" (String.concat tag ".mo"))

#[partial]
def diagnostics_for (tag : String) (src : String) : IO (List String) := do {
    let _mk <- exec_cmd "mkdir" ["-p", probe_dir];
    let p : String := probe_path tag;
    let _w <- Test.write_fixture (Path.path p) src;
    let checked <- check_file_cached_from_source_ranged module_info_cache_empty p src false;
    return (messages_of (ranged_file_diagnostics checked))
}

/// Did the checker accept this source outright?
def accepted (tag : String) (src : String) : IO Bool := do {
    let ds <- diagnostics_for tag src;
    match ds {
        List.empty => return true,
        List.cons d rest => do {
            println ("UNEXPECTED (this pin asserts ACCEPTANCE):\n  " ++ d);
            return false
        },
    }
}

/// The fixture's own declarations, so a probe never depends on the ambient
/// prelude for anything but `I64`/`String`.
def connectives : String :=
    "#[linear] type Ten A B { ten (fst : A) (snd : B) }\n"
    ++ "#[linear] type One { one }\n"

// ── Gap 1: weakening is free (C2, deliberate) ────────────────────────

/// A `#[linear]` binder that is never used is ACCEPTED. This is C2's
/// decision, stated as a test: a linear value is consumed by its destructor
/// whether or not the program mentions it, so weakening costs nothing.
///
/// It is the single fact that makes the system AFFINE rather than linear,
/// and `docs/src/linear-types.md` still says the opposite at the time of
/// writing -- see `plans/type-system/linear-logic.md` L1.
#[test]
def test_linear_weakening_is_free : IO Bool := do {
    let src : String := connectives ++ "def drop_it (p : Ten I64 I64) : I64 := 7\n";
    accepted "weaken" src
}

// ── Gap 2: `⊗`-elimination may discard a component ───────────────────

/// `A ⊗ B ⊸ A` is NOT a linear-logic theorem -- it discards `B` -- but the
/// checker accepts it, because `B`'s binder is affine and weakening is free
/// (gap 1). That makes `Ten` behave like additive conjunction `&`, which is
/// why this module declares no separate `And` type.
///
/// Inverting this pin is what would give the module a real `⊗`.
#[test]
def test_tensor_projection_is_currently_accepted : IO Bool := do {
    let src : String := connectives
        ++ "def fst_only (p : Ten I64 String) : I64 := match p { Ten.ten a _ => a }\n";
    accepted "project" src
}

/// The control, and the reason the pin above is about WEAKENING rather than
/// about `match` being unchecked: the same elimination that USES both
/// components is accepted for the right reason. A rule that broke `ten_elim`
/// would break this too.
#[test]
def test_tensor_elimination_using_both_is_accepted : IO Bool := do {
    let src : String := connectives
        ++ "def both (p : Ten I64 I64) : I64 := match p { Ten.ten a b => I64.add a b }\n";
    accepted "both" src
}

// ── Gap 3: linearity does not propagate through a field ──────────────

/// A struct whose field is `#[linear]` is itself merely AFFINE, so it can be
/// dropped and its linear payload leaked. `#[linear]` reads as "this value
/// must be consumed"; a container that hides one silently drops the
/// obligation.
///
/// This is the gap with a real cost: it is what keeps `#[linear]` from being
/// transitive, and therefore what keeps a user-defined handle from being
/// safe by construction.
#[test]
def test_a_struct_hiding_a_linear_value_may_be_dropped : IO Bool := do {
    let src : String := connectives
        ++ "struct Holder { h : Ten I64 I64 }\n"
        ++ "def leak (x : Holder) : I64 := 7\n";
    accepted "leak" src
}

/// The control: TWO uses of the struct IS caught, so the rule is not simply
/// absent -- it counts the container's binders and does not look inside.
#[test]
def test_a_struct_with_a_linear_field_cannot_be_duplicated : IO Bool := do {
    let src : String := connectives
        ++ "struct Holder { h : Ten I64 I64 }\n"
        ++ "def dup (x : Holder) (k : Holder -> I64) : I64 := I64.add (k x) (k x)\n";
    let ds <- diagnostics_for "holder_dup" src;
    return (any_contains "is used 2 times" ds)
}

// ── What IS enforced, so the gaps above stay in context ──────────────

/// Contraction of a linear binder is refused. This is the rule that DOES
/// work, and the reason the connective types are worth having at all.
#[test]
def test_linear_contraction_is_rejected : IO Bool := do {
    let src : String := connectives
        ++ "def dup (p : Ten I64 I64) (k : Ten I64 I64 -> I64) : I64 :=\n"
        ++ "  I64.add (k p) (k p)\n";
    let ds <- diagnostics_for "contract" src;
    return (any_contains "is used 2 times" ds)
}

/// A `Copy` instance for a `#[linear]` carrier is refused, so no implicit
/// route to unrestricted use can be declared.
#[test]
def test_a_copy_instance_for_a_tensor_is_rejected : IO Bool := do {
    let src : String := connectives
        ++ "instance Copy (Ten I64 I64) {\n"
        ++ "  def copy (p : Ten I64 I64) : Pair (Ten I64 I64) (Ten I64 I64) := Pair.pair p p\n"
        ++ "}\n";
    let ds <- diagnostics_for "copy_inst" src;
    return (any_contains "not allowed for the linear or proof type" ds)
}

// ── Gap 4: `0` has no eliminator ────────────────────────────────────

/// Additive falsity has no eliminator: `match z { }` is a PARSE error
/// (`expected '('`), so `0 ⊸ A` is unwritable. `proofs/src/linear.mo`
/// declares the `Zero` TYPE anyway -- inhabitation is the honest half --
/// and this pin records that the elimination rule is missing.
///
/// The needle is a parse diagnostic, which is the point: the failure is
/// grammatical, not a type-rule gap, so closing it is a parser change
/// (`lang/src/parser.mo`), not a checker change.
#[test]
def test_falsity_has_no_eliminator : IO Bool := do {
    let src : String := connectives
        ++ "#[linear] type Zero { }\n"
        ++ "def absurd {A : Type} (z : Zero) : A := match z { }\n";
    let ds <- diagnostics_for "falsity" src;
    let msg : String := joined ds;
    return (String.contains msg "expected")
}

/// The control: the `Zero` TYPE itself is legal, so the pin above is about
/// the eliminator and not about declaring an empty inductive.
#[test]
def test_falsity_type_declares : IO Bool := do {
    let src : String := connectives ++ "#[linear] type Zero { }\n";
    accepted "zero_decl" src
}
