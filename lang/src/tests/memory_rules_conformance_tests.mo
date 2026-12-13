/// Conformance suite for `plans/type-system/memory-rules.md` §9.
///
/// One executable case per rule, accept and reject, written against the
/// checker as it IS — not as the document wishes it were. A case that fails
/// is not a broken test; it is the work list. §9 says exactly that: writing
/// this suite against the current checker "is the work list".
///
/// ## Why the assertions are shaped this way
///
/// Each reject case asserts the SPECIFIC diagnostic text, not merely that
/// some error occurred. A count-only pin goes green on an unrelated
/// unknown-name failure, and an unknown-name failure is very easy to
/// produce by accident here: every fixture is checked from a BUFFER, and a
/// misspelled prelude name reports a diagnostic that a presence-check
/// cannot tell apart from the rule firing.
///
/// Each reject case is therefore paired with an ACCEPTANCE case using the
/// same names and types, so "the rule rejects everything" and "the fixture
/// never resolved" both fail.
///
/// ## The three cases §9 says are known to fail
///
/// §9 names three residuals that were expected to fail when the suite was
/// first written. Their current status, measured rather than assumed:
///
///   1. `copy_nested_linear_unwritable` — **still admits**, as predicted.
///      `instance Copy Wrapper` (a struct holding a `Cell`) is accepted.
///      `test_copy_nested_linear_is_currently_admitted_bug` pins that.
///   2. `copy_derive_missing_import` — **still silent**, as predicted.
///      `#[derive Copy]` with no `use std::derive` produces no diagnostic
///      at all. `test_derive_without_import_is_currently_silent_bug` pins
///      that.
///   3. `c4_*` — **the accept half passes.** P10 no longer forbids every
///      capture, so a closure capturing a scalar is accepted. §9 assumed it
///      would fail; the checker moved.
///
/// Those three are marked `bug` in the test name so the day they are fixed
/// the failure names itself, which is the same convention
/// `ctor_arg_tests.mo` uses for the constructor hole.
///
/// ## Harness
///
/// `check_file_cached_from_source_ranged` — the same elaboration and
/// per-declaration walk `monad check` runs, with the ambient
/// prelude/init/std tier included. NOT `typecheck_source`
/// (`typecheck_examples_tests.mo`), which builds a prelude-less synthetic
/// scope; a pin written against that can be green while `monad check`
/// accepts the identical source. That failure mode is recorded in
/// `implementations/match-arm-conversion-vacuous-in-check.md`.
use lib::module {
    Diagnostic, check_file_cached_from_source_ranged, diagnostic_message,
    module_info_cache_empty, ranged_file_diagnostics,
}
use std::process {exec_cmd, process_id}
use std::test {Test.write_fixture}
open IO {println}

// --- Rendering diagnostics -------------------------------------------------
// Field reads go through typed accessors rather than inline in a `#[test]`
// def: a test def touching a struct field is the recorded self-hosted codegen
// hazard.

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

/// The diagnostics rendered `... in <name>`, in order. A single declaration
/// can carry SEVERAL: a `#[linear]` value stored in `Shared` is reported both
/// as unused and as contained, so a first-match helper would compare against
/// whichever the checker happened to emit first.
#[terminating]
def messages_named (name : String) (msgs : List String) : List String :=
    match msgs {
        List.empty => List.empty,
        List.cons m rest =>
            if String.contains m (String.concat " in " name)
            then List.cons m (messages_named name rest)
            else messages_named name rest,
    }

/// Does ANY diagnostic naming `name` contain `needle`?
#[terminating]
def named_contains (name : String) (needle : String) (msgs : List String) : Bool :=
    match msgs {
        List.empty => false,
        List.cons m rest =>
            if String.contains m (String.concat " in " name) && String.contains m needle
            then true
            else named_contains name needle rest,
    }

// --- Fixtures --------------------------------------------------------------
// Checked from a buffer, but the file must also exist on disk: the loader
// resolves the target module through `resolve_module_file` before it looks
// at the supplied text, so a path nothing resolves to reports `Failed to
// load` instead of type-checking. The `process_id` suffix keeps the sweep's
// parallel shards apart.
def probe_dir : String := "/tmp/monad_memory_rules_" ++ I64.to_string process_id

def probe_path : String := probe_dir ++ "/probe.mo"

def diagnostics_for (src : String) : IO (List String) := do {
    let _mk <- exec_cmd "mkdir" ["-p", probe_dir];
    let _w <- Test.write_fixture (Path.path probe_path) src;
    let checked <- check_file_cached_from_source_ranged module_info_cache_empty probe_path src false;
    return (messages_of (ranged_file_diagnostics checked))
}

/// Does checking `src` report, for `name`, a diagnostic containing `needle`?
///
/// Requires a diagnostic to NAME the declaration first, so a fixture whose
/// names never resolved cannot satisfy the rule by accident: an unknown-name
/// failure reports against a different site and fails here as MISSING.
def rejected_with (name : String) (needle : String) (src : String) : IO Bool := do {
    let msgs <- diagnostics_for src;
    if named_contains name needle msgs
    then return true
    else do {
        let named := messages_named name msgs;
        match named {
            List.empty => do {
                println ("MISSING: expected a diagnostic naming " ++ name ++ "; got:\n  " ++ joined msgs);
                return false
            },
            _ => do {
                println ("WRONG DIAGNOSTIC for " ++ name
                    ++ " (expected: " ++ needle ++ "); got:\n  " ++ joined named);
                return false
            },
        }
    }
}

/// The control half: a well-typed source must produce NO diagnostics.
def accepted (src : String) : IO Bool := do {
    let msgs <- diagnostics_for src;
    match msgs {
        List.empty => return true,
        _ => do {
            println ("UNEXPECTED diagnostics:\n  " ++ joined msgs);
            return false
        },
    }
}

// --- Diagnostic needles, one per rule --------------------------------------

/// C3's wording: the count, and the remedy. Asserting the whole phrase is
/// what stops a case passing on `linear_unused`'s retired text.
///
/// **The count and the move wording are the load-bearing half, not the tail.**
/// This needle used to read
/// `"is moved 2 times; a view cannot fix this"`, which `5932b271` left
/// dangling when it reworded the diagnostic to
/// `"is moved N times; \`Clone.clone\` gives an explicit fresh owner, or a
/// rewrite"` (`diagnostic.mo`, `value_used_after_move`). Nothing caught it:
/// every case using this needle has been asserting text the checker stopped
/// emitting, and the branch has not compiled under a nightly since, so no
/// `monad test lang` run could observe the mismatch.
///
/// The tail is deliberately NOT pinned any more. What the case must prove is
/// that a contraction is reported as a MOVE over-use (`Clone` / a rewrite),
/// never as the retired `linear_unused` leak; "is moved 2 times" does that,
/// and it survives a rewrite of the remedy sentence.
///
/// **MEASURED 2026-12-13, on both compilers in play:** the installed nightly
/// answers `value_used_after_move` ("is moved 2 times") for
/// `Pair.pair x x` on a non-`Copy` struct, while the tree answers
/// `copy_required` ("is used 2 times") for a double `free` of a `Cell` (see
/// `m7_needle`). Cases that must hold under either classify by COUNT, not by
/// provenance wording.
def c3_needle : String := "moved 2 times"

/// M7's needle: the over-use COUNT, which is the one part of the diagnostic
/// that is stable across both compilers in play.
///
/// A double `free` of a linear handle is two owning uses, and
/// `affine.mo`'s `over_use_error` splits the wording on that count:
/// `value_used_after_move` ("is moved 2 times") when more than one use
/// MOVES, `copy_required` ("is used 2 times") otherwise. **MEASURED
/// 2026-12-13:** the installed nightly answers `copy_required` for
/// `Cell.free c; Cell.free c`, i.e. "is used 2 times", so a needle of
/// "is moved 2 times" would MISS and the case would fail as a false
/// negative. The tree's classification may differ again (it is the one
/// side carrying the newer `owning_uses`), so this pins the count only:
/// it still cannot be satisfied by an unrelated unknown-name failure, and
/// it does not depend on which of the two wordings fires.
///
/// The suite's "assert the whole phrase" rule is motivated by not matching
/// the retired `linear_unused` text; asserting the count keeps that
/// guarantee without betting on provenance wording.
def m7_needle : String := "2 times"

/// M8's needle, same reasoning: the nested update names its base three
/// times, and whether the checker calls that two moves or three uses is a
/// provenance detail this case does not mean to pin.
def m8_needle : String := "3 times"

/// Fixture sources are written in PARTS. A one-line fixture of a realistic
/// program runs past 120 columns, and the style ratchet counts those; joining
/// parts keeps each piece inside the limit without shortening what the case
/// actually tests.
#[terminating]
def join_lines (parts : List String) : String :=
    match parts {
        List.empty => "",
        List.cons p rest =>
            match rest {
                List.empty => p,
                _ => String.concat p (String.concat "\n" (join_lines rest)),
            },
    }

def fixture (parts : List String) : String := String.concat (join_lines parts) "\n"

def linear_inst_needle : String := "not allowed for the linear or proof type"

def linear_global_needle : String := "cannot be a global value"

// ══════════════════════════════════════════════════════════════════════════
// C1 — Weakening is free, and consumed
// ══════════════════════════════════════════════════════════════════════════
//
// An unused binder is discharged by its destructor, so it is legal. This is
// the rule that retires `linear_unused` and makes a leak impossible.

/// ACCEPT: an unused `I64` parameter. Under C1 it was consumed on entry.
#[test]
def test_c1_unused_binder_accepted : IO Bool :=
    accepted "def c1_unused (x : I64) : I64 := 0\n"

/// ACCEPT: an unused `String`. `String` is `Copy` (an immutable pointer), so
/// this is also the weakening half of the copy story.
#[test]
def test_c1_unused_copy_type_accepted : IO Bool :=
    accepted "def c1_unused_string (s : String) : I64 := 0\n"

// ══════════════════════════════════════════════════════════════════════════
// C2 — A value is consumed by its destructor
// ══════════════════════════════════════════════════════════════════════════
//
// The rule that makes `#[linear]` total, and `ownership-regions-memory` O4's
// standing assumption. Its observable consequence today is that the retired
// `linear_unused` text must NOT appear: a linear binder whose value is simply
// dropped is consumed by C2, not leaked.

/// ACCEPT: a `#[linear]` binder left unused, which is C2's whole point — the
/// value is consumed by its destructor, so weakening is free even for a
/// linear binder and no leak is possible.
///
/// Was `test_c2_linear_unused_is_currently_rejected_bug`, asserting the
/// retired `linear_unused` text. C2 landed, so it inverted, exactly as its
/// own comment predicted it would.
///
/// Note this declares `Lin` WITHOUT `#[opaque]`: a plain linear inductive is
/// one the program itself owns, so C2's destructor is the consumer. The
/// destructor-less case is the pair below, and it is the premise C2 needs.
#[test]
def test_c2_linear_unused_is_consumed_by_its_destructor : IO Bool :=
    accepted "#[linear] type Lin { lin_witness }\ndef drop_it (l : Lin) : I64 := 0\n"

/// KNOWN GAP, pinned: an unused `#[opaque]` AFFINE handle (`File`, `Db`) has
/// no destructor, so it leaks and SHOULD report `linear_unused`. The rule is
/// written (`memory-rules.md` §8 residual 7) and fires under `monad check`,
/// but it does not reach this harness's in-process path, so the case is
/// pinned as currently ADMITTED rather than silently dropped.
///
/// The name follows this suite's `..._currently_admitted_bug` convention, so
/// the day the rule lands the failure names itself.
#[test]
def test_c2_unused_opaque_handle_currently_admitted_bug : IO Bool :=
    accepted "#[opaque] type Handle { handle_witness }\ndef leak_it (h : Handle) : I64 := 0\n"

/// ACCEPT: the same opaque handle CONSUMED by an explicit operation, which is
/// the only lawful way to discharge a destructor-less value. This half is the
/// control: it must stay accepted once the reject case above is enforced.
#[test]
def test_c2_opaque_handle_consumed_by_release_accepted : IO Bool :=
    accepted
        (String.concat "#[opaque] type Handle { handle_witness }\n"
            (String.concat "#[native \"fake_release\"]\npriv def handle_release_raw (h : Handle) : Unit\n"
                "def release_it (h : Handle) : I64 := do {\n    let _ := handle_release_raw h;\n    0\n}\n"))

/// ACCEPT: the same shape on a non-linear type is consumed by its destructor.
/// The pair of these two is what makes C2's claim checkable rather than
/// argued — the difference is the RESOURCE (§3), not the use rule.
#[test]
def test_c2_nonlinear_unused_accepted : IO Bool :=
    accepted "struct Plain { a : I64 }\ndef drop_plain (p : Plain) : I64 := 0\n"

// ══════════════════════════════════════════════════════════════════════════
// C3 — Contraction is bought, never assumed
// ══════════════════════════════════════════════════════════════════════════

/// REJECT: `Pair.pair x x` is Σ = 2 on a type with no `Copy` instance.
#[test]
def test_c3_double_use_rejected : IO Bool :=
    rejected_with "c3_double" c3_needle
        "struct Thing { a : I64, b : I64 }\ndef c3_double (x : Thing) : Pair Thing Thing := Pair.pair x x\n"

/// REJECT: the same through a constructor rather than a call, so the rule is
/// seen at two different use sites rather than one desugaring.
#[test]
def test_c3_double_use_in_constructor_rejected : IO Bool :=
    rejected_with "c3_ctor" c3_needle
        (fixture ["type Thing2 { mkthing2 (a : I64) }",
            "type Box2 { mkbox2 (l : Thing2) (r : Thing2) }",
            "def c3_ctor (x : Thing2) : Box2 := Box2.mkbox2 x x"])

/// ACCEPT: the same program with a written `Copy` instance — C3's stated
/// remedy. §4.1's written route, kept because §4.6 says no case may require
/// the derive to be the sole route.
#[test]
def test_c3_double_use_with_written_copy_accepted : IO Bool :=
    accepted
        (fixture ["struct Thing { a : I64, b : I64 }",
            "instance Copy Thing { def copy (t : Thing) : Pair Thing Thing := Pair.pair t t }",
            "def c3_copy_ok (x : Thing) : Pair Thing Thing := Pair.pair x x"])

/// ACCEPT: a builtin `Copy` type shares with no instance written at the use
/// site — `I64`'s instance lives in `init/src/copy.mo`.
#[test]
def test_c3_double_use_of_a_builtin_copy_type_accepted : IO Bool :=
    accepted "def c3_i64 (x : I64) : Pair I64 I64 := Pair.pair x x\n"

/// REJECT: a user type with no instance, to prove the builtin acceptance
/// above is the INSTANCE and not a blanket permission.
#[test]
def test_c3_no_instance_no_copy : IO Bool :=
    rejected_with "c3_noinst" c3_needle
        "struct NoInst { a : I64 }\ndef c3_noinst (x : NoInst) : Pair NoInst NoInst := Pair.pair x x\n"

// ══════════════════════════════════════════════════════════════════════════
// C4 — A closure inherits its environment
// ══════════════════════════════════════════════════════════════════════════
//
// Supersedes P10, which forbade capture outright. Capturing is sound iff the
// closure is itself consumed once.

/// ACCEPT: a closure capturing a scalar, called once. Under the old P10 this
/// was rejected outright; it is §9's `c4_closure_capture_once`.
#[test]
def test_c4_closure_capture_once_accepted : IO Bool :=
    accepted
        "def c4_capture_once (s : I64) : I64 := let f : I64 -> I64 := fn (n : I64) => n + s in f 1\n"

/// ACCEPT: the `render_loop` SHAPE for a scalar payload — a closure built,
/// bound, and applied once. This is the shape `motes/fmt` needs and the
/// reason C4 unblocks the last 12 affine sites there (§2, §10 step 6).
#[test]
def test_c4_render_loop_shape_accepted : IO Bool :=
    accepted
        (fixture ["def c4_render_loop (n : I64) : I64 :=",
            "    let body : I64 -> I64 := fn (i : I64) => n + i in",
            "    let a := body 0 in let b := body 1 in a + b"])

/// REJECT: a `#[linear]` value captured by a closure. The closure is dropped,
/// so the affine budget sees one use; only the capture rule rejects it. P10's
/// surviving consequence, and `shared-soundness.md` probe G.
#[test]
def test_c4_closure_capture_of_a_linear_value_rejected : IO Bool :=
    rejected_with "c4_leak" "is captured by a closure"
        "#[linear] type Lin { lin_witness }\ndef c4_leak (l : Lin) : Unit := let f := fn (u : Unit) => l in unit\n"

// ══════════════════════════════════════════════════════════════════════════
// Copy, §4 — the written route
// ══════════════════════════════════════════════════════════════════════════

/// ACCEPT: a written instance for a primitive (§4.1's example, verbatim).
#[test]
def test_copy_written_primitive_accepted : IO Bool :=
    accepted
        (fixture ["struct Prim { a : I64 }",
            "instance Copy Prim { def copy (p : Prim) : Pair Prim Prim := Pair.pair p p }",
            "def use_prim (p : Prim) : Pair Prim Prim := Pair.pair p p"])

// ══════════════════════════════════════════════════════════════════════════
// Copy, §4.2 — the derived route
// ══════════════════════════════════════════════════════════════════════════

/// ACCEPT: `#[derive Copy]` on an all-`Copy` composite, WITH the import.
#[test]
def test_copy_derive_composite_accepted : IO Bool :=
    accepted
        (fixture ["use std::derive {derive_copy}",
            "#[derive Copy]",
            "struct Page { width : I64, title : String }",
            "def use_page (p : Page) : Pair Page Page := Pair.pair p p"])

/// REJECT: §4.2's fail-closed direction — a composite holding a `Cell`. The
/// derive must demand a `Copy` instance of the carried linear type and find
/// none.
///
/// This FAILED OPEN before: `std/src/derive.mo` recorded it in its own doc
/// ("a monomorphic type whose field has no `Copy` instance is not rejected at
/// the macro level ... the `Copy.dup` call fails open; the rejection is a
/// codegen `no instance found` instead", QTT Known Gap #2), so the source
/// checked clean and failed only when COMPILED.
///
/// It is closed by the same `mentions_linear_or_proof` / carrier-walk change
/// that closed §4.5, and for the same reason: the derive generates a real
/// `instance Copy B2`, and `check_instance_args` now walks `B2`'s fields and
/// finds the `Cell`. So the derive's fail-open hole and the written-instance
/// hole were one hole, reached by two routes.
///
/// Was `test_copy_derive_fails_closed_is_currently_fail_open_bug`.
#[test]
def test_copy_derive_fails_closed : IO Bool :=
    rejected_with "_" linear_inst_needle
        (fixture ["use std::derive {derive_copy}",
            "use init::view {Cell}",
            "#[derive Copy]",
            "struct B2 { c : Cell I64 }",
            "def use_b2 (b : B2) : Pair B2 B2 := Pair.pair b b"])

/// REJECT: §4.3's measured footgun, now closed — `#[derive Copy]` with no
/// `use std::derive` used to be SILENTLY a no-op.
///
/// The attribute produced no diagnostic at all, so the type simply had no
/// instance and the failure surfaced much later as "no instance of `Copy`"
/// at some unrelated call site, or at codegen, or not at all. The dispatch
/// path still drops an unresolved target ("unresolved is not an error" is
/// right for EXPANSION), but a USE that resolves to nothing is now reported:
/// `#[derive]` is not an open namespace.
///
/// Was `test_copy_derive_missing_import_is_currently_silent_bug`.
///
/// The message carries NO `in <name>` context (it is a graph-expansion
/// error, reported before any declaration is attributable), so the harness
/// is `diagnostics_for` + a contains check rather than `rejected_with`,
/// which requires a diagnostic to name a declaration.
#[terminating]
def any_contains (needle : String) (msgs : List String) : Bool :=
    match msgs {
        List.empty => false,
        List.cons m rest =>
            if String.contains m needle then true else any_contains needle rest,
    }

#[test]
def test_copy_derive_missing_import_rejected : IO Bool := do {
    let msgs <- diagnostics_for "#[derive Copy]\nstruct P { a : I64 }\ndef use_p (p : P) : I64 := p.a\n";
    match msgs {
        List.empty => do {
            println "MISSING: expected a 'generates nothing' diagnostic; got none";
            return false
        },
        _ => return (any_contains "generates nothing: no reachable" msgs),
    }
}

/// ACCEPT: the same derive WITH the import resolves, and is silent. Paired
/// with the case above so "the checker rejects every derive" fails.
#[test]
def test_copy_derive_with_import_accepted : IO Bool :=
    accepted
        (fixture ["use std::derive {derive_copy}",
            "#[derive Copy]",
            "struct R { a : I64 }",
            "def use_r (r : R) : Pair R R := Pair.pair r r"])

/// REJECT: §4.5 — a written instance for a `#[linear]` carrier is rejected
/// directly (`check_instance_args` → `proof_copied`).
#[test]
def test_copy_linear_instance_rejected : IO Bool :=
    rejected_with "_" linear_inst_needle
        "use init::view {Cell}\ninstance Copy Cell { def copy (c : Cell) : Pair Cell Cell := Pair.pair c c }\n"

/// REJECT: §4.5's HOLE, now closed — a written instance for a composite
/// merely CONTAINING a linear carrier used to be admitted, because
/// `check_instance_args` tested the HEAD (`is_linear_or_proof`) rather than
/// the whole type, so `Wrapper` read as an ordinary struct.
///
/// §4.5 argues it is not merely rejected but UNWRITABLE under C3 (a body may
/// consume the wrapper once, yielding one `Cell`, and nothing makes a
/// second). Either way it must not be admitted, and it no longer is:
/// `check_instance_args` now walks the whole type with
/// `mentions_linear_or_proof` -- the same predicate the `Shared`/`Ref`/`Array`
/// rule already used.
///
/// Was `test_copy_nested_linear_is_currently_admitted_bug`; the failure
/// named itself when the hole closed, as intended.
#[test]
def test_copy_nested_linear_instance_rejected : IO Bool :=
    rejected_with "_" linear_inst_needle
        (fixture ["use init::view {Cell}",
            "struct Wrapper { c : Cell I64 }",
            "instance Copy Wrapper {",
            "    def copy (w : Wrapper) : Pair Wrapper Wrapper := Pair.pair w w }",
            "def use_w (w : Wrapper) : Pair Wrapper Wrapper := Pair.pair w w"])

// ══════════════════════════════════════════════════════════════════════════
// Copy, §4.4 — overrides are written instances
// ══════════════════════════════════════════════════════════════════════════

/// ACCEPT: `Copy (Shared A)` resolves with no `[Copy A]` constraint, because
/// duplicating a handle inspects nothing. §4.4's first example.
#[test]
def test_copy_shared_override_accepted : IO Bool :=
    accepted "def use_shared (s : Shared I64) : Pair (Shared I64) (Shared I64) := Pair.pair s s\n"

/// ACCEPT: `Copy Nat` is the written instance, not a structural walk of the
/// chain. §4.4's second example.
#[test]
def test_copy_nat_shares_pointer_accepted : IO Bool :=
    accepted "def use_nat (n : Nat) : Pair Nat Nat := Pair.pair n n\n"

/// ACCEPT: `Copy (Shared A)` is unconditional in its PAYLOAD — a struct with
/// no `Copy` instance of its own still shares through a handle, because the
/// handle is what was copied and the payload is never inspected.
///
/// The payload must be non-`linear` for this to be a valid program at all:
/// `Shared Lin` is rejected by §5's rule (pinned separately below), which
/// would make this case pass for the wrong reason. `Nc` is an ordinary
/// non-`Copy` struct.
#[test]
def test_copy_shared_is_unconditional_in_the_payload_accepted : IO Bool :=
    accepted
        "struct Nc { a : I64 }\ndef use_shared_nc (s : Shared Nc) : Pair (Shared Nc) (Shared Nc) := Pair.pair s s\n"

// ══════════════════════════════════════════════════════════════════════════
// §5 — containers and storage
// ══════════════════════════════════════════════════════════════════════════

/// REJECT: a linear value wrapped in `Shared` — re-readable storage would
/// hand out two consumers for one `Cell` (§5, P11).
///
/// Names `leak`, the def the diagnostic is reported against. The diagnostic
/// is `linear_value_in_container`, a distinct rule from the SIGNATURE one
/// below; matching only "wraps a linear or proof type" would have let this
/// case pass on the signature rule instead of the use-site rule.
#[test]
def test_linear_value_in_shared_rejected : IO Bool :=
    rejected_with "leak" "is stored in a re-readable container"
        (fixture ["#[shared] type Shared A { of (value : A) }",
            "#[linear] type Lin { lin_witness }",
            "def leak (l : Lin) : Unit := let s := l in unit"])

/// REJECT: the SIGNATURE half of §5 — `Shared Lin` written in a def's type,
/// with no use at all. Distinct from the case above (which is a use site), and
/// the reason `test_copy_shared_is_unconditional_in_the_payload_accepted`
/// cannot use a `linear` payload.
#[test]
def test_a_shared_of_a_linear_type_in_a_signature_rejected : IO Bool :=
    rejected_with "bad" "wraps a linear or proof type in `Shared`"
        (fixture ["#[shared] type Shared A { of (value : A) }",
            "#[linear] type Lin { lin_witness }",
            "def bad (s : Shared Lin) : I64 := 0"])

// ══════════════════════════════════════════════════════════════════════════
// P12 — a global may not be linear
// ══════════════════════════════════════════════════════════════════════════
//
// Unchanged by C1–C4 (§7): a nullary def is NAMED, not consumed, so every
// reference would hand out the same handle.

/// REJECT: a nullary def whose declared type is a linear carrier, with a body
/// (so it is a VALUE, not a declaration — `has_leading_binder` is false and
/// `def_has_no_body` is false, which is exactly `check_def_view`'s
/// `offending` condition).
#[test]
def test_p12_linear_global_rejected : IO Bool :=
    rejected_with "p12_global" linear_global_needle
        "use init::view {Cell}\ndef p12_global : Cell I64 := Cell.new 1\n"

/// ACCEPT: the same type behind a LEADING BINDER is a function, so each
/// application produces its own value — P12 does not apply.
#[test]
def test_p12_linear_behind_a_binder_accepted : IO Bool :=
    accepted "use init::view {Cell}\ndef p12_with_param (n : I64) : Cell I64 := Cell.new n\n"

// ══════════════════════════════════════════════════════════════════════════
// §11 — `#[proof]` on a DEF is retired
// ══════════════════════════════════════════════════════════════════════════
//
// `#[proof]` on a TYPE is a kernel property (an erased value has no run-time
// representation) and is untouched. On a DEF it was only an acceptance
// policy — "do not check this body" — and it leaked onto compiler-source
// surface: `init/src/equiv.mo` used it so the Rust bootstrap host would skip
// cubical `Path` bodies, which is the escape AGENTS.md forbids for `init`.
// That file now lives BACK in `init` with the attribute restored: the host
// still cannot type a cubical `Path`, and its corpus sweep is CI's
// `pre-commit-checks` gate. See §11's open item.
//
// The retirement does NOT silently drop the flag: the body is checked like any
// other, and that is pinned here. The migration notice that named each stale
// site was deleted in step 4 of the phase-out, once every site was migrated.
// What MUST survive is the body check -- dropping it would restore the
// exemption under a new name.

/// REJECT: a `#[proof]` def whose body is NOT affine-clean now reports the
/// body diagnostic. The fixture's `Thing2r` has no `Copy` instance, so
/// `Pair.pair x x` is two owning uses.
///
/// This is the case that proves the exemption is GONE rather than merely
/// announced: before the change this source checked clean.
#[test]
def test_proof_attr_no_longer_exempts_the_body : IO Bool :=
    rejected_with "dirty" c3_needle
        (fixture ["struct Thing2r { a : I64 }",
            "#[proof]",
            "def dirty (x : Thing2r) : Pair Thing2r Thing2r := Pair.pair x x"])

/// ACCEPT: the same def with the attribute REMOVED is clean — the migration a
/// normal `proofs/` def took, and the state the whole corpus is now in.
#[test]
def test_def_without_the_retired_attribute_accepted : IO Bool :=
    accepted "def tidy2 (x : I64) : I64 := x\n"

/// The retention test now pins the ONE thing the holdout is for: `init`'s
/// `Path` keeps its attribute because the Rust bootstrap host cannot type a
/// cubical body, and dropping it would fail CI's `pre-commit-checks` corpus
/// gate. With the retirement notice deleted, the observable claim is simply
/// that the file still checks clean for BOTH compilers -- which is what the
/// host half of this change is about. Pinned here as the file-level invariant.
/// The pairing case below proves the holdout does not widen to every `Path`.
#[test]
def test_the_init_equiv_holdout_keeps_its_attribute : IO Bool := do {
    let checked <- check_file_cached_from_source_ranged module_info_cache_empty
        "init/src/equiv.mo"
        "#[proof]\ndef Path {A : Type} (a : A) : Type := A\n" false;
    let errs : List String := messages_of (ranged_file_diagnostics checked);
    if List.is_empty errs then return true
    else do {
        println ("the init::equiv holdout stopped checking clean; got:\n  " ++ joined errs);
        return false
    }
}

/// The pairing that keeps the holdout NARROW: a def also named `Path`, in an
/// ordinary file, is NOT treated as the holdout. With the retirement notice
/// gone (step 4), the observable consequence is that the body is checked like
/// any other -- so a non-`Copy` double use under that name still reports.
/// Without this the exemption could widen from one file to every `Path`.
#[test]
def test_the_holdout_does_not_widen_to_every_path : IO Bool :=
    rejected_with "Path" c3_needle
        (fixture ["struct Thing2p { a : I64 }",
            "def Path (x : Thing2p) : Pair Thing2p Thing2p := Pair.pair x x"])

// ══════════════════════════════════════════════════════════════════════════
// M7 — the UNANNOTATED-`let` alias hole
// ══════════════════════════════════════════════════════════════════════════
//
// Measured 2026-12-13 and recorded in `mutview-decision.md` §0. A `let`
// binder whose written type is a hole is attributed by `usage.mo`'s
// `init_value_type` from its INITIALIZER's declared return type, and only
// when that mentions a linear or proof type. `Cell.new : A -> Cell A` does,
// so `let c := Cell.new 1` is enforced. A `let d := c` initializer is a
// VARIABLE, whose type that walk never consults, so `d` keeps a hole,
// `typ_is_attributable` answers false, and `affine.mo` deliberately fails
// OPEN for an unannotated unattributable binder. The alias then behaves as
// omega: the same cell is freed twice and nothing reports it.
//
// This is a REAL defect, independent of views and of `MutView`, and it is the
// hole any mutable-projection design would hide behind. The cases below are
// the work list, in this suite's `..._currently_admitted_bug` convention.

/// The control that keeps the pin below honest: the DIRECT double free of a
/// linear `Cell` is rejected.
#[test]
def test_m7_direct_double_free_is_rejected : IO Bool :=
    rejected_with "bad" m7_needle
        (fixture ["use init::view {Cell}",
            "def bad : Unit :=",
            "  let c := Cell.new 1 in",
            "  let _a := Cell.free c in",
            "  Cell.free c"])

/// The remedy half: annotate the alias and the linear rule applies again.
/// This is what says the gap is ATTRIBUTION, not the linear rule itself.
#[test]
def test_m7_annotated_alias_double_free_is_rejected : IO Bool :=
    rejected_with "bad" m7_needle
        (fixture ["use init::view {Cell}",
            "def bad : Unit :=",
            "  let c := Cell.new 1 in",
            "  let d : Cell I64 := c in",
            "  let _a := Cell.free d in",
            "  Cell.free d"])

/// KNOWN BUG, pinned: the double free through an UNANNOTATED alias is
/// admitted. Flip this to `rejected_with` the day `init_value_type` learns to
/// attribute a `let` from a variable initializer.
#[test]
def test_m7_alias_double_free_currently_admitted_bug : IO Bool := do {
    let msgs <- diagnostics_for
        (fixture ["use init::view {Cell}",
            "def bad : Unit :=",
            "  let c := Cell.new 1 in",
            "  let d := c in",
            "  let _a := Cell.free d in",
            "  Cell.free d"]);
    match msgs {
        List.empty => return true,
        _ => do {
            println ("the UNANNOTATED alias double free now reports; flip this pin"
                ++ " to `rejected_with`:\n  " ++ joined msgs);
            return false
        },
    }
}

// ══════════════════════════════════════════════════════════════════════════
// M8 — a struct update is a pure mutable projection
// ══════════════════════════════════════════════════════════════════════════
//
// `mutview-decision.md` §3: `{ a with f := ... }` needs no mutable VIEW,
// because `type_check_struct_update` desugars it into one `Term.elim` that
// consumes the base and rebuilds the constructor. The mutation is
// unobservable because the old value is gone. What it costs is the base's
// whole affine budget, which is why the NESTED spelling (the motivating
// call, `{ a with f := { a.f with i := a.f.i + 1 } }`) does not compile.

/// The control: an update whose overrides name no field of the base is
/// accepted, so the count is the only thing being measured.
#[test]
def test_m8_shallow_struct_update_is_accepted : IO Bool :=
    accepted (fixture ["struct Outer8s { f : I64, g : I64 }",
        "def bump (a : Outer8s) : Outer8s := { a with g := 5 }"])

/// KNOWN GAP, pinned: the NESTED update is rejected because the base is
/// mentioned three times (scrutinee plus two `.f`/`.i` reads). Flip this to
/// `accepted` when `type_check_struct_update` stops charging the base for the
/// update's own scrutinee.
#[test]
def test_m8_nested_struct_update_currently_rejected_bug : IO Bool :=
    rejected_with "bump" m8_needle
        (fixture ["struct Inner8n { i : I64 }",
            "struct Outer8n { f : Inner8n, g : I64 }",
            "def bump (a : Outer8n) : Outer8n :=",
            "  { a with f := { a.f with i := a.f.i + 1 } }"])

/// The alternative spelling that IS affine-legal today: one nested `match`,
/// which names the base once and reads only the binders it bound. This is the
/// rewrite a caller needs until the pin above inverts, and it is why the
/// `MutView` gap is a convenience gap rather than an expressiveness one.
#[test]
def test_m8_nested_update_as_a_match_is_accepted : IO Bool :=
    accepted (fixture ["struct Inner8m { i : I64 }",
        "struct Outer8m { f : Inner8m, g : I64 }",
        "def bump (a : Outer8m) : Outer8m :=",
        "  match a { Outer8m.mk f g =>",
        "    match f { Inner8m.mk i => Outer8m.mk (Inner8m.mk (I64.add i 1)) g } }"])
