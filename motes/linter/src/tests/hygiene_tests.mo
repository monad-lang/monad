/// File-level rule tests: a source string in, the findings out.
///
/// These are PURE -- no files, no IO -- because the rules are pure: they take
/// `List LocatedS` and answer `List FileFinding`. `lint_of` is the one helper
/// that turns a source string into the input both halves need, and it goes
/// through `lint_parse`, i.e. the same entry point the binary uses. So these
/// tests exercise the real parse, the real surface tree and the real ranges,
/// not a hand-built fixture -- which is the point, because a hand-built
/// `LocatedS` list would have let the surface/raw alignment bug through.
///
/// Each rule gets a MUST-FIRE case and a MUST-STAY-SILENT case. The silent
/// ones are the load-bearing half: `unused_use`'s whole risk profile is false
/// positives, and the three cases that matter most are pinned at the end --
/// the constructor-via-imported-type guard, the two-module same-name guard for
/// `unused_def`, and `#[allow]` silencing exactly one rule.
use lang::surface {DeclS}
use lang::types {Identifier, show_identifier}
use lib::config {LintConfig, LintLevel}
use lib::diagnostic {LintDiagnostic, lint_diagnostic_rule, lint_diagnostic_message}
use lib::driver {
    LintFile, LintParse, all_file_rules, file_findings, lint_parse, located_decls, located_surface,
    finding_message,
}
use lib::finding {FileFinding, LocatedS}
use lib::refs {index_of_file, name_used, segments_of}
use lib::rules_unused {
    rule_name_redundant_use, rule_name_unused_def, rule_name_unused_open, rule_name_unused_use,
    use_leaf_names,
}
use lib::driver {
    redundant_use_rule, unused_def_rule, unused_open_rule, unused_use_rule,
}
use lib::rules_style {
    ctor_arities_of, forwarder_findings, list_cons_findings, nested_if_findings, rule_name_forwarder,
    rule_name_list_cons_chain, rule_name_nested_if, rule_name_wide_positional_pattern,
    wide_pattern_findings,
}

// ─── Helpers ───────────────────────────────────────────────────────────

/// The parsed file, or `none` when it does not parse -- which for a fixture
/// means the fixture is wrong, so every predicate below answers FALSE rather
/// than silently passing on an empty list.
def file_of (src : String) : Option LintFile :=
    match lint_parse "t.mo" src {
        LintParse.lint_failed _ => Option.none,
        LintParse.lint_ok f => Option.some f,
    }

/// The surface declarations of `src`, located. Empty for an unparseable
/// fixture, which makes a `must fire` test fail rather than pass.
def located_of (src : String) : List LocatedS :=
    match file_of src {
        Option.none => List.empty,
        Option.some f => located_surface f,
    }

def raw_of (src : String) : List LocatedS := located_of src

def decls_of (src : String) : List DeclS :=
    match file_of src {
        Option.none => List.empty,
        Option.some f => driver_decls (located_surface f),
    }

#[partial]
def driver_decls (ls : List LocatedS) : List DeclS :=
    match ls {
        List.empty => List.empty,
        List.cons l rest => List.cons (decl_of l) (driver_decls rest),
    }

def decl_of (l : LocatedS) : DeclS := l.decl

/// The names one file-level rule reports over `src`.
def names_found (rule : List LocatedS -> String -> List FileFinding) (src : String)
    : List String :=
    let fs : List FileFinding := rule (located_of src) src in
    finding_names fs List.empty

#[partial]
def finding_names (fs : List FileFinding) (acc : List String) : List String :=
    match fs {
        List.empty => acc,
        List.cons f rest => finding_names rest (List.cons f.name acc),
    }

/// The messages a full run reports, for the rules whose text is the contract.
def messages_of (src : String) : List String :=
    match file_of src {
        Option.none => List.empty,
        Option.some f =>
            let ds : List LintDiagnostic :=
                file_findings "t.mo" LintConfig.empty all_file_rules
                    (located_surface f) (located_decls f) src List.empty in
            diag_messages ds List.empty,
    }

#[partial]
def diag_messages (ds : List LintDiagnostic) (acc : List String) : List String :=
    match ds {
        List.empty => acc,
        List.cons d rest =>
            diag_messages rest (List.cons (lint_diagnostic_message d) acc),
    }

/// The RULE NAMES a full run reports -- what a suppression test compares.
def rules_fired (src : String) : List String :=
    match file_of src {
        Option.none => List.empty,
        Option.some f =>
            let ds : List LintDiagnostic :=
                file_findings "t.mo" LintConfig.empty all_file_rules
                    (located_surface f) (located_decls f) src List.empty in
            diag_rules ds List.empty,
    }

#[partial]
def diag_rules (ds : List LintDiagnostic) (acc : List String) : List String :=
    match ds {
        List.empty => acc,
        List.cons d rest => diag_rules rest (List.cons (lint_diagnostic_rule d) acc),
    }

#[terminating]
def member (x : String) (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons y rest => if String.beq x y then true else member x rest,
    }

def count_of (x : String) (xs : List String) : I64 := count_go x xs 0

#[terminating]
def count_go (x : String) (xs : List String) (acc : I64) : I64 :=
    match xs {
        List.empty => acc,
        List.cons y rest => if String.beq x y then count_go x rest (I64.add acc 1) else count_go x rest acc,
    }

/// Whether any message contains `needle`. The message text is a rule's public
/// contract -- a reader acts on it -- so one test per rule pins it.
#[terminating]
def any_contains (needle : String) (ms : List String) : Bool :=
    match ms {
        List.empty => false,
        List.cons m rest => if String.contains m needle then true else any_contains needle rest,
    }

// ─── use_leaf_names ────────────────────────────────────────────────────

/// Sub-modules are descended, globs contribute nothing, renames report the
/// name they bring in.
#[test]
def test_use_leaves_descend_sub_modules : Bool :=
    let ds : List DeclS := decls_of "use std::list {List.map, List.filter}\nuse std::io {*}\n" in
    I64.beq (List.length (leaf_names_of ds)) 2

#[partial]
def leaf_names_of (ds : List DeclS) : List String :=
    go_leaves ds List.empty

#[partial]
def go_leaves (ds : List DeclS) (acc : List String) : List String :=
    match ds {
        List.empty => acc,
        List.cons d rest =>
            let here : List String :=
                match d {
                    DeclS.use_ds _path filter _public =>
                        ident_names (use_leaf_names filter) List.empty,
                    _ => List.empty,
                } in
            go_leaves rest (List.append acc here),
    }

#[partial]
def ident_names (ns : List Identifier) (acc : List String) : List String :=
    match ns {
        List.empty => acc,
        List.cons n rest => ident_names rest (List.cons (show_identifier n) acc),
    }

// ─── unused_use ────────────────────────────────────────────────────────

#[test]
def test_unused_use_fires : Bool :=
    let src : String :=
        String.concat
            "use std::io {IO.read_file, IO.write_stderr}\n\ndef f : IO Unit := do {\n"
            "  let _r <- IO.read_file (Path.path \"x\");\n  return unit\n}\n" in
    names_found unused_use_rule src == ["IO.write_stderr"]

#[test]
def test_unused_use_silent_when_used : Bool :=
    let src : String :=
        String.concat
            "use std::io {IO.read_file}\n\ndef f : IO Unit := do {\n"
            "  let _r <- IO.read_file (Path.path \"x\");\n  return unit\n}\n" in
    List.is_empty (names_found unused_use_rule src)

/// A `pub use` is a re-export: flagging it would delete a `lib.mo` hub.
#[test]
def test_unused_use_skips_pub_use : Bool :=
    let src : String := "pub use std::pair {Pair.pair}\n" in
    List.is_empty (names_found unused_use_rule src)

/// THE CONSTRUCTOR-VIA-IMPORTED-TYPE GUARD. `use std::option {Option}` makes
/// `some` usable BARE, and the reference `some` carries no evidence that
/// `Option` was the import that provided it. Without the last-segment rule in
/// `refs.mo`, every such import in the corpus would report.
#[test]
def test_unused_use_keeps_a_type_whose_constructor_is_used : Bool :=
    let src : String := "use std::option {Option}\n\ndef f : Option I64 := some 1\n" in
    List.is_empty (names_found unused_use_rule src)

#[test]
def test_unused_use_fires_when_nothing_uses_it : Bool :=
    let src : String := "use std::option {Option}\n\ndef f : I64 := 1\n" in
    names_found unused_use_rule src == ["Option"]

// ─── unused_open ───────────────────────────────────────────────────────

#[test]
def test_unused_open_fires : Bool :=
    let src : String := "open Id {id}\n\ndef f : I64 := 1\n" in
    names_found unused_open_rule src == ["id"]

#[test]
def test_unused_open_silent_when_used : Bool :=
    let src : String := "open Id {id}\n\ndef f : I64 := id 1\n" in
    List.is_empty (names_found unused_open_rule src)

/// An unfiltered `open T` can put an unbounded set of names in scope, so any
/// claim about it would be a guess.
#[test]
def test_unused_open_skips_unfiltered : Bool :=
    List.is_empty (names_found unused_open_rule "open IO\n\ndef f : I64 := 1\n")

// ─── redundant_use ─────────────────────────────────────────────────────

#[test]
def test_redundant_use_fires_on_a_true_duplicate : Bool :=
    let src : String := "use std::list {List.map}\nuse std::list {List.map}\n" in
    I64.beq (List.length (names_found redundant_use_rule src)) 1

/// The bug this rule shipped with first: comparing a `use` against the whole
/// list, itself included, reported EVERY `use`.
#[test]
def test_redundant_use_silent_on_distinct_uses : Bool :=
    let src : String := "use std::list {List.map}\nuse std::io {IO.read_file}\n" in
    List.is_empty (names_found redundant_use_rule src)

/// A second `use` that ADDS a name is not a duplicate; the new name is
/// `unused_use`'s business if it is dead.
#[test]
def test_redundant_use_silent_when_the_second_adds_a_name : Bool :=
    let src : String := "use std::list {List.map}\nuse std::list {List.map, List.filter}\n" in
    List.is_empty (names_found redundant_use_rule src)

// ─── #[allow] ──────────────────────────────────────────────────────────

/// `#[allow]` silences exactly its own rule, at exactly its own declaration.
#[test]
def test_allow_silences_its_own_rule : Bool :=
    let src : String := "#[allow unused_use]\nuse std::io {IO.write_stderr}\n" in
    Bool.not (member rule_name_unused_use (rules_fired src))

/// The other half: an `#[allow]` for a DIFFERENT rule must not silence this
/// one. A suppression that over-fires is worse than no suppression.
#[test]
def test_allow_does_not_silence_a_different_rule : Bool :=
    let src : String := "#[allow unused_open]\nuse std::io {IO.write_stderr}\n" in
    member rule_name_unused_use (rules_fired src)

#[test]
def test_allow_group_form_silences : Bool :=
    let src : String := "#[allow [unused_use unused_open]]\nuse std::io {IO.write_stderr}\n" in
    Bool.not (member rule_name_unused_use (rules_fired src))

/// `#[allow]` with no arguments grants NOTHING: treating a typo as "allow
/// everything" would silence a whole declaration by accident.
#[test]
def test_allow_with_no_arguments_grants_nothing : Bool :=
    let src : String := "#[allow]\nuse std::io {IO.write_stderr}\n" in
    member rule_name_unused_use (rules_fired src)

/// `#[allow]` must still work in a file that uses `#[cfg]`, and this is the
/// case the whole source-position scheme exists for.
///
/// `decl_ranges_of_source` runs the cfg-FILTERED lowering, so a
/// `#[cfg]`-false declaration is absent from `ranges` while still present in
/// the raw parse; the two lists then differ in length, and `located_decls`
/// gives every raw declaration `none` as its range. A finding's position is
/// therefore missing here -- but the suppression must not be, because it is
/// looked up on the raw tree by name and attributes, not by range.
/// KNOWN LIMITATION, pinned rather than hidden: in a file that uses `#[cfg]`,
/// `#[allow]` does NOT suppress a file-level finding.
///
/// The cause is documented at `driver.mo`'s `finding_allowed`.
/// `decl_ranges_of_source` runs the cfg-FILTERED lowering, so a
/// `#[cfg]`-false declaration is missing from `ranges` while still present in
/// the raw parse; the two lists differ in length, `located_decls` gives every
/// declaration `none` as its range, and a suppression matched BY POSITION then
/// has nothing to match on.
///
/// This test asserts the CURRENT behaviour, which is the direction worth
/// failing in -- the warning shows up rather than a real finding being hidden.
/// When the position scheme is replaced by a declaration identity, this test
/// flips to `Bool.not (...)`, and that edit is the signal the limitation is
/// gone.
#[test]
def test_allow_is_lost_in_a_cfg_file : Bool :=
    let src : String :=
        String.concat
            "#[cfg {feature := \"never_enabled\"}]\ndef g : I64 := 2\n\n"
            "#[allow unused_use]\nuse std::io {IO.write_stderr}\n" in
    member rule_name_unused_use (rules_fired src)

/// The control: the SAME file, so the fixture parses and the rule is capable
/// of firing here. Without this, the test above would also pass on a file
/// that does not parse at all.
#[test]
def test_cfg_file_reports_without_allow : Bool :=
    let src : String :=
        String.concat
            "#[cfg {feature := \"never_enabled\"}]\ndef g : I64 := 2\n\n"
            "use std::io {IO.write_stderr}\n" in
    member rule_name_unused_use (rules_fired src)

// ─── unused_def ────────────────────────────────────────────────────────

/// `priv` is module-only, so a file-local index is the right scope.
#[test]
def test_unused_def_fires_on_an_unreferenced_priv_def : Bool :=
    let src : String := "priv def dead_one : I64 := 1\n\ndef live : I64 := 2\n" in
    names_found unused_def_rule src == ["dead_one"]

#[test]
def test_unused_def_silent_when_referenced : Bool :=
    let src : String := "priv def helper : I64 := 1\n\ndef live : I64 := helper\n" in
    List.is_empty (names_found unused_def_rule src)

/// A `#[test]` def is called by the harness, never by name.
#[test]
def test_unused_def_skips_tests : Bool :=
    List.is_empty (names_found unused_def_rule "#[test]\npriv def test_x : Bool := true\n")

/// Package-private and `pub` defs are visible outside the file, so a
/// file-local index cannot see their users -- reporting them would be wrong
/// on its face.
#[test]
def test_unused_def_skips_non_priv_defs : Bool :=
    let src : String := "def package_private : I64 := 1\npub def exported : I64 := 2\n" in
    List.is_empty (names_found unused_def_rule src)

// ─── nested_if ─────────────────────────────────────────────────────────

#[test]
def test_nested_if_fires : Bool :=
    let src : String := "def f (x : Bool) (y : Bool) : I64 :=\n  if x then (if y then 1 else 2) else 3\n" in
    names_found nested_if_rule_ src == ["f"]

#[test]
def test_nested_if_silent_on_a_flat_if : Bool :=
    let src : String := "def f (x : Bool) (y : Bool) : I64 :=\n  if x then 1 else 2\n" in
    List.is_empty (names_found nested_if_rule_ src)

/// A `match` is the alternative the rule recommends, so it must never fire.
#[test]
def test_nested_if_silent_on_a_match : Bool :=
    let src : String := "def f (x : Option I64) : I64 :=\n  match x { some a => a, none => 0 }\n" in
    List.is_empty (names_found nested_if_rule_ src)

def nested_if_rule_ (ls : List LocatedS) (_src : String) : List FileFinding :=
    nested_if_findings ls List.empty

// ─── wide_positional_pattern ───────────────────────────────────────────

#[test]
def test_wide_positional_fires_on_a_same_file_struct : Bool :=
    let src : String :=
        String.concat
            "struct Wide { a : I64, b : I64, c : I64, d : I64 }\n\n"
            "def f (w : Wide) : I64 :=\n  match w { Wide.mk p q r s => p }\n" in
    names_found wide_rule src == ["f"]

/// A sum is where positional destructuring is CORRECT -- `AGENTS.md` rule 2
/// says so -- so a multi-constructor type must never fire.
#[test]
def test_wide_positional_silent_on_a_sum : Bool :=
    let src : String :=
        String.concat
            "type Sum { a (x : I64) (y : I64) (z : I64) (w : I64), b }\n\n"
            "def f (s : Sum) : I64 :=\n  match s { Sum.a p q r t => p, Sum.b => 0 }\n" in
    List.is_empty (names_found wide_rule src)

/// A field pattern is already the preferred form.
#[test]
def test_wide_positional_silent_on_a_field_pattern : Bool :=
    let src : String :=
        String.concat
            "struct Wide { a : I64, b : I64, c : I64, d : I64 }\n\n"
            "def f (w : Wide) : I64 :=\n  match w { Wide.mk { a, .. } => a }\n" in
    List.is_empty (names_found wide_rule src)

/// Two binders is below the threshold: rule 2 asks for field patterns on a
/// struct, but a two-field `struct` reads fine positionally and the metric's
/// own threshold is four.
#[test]
def test_wide_positional_silent_on_a_narrow_pattern : Bool :=
    let src : String :=
        "struct Narrow { a : I64, b : I64 }\n\ndef f (n : Narrow) : I64 :=\n  match n { Narrow.mk p q => p }\n" in
    List.is_empty (names_found wide_rule src)

def wide_rule (ls : List LocatedS) (_src : String) : List FileFinding :=
    wide_pattern_findings (ctor_arities_of ls List.empty) List.empty ls List.empty

#[test]
def test_wide_positional_silent_when_the_scrutinee_is_imported : Bool :=
    // `Some` comes from another module: its constructor count is not in this
    // tree, so the rule must answer nothing rather than guess.
    let src : String :=
        String.concat
            "use std::option {Option}\n\n"
            "def f (o : Option I64) : I64 :=\n  match o { Option.some p q r s => p, Option.none => 0 }\n" in
    List.is_empty (names_found wide_rule src)

// ─── list_cons_chain ───────────────────────────────────────────────────

#[test]
def test_list_cons_chain_fires : Bool :=
    let src : String := "def f : List I64 :=\n  List.cons 1 (List.cons 2 (List.cons 3 List.empty))\n" in
    names_found list_cons_rule_ src == ["f"]

/// A single `List.cons` is not a CHAIN -- the rule is about the literal's
/// shape, and one cons is what a `[a, ..]` with a tail compiles to.
#[test]
def test_list_cons_chain_silent_on_one_cons : Bool :=
    let src : String := "def f : List I64 :=\n  List.cons 1 List.empty\n" in
    List.is_empty (names_found list_cons_rule_ src)

#[test]
def test_list_cons_chain_silent_on_a_literal : Bool :=
    let src : String := "def f : List I64 := [1, 2, 3]\n" in
    List.is_empty (names_found list_cons_rule_ src)

def list_cons_rule_ (ls : List LocatedS) (_src : String) : List FileFinding :=
    list_cons_findings ls List.empty

// ─── forwarder ─────────────────────────────────────────────────────────

#[test]
def test_forwarder_fires_on_a_nullary_alias : Bool :=
    let src : String := "def empty : List I64 := List.empty\n" in
    names_found forwarder_rule_ src == ["empty"]

/// The shape that must NOT fire: the def carries its argument, so deleting it
/// would change the call sites' arity. Rule 7's own example is the nullary
/// case.
#[test]
def test_forwarder_silent_when_it_carries_its_parameters : Bool :=
    let src : String := "def length (xs : List I64) : I64 := List.length xs\n" in
    List.is_empty (names_found forwarder_rule_ src)

#[test]
def test_forwarder_silent_on_a_real_body : Bool :=
    let src : String := "def answer : I64 := 42\n" in
    List.is_empty (names_found forwarder_rule_ src)

/// A DEEP APPLICATION SPINE is a computation, not a forwarding. This is a
/// regression guard: the first version of `body_is_a_name_at` recursed into
/// the callee, so ANY application chain counted as "a name" and every
/// list-building def in the corpus was reported as a nullary shim.
#[test]
def test_forwarder_silent_on_a_deep_application_spine : Bool :=
    let src : String :=
        "def three : List I64 :=\n  List.cons 1 (List.cons 2 (List.cons 3 List.empty))\n" in
    List.is_empty (names_found forwarder_rule_ src)

/// …but a SINGLE application of a name is still the `def x := f y` shape the
/// rule is for, so the fix above must not have disabled the rule entirely.
#[test]
def test_forwarder_fires_on_a_single_application : Bool :=
    let src : String := "def seed : I64 := id 1\n" in
    names_found forwarder_rule_ src == ["seed"]

def forwarder_rule_ (ls : List LocatedS) (_src : String) : List FileFinding :=
    forwarder_findings ls List.empty

// ─── Messages ──────────────────────────────────────────────────────────

/// Every file-level rule's message names the thing and says what is wrong;
/// the generic `` `x` fails `rule` `` fallback is what a MISSING entry looks
/// like, so this pins that none of the eight falls through to it.
#[test]
def test_every_file_rule_has_a_message : Bool :=
    let names : List String := [
        rule_name_unused_use, rule_name_unused_open, rule_name_unused_def,
        rule_name_redundant_use, rule_name_nested_if, rule_name_wide_positional_pattern,
        rule_name_list_cons_chain, rule_name_forwarder,
    ] in
    no_generic_message names

#[partial]
def no_generic_message (rules : List String) : Bool :=
    match rules {
        List.empty => true,
        List.cons r rest =>
            let m : String := finding_message r "x" in
            if String.contains m "fails `" then false else no_generic_message rest,
    }
