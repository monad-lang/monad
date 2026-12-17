/// The lint driver: read a file, parse it with the compiler's own front end,
/// run every rule, and turn the names each rule answered into located
/// diagnostics.
///
/// TWO PARSE CALLS, and each is the compiler's own:
///
///   * `decls_skip` (`lang::parser`) for the `ParseDecl` list the RULES walk.
///     This is the pre-lowering tree, which is where a declaration's
///     `#[...]` attributes still exist: `lower_parse_decl_kind` maps
///     `ParseDeclKind.attrs_d _attrs inner` to its inner declaration, so an
///     attribute on a `use`/`open` is GONE one stage later.
///   * `decl_ranges_of_source` (`lang::module`) for one `SourceRange` per
///     declaration, in source order. This is the compiler's own line/column
///     scan (`resolve_offsets_in_file`), so a lint position and a `check`
///     position for the same declaration cannot disagree.
///
/// `decls_parser_located_with_ranges` would answer both in one call, but its
/// second half is the LOWERED `Decl` list, not the parse tree -- and the
/// rules need the tree. Two parses of the same text is the price of reading
/// the stage that still has attributes.
///
/// ─── `decls_skip` IS ALWAYS CALLED WITH ITS LEADING SKIP ───────────────
///
/// `decls_skip` applies `decl_parser` to its input as-is, and a declaration
/// parser only skips a leading comment if it happens to route through
/// `opt_attributes` -- which is why this was a real, SHAPE-DEPENDENT bug and
/// not a uniform one. Measured on this corpus, with a `/// header` in front
/// of a single declaration:
///
///     type / struct / def / defmacro   bare: 1 declaration   (they skip it)
///     use / open / class / instance / infix
///                                      bare: 0 declarations, text unconsumed
///
/// So every entry point in `lang/parser.mo` does the skipping itself and
/// hands `decls_skip` `skip_docstrings (skip_spaces input)` --
/// `decls_parser`, `decls_parser_located`, `decls_parser_located_cfg` and
/// `decls_parser_located_with_ranges` all spell that same prelude.
///
/// Calling it BARE is not a clean failure either way. `decls_try`'s lenient
/// arm answers SUCCESS carrying whatever it accumulated, so a file that opens
/// with a comment in front of a `use` comes back as `success <whole file>
/// List.empty`: zero declarations, no diagnostic, and a file that lints clean
/// because nothing was ever looked at. Measured: `init/src/view.mo` (5
/// single-constructor types) reported 0 findings bare and 5 with the prelude,
/// and 69 of the 72 files that should have reported were silent.
///
/// `lint_parse` is shaped to make it impossible twice over: the prelude is
/// applied, AND a non-empty remainder is reported as a truncated parse rather
/// than a clean one.
///
/// `decls_skip` RETURNS ITS DECLARATIONS IN SOURCE ORDER -- which is worth
/// stating because the code reads as if it does not. `decls_try` conses onto
/// an accumulator, but each recursive step passes the post-`skip_spaces`
/// REMAINDER, so the text it walks shrinks from the front while `acc` grows
/// from the front: the two reversals cancel. Verified against the real parser
/// on a three-declaration file (`type`/`def`/`type` stayed in that order)
/// before this comment replaced an earlier "it reverses, so un-reverse it"
/// that was measurably wrong and mispaired every range by one.
///
/// The LAST element can be an empty declaration: `decls_try` succeeds once at
/// end-of-input and conses whatever `decl_fail_to_unknown` produced. It
/// contributes no findings, and it is why a fixture ending in `}` parses to
/// one more declaration than it has.
///
/// The ranges are NOT read from `ParseSpan`. A `ParseDecl`'s `start_rem` is
/// where `decls_skip`'s recursion started, which is after the whitespace it
/// skipped -- so it can land on the PREVIOUS declaration's trailing space.
/// `build_loc_table` tolerates that because it looks a `start_rem` up by the
/// same `start_rem`; a driver pairing two lists would not.

use lang::cfg {CfgEnv}
use lang::module {DeclRange, decl_range_span, decl_ranges_of_source}
use lang::parser {decls_parser_located_cfg_s, decls_skip, skip_docstrings}
use lang::parser::whitespace {skip_spaces}
use lang::surface {DeclS}
use lang::types {AttrArg, Attribute, Location, ParseDecl, ParseDeclKind, SourceRange, show_identifier}
use parsec::core {ParseResult, Text}
use parsec::input {Input}
use lib::config {LintConfig, LintLevel, effective_level, level_name, level_reports}
use lib::diagnostic {LintDiagnostic, mk_lint}
use lib::rules {
    ctor_name_findings, def_name_findings, rule_name_ctor_name_case, rule_name_def_name_case,
    rule_name_single_ctor_type, rule_name_type_name_case, rule_name_type_var_case,
    single_ctor_type_findings, type_name_findings, type_var_findings,
}
use lib::rules_unused {
    redundant_use_findings, rule_name_redundant_use, rule_name_unused_def, rule_name_unused_open,
    rule_name_unused_use, unused_def_findings, unused_open_findings, unused_use_findings,
}
use lib::rules_style {
    ctor_arities_of, forwarder_findings, list_cons_findings, nested_if_findings,
    rule_name_forwarder, rule_name_list_cons_chain, rule_name_nested_if,
    rule_name_wide_positional_pattern, wide_pattern_findings,
}
use lib::refs {index_of_file, index_of_file_source}
use lib::finding {
    FileFinding, FileRule, LocatedS, file_rule_check, file_rule_default_level, file_rule_name,
    located_s_decl, located_s_location,
}

// ─── A rule, as a record ───────────────────────────────────────────────
//
// A record with a `check` FIELD, not a `LintRule` class. A class would make
// every rule an instance witness and a heterogeneous registry awkward
// (`List Rule` would have to pass dictionaries as values); a plain record
// plus a static list gives name lookup, a trivial `--list-rules`, and no
// typeclass machinery at all.
//
// `default_level` is per rule because the rules' false-positive rates differ
// by an order of magnitude: `single_ctor_type` has none but ~58 legitimate
// hits in this corpus, so it ships `allow` until a project opts in.

pub struct Rule {
    name : String,
    default_level : LintLevel,
    /// The names this rule rejects for one declaration kind.
    check : ParseDeclKind -> List String,
}

pub def rule_name (r : Rule) : String := r.name

pub def rule_default_level (r : Rule) : LintLevel := r.default_level

/// Apply a rule to one declaration kind.
pub def rule_findings (r : Rule) (k : ParseDeclKind) : List String := (rule_check r) k

pub def rule_check (r : Rule) : ParseDeclKind -> List String := r.check

pub def all_rules : List Rule := [
    Rule.mk rule_name_type_name_case LintLevel.warn type_name_findings,
    Rule.mk rule_name_def_name_case LintLevel.warn def_name_findings,
    Rule.mk rule_name_ctor_name_case LintLevel.warn ctor_name_findings,
    Rule.mk rule_name_type_var_case LintLevel.warn type_var_findings,
    Rule.mk rule_name_single_ctor_type LintLevel.allow single_ctor_type_findings,
]

/// The registry an ENUMERATOR reads: every rule the linter can fire, from
/// either registry, as one name/level pair.
///
/// A PROJECTION of the two source lists, not a third list to maintain. It has
/// to be a projection: the two lists hold different function types
/// (`ParseDeclKind -> List String` against
/// `List LocatedS -> String -> List FileFinding`), so a common supertype would
/// have to erase them both -- and an erased `check` is one no caller could
/// run. Pairing each rule's name with its level and dropping the check is the
/// only shape that serves an enumerator.
///
/// Being derived is what makes this correct by construction: there is no
/// second list to forget to add a rule to, so `--list-rules` and the `--deny`
/// name check cannot go out of step with what the linter actually fires.
/// (A hand-written third list was the earlier shape; the drift it invites is
/// real, and a test guarding it would only be checking that two copies still
/// matched.)
pub struct RuleInfo {
    name : String,
    default_level : LintLevel,
}

pub def rule_info_name (i : RuleInfo) : String := i.name

pub def rule_info_default_level (i : RuleInfo) : LintLevel := i.default_level

#[partial]
pub def rule_infos_of (rs : List Rule) : List RuleInfo :=
    match rs {
        List.empty => List.empty,
        List.cons r rest => List.cons (RuleInfo.mk (rule_name r) (rule_default_level r)) (rule_infos_of rest),
    }

#[partial]
pub def file_rule_infos_of (rs : List FileRule) : List RuleInfo :=
    match rs {
        List.empty => List.empty,
        List.cons r rest =>
            List.cons (RuleInfo.mk (file_rule_name r) (file_rule_default_level r))
                (file_rule_infos_of rest),
    }

pub def registry : List RuleInfo :=
    List.append (rule_infos_of all_rules) (file_rule_infos_of all_file_rules)

/// Every rule name, both registries, in listing order.
pub def rule_names : List String := rule_names_of_infos registry

/// The FILE-level registry. Each `check` is `List LocatedS -> List FileFinding`;
/// the rules that need a file-wide index (`unused_*)` build it from the list
/// they are handed, and the style rules that need same-file type information
/// (`wide_positional_pattern`) collect it the same way. Nothing here needs a
/// mote table or a second file -- see each rule's own note for what that
/// excludes and why the exclusion is the correct scope rather than a gap.
pub def all_file_rules : List FileRule := [
    FileRule.mk rule_name_unused_use LintLevel.warn unused_use_rule,
    FileRule.mk rule_name_unused_open LintLevel.warn unused_open_rule,
    FileRule.mk rule_name_unused_def LintLevel.allow unused_def_rule,
    FileRule.mk rule_name_redundant_use LintLevel.warn redundant_use_rule,
    FileRule.mk rule_name_nested_if LintLevel.warn nested_if_rule,
    FileRule.mk rule_name_wide_positional_pattern LintLevel.warn wide_pattern_rule,
    FileRule.mk rule_name_list_cons_chain LintLevel.allow list_cons_rule,
    FileRule.mk rule_name_forwarder LintLevel.allow forwarder_rule,
]

// Each file rule as a nullary function, so the registry entry is one name
// and the index build is named once rather than repeated inline. The rule
// modules take an accumulator (they are written as tail-recursive walks);
// the registry wants a total function, so the `List.empty` seed lives here.

def unused_use_rule (ls : List LocatedS) (src : String) : List FileFinding :=
    unused_use_findings (index_of_file_source src (decls_of ls)) ls List.empty

def unused_open_rule (ls : List LocatedS) (src : String) : List FileFinding :=
    unused_open_findings (index_of_file_source src (decls_of ls)) ls List.empty

/// `unused_def` uses the SOURCE-FREE index on purpose: the textual fallback
/// would silence a dead def whenever its name appears in a comment, which is
/// exactly the wrong direction for a rule that names a declaration to delete.
def unused_def_rule (ls : List LocatedS) (_src : String) : List FileFinding :=
    unused_def_findings (index_of_file (decls_of ls)) ls List.empty

def redundant_use_rule (ls : List LocatedS) (_src : String) : List FileFinding :=
    redundant_use_findings ls List.empty

def nested_if_rule (ls : List LocatedS) (_src : String) : List FileFinding :=
    nested_if_findings ls List.empty

def wide_pattern_rule (ls : List LocatedS) (_src : String) : List FileFinding :=
    wide_pattern_findings (ctor_arities_of ls List.empty) List.empty ls List.empty

def list_cons_rule (ls : List LocatedS) (_src : String) : List FileFinding :=
    list_cons_findings ls List.empty

def forwarder_rule (ls : List LocatedS) (_src : String) : List FileFinding :=
    forwarder_findings ls List.empty

/// The surface declarations of a located list, for the reference index.
#[partial]
pub def decls_of (ls : List LocatedS) : List DeclS :=
    match ls {
        List.empty => List.empty,
        List.cons l rest => List.cons (located_s_decl l) (decls_of rest),
    }

#[partial]
def rule_names_of_infos (rs : List RuleInfo) : List String :=
    match rs {
        List.empty => List.empty,
        List.cons r rest => List.cons (rule_info_name r) (rule_names_of_infos rest),
    }

/// One rule as `--list-rules` prints it: `name<TAB>default-level`, a tab so
/// `column -t` lines it up -- which is what a reader deciding what to
/// `--deny` wants.
///
/// This lives in the LIBRARY rather than at either call site on purpose, and
/// the reason is a real bug rather than tidiness: `monad lint` and the
/// standalone `monad-lint` each had their own copy, and they had already
/// drifted -- one printed `name` and the other `name<TAB>level`, from the
/// same registry. That is exactly the disagreement the library-with-a-thin-
/// bin split exists to make impossible, so the rendering is one definition
/// two callers share.
///
/// `RuleInfo` carries no function, so the field reads here are ordinary --
/// this is the shape the two registries are projected INTO precisely so the
/// rendering does not have to match on an affine record per registry.
pub def rule_info_line (i : RuleInfo) : String :=
    String.concat_all [rule_info_name i, "\t", level_name (rule_info_default_level i)]

#[partial]
pub def rule_lines_of_infos (rs : List RuleInfo) : List String :=
    match rs {
        List.empty => List.empty,
        List.cons r rest => List.cons (rule_info_line r) (rule_lines_of_infos rest),
    }

/// The whole registry as `--list-rules` prints it, in declaration order:
/// declaration rules first, then file rules.
pub def rule_lines : List String := rule_lines_of_infos registry

// ─── Parsing one file ──────────────────────────────────────────────────

/// A file as the linter sees it: its path, its text, the pre-lowering parse
/// the declaration rules walk, its surface tree, and the compiler's
/// per-declaration ranges.
///
/// THREE TREES, and each is the compiler's own, kept apart because they are
/// three different questions:
///
///   * `parse_decls` -- the PRE-lowering `ParseDecl` list. This is where a
///     declaration's `#[...]` attributes still exist, including the ones on
///     a `use`/`open` (which the parser wraps in `ParseDeclKind.attrs_d` and
///     lowering then unwraps away). Declaration-level rules and `#[allow]`
///     both read this stage.
///   * `surface_decls` -- the surface (`DeclS`) twin, produced by the same
///     located entry point the compiler's own `use`-completeness gate calls.
///     FILE-level rules read this, because `lang::use_completeness.decl_refs`
///     is written against it; it is the stage where a reference has a
///     name path and an axis, which a `ParseTerm` walk would have to
///     rebuild by hand.
///   * `ranges` -- one `SourceRange` per declaration, for positions.
///
/// `ranges` is paired with `surface_decls`, NOT with `parse_decls`. That is
/// a correctness point and not an implementation detail: `decl_ranges_of_source`
/// runs `decls_parser_located_with_ranges`, which filters `#[cfg]`-false
/// declarations and flattens `with Dotted.Name { ... }` blocks before it
/// reports a range, so its list is aligned with the SURFACE tree by
/// construction. The raw parse is a different length whenever either feature
/// is used -- exactly the files where a misaligned pairing would put a
/// finding on the wrong line.
pub struct LintFile {
    path : String,
    source : String,
    parse_decls : List ParseDecl,
    surface_decls : List DeclS,
    ranges : List DeclRange,
}

pub def lint_file_path (f : LintFile) : String := f.path

pub def lint_file_source (f : LintFile) : String := f.source

pub def lint_file_parse_decls (f : LintFile) : List ParseDecl := f.parse_decls

pub def lint_file_surface_decls (f : LintFile) : List DeclS := f.surface_decls

pub def lint_file_ranges (f : LintFile) : List DeclRange := f.ranges

/// A file's parse, or the reason it was skipped. `lint_failed` carries text
/// because a file that does not parse must be REPORTED and skipped, never
/// linted against a half-built declaration list.
pub type LintParse {
    lint_ok (LintFile),
    lint_failed (String),
}

/// Parse `src` for linting, with the same leading skip every entry point in
/// `lang/parser.mo` applies (`see this module's header`).
///
/// A TRUNCATED walk is a FAILED parse, not a clean one. `decls_skip`'s
/// lenient arm reports success with whatever it reached, so a `success`
/// carrying text it never consumed means `decl_parser` rejected that text --
/// and linting the prefix would report findings about a program the user did
/// not write while silently ignoring the rest of the file. The remainder is
/// compared after the same skip, because it is the leftover declaration text
/// that matters and not the blank lines around it.
///
/// The failure arm short-circuits before the range scan, because a range list
/// over text that did not parse is not worth computing.
pub def lint_parse (path : String) (src : String) : LintParse :=
    match decls_skip (skip_docstrings (skip_spaces (Text.of_string src))) List.empty {
        ParseResult.success rem ds =>
            if Input.at_end (skip_docstrings (skip_spaces rem))
            then LintParse.lint_ok (mk_lint_file path src ds)
            else LintParse.lint_failed (parse_failure_message path),
        ParseResult.fail _ => LintParse.lint_failed (parse_failure_message path),
    }

/// The surface tree for `src`: the SAME entry point the compiler's own
/// `use`-completeness gate uses (`lang::module`'s `pre_expansion_parse`), so
/// a file-level rule sees the references the compiler sees.
///
/// A `fail` here answers the empty list rather than failing the file: the
/// lenient `decls_skip` walk above already decided whether this file parses.
/// The two can disagree only by `decls_parser_located_cfg_s` being stricter
/// about the tail, and in that case the file-level rules run over nothing --
/// a false negative, never a wrong finding.
pub def surface_decls_of (src : String) : List DeclS :=
    match decls_parser_located_cfg_s CfgEnv.empty (Text.of_string src) {
        ParseResult.success _rem ds => ds,
        ParseResult.fail _ => List.empty,
    }

def mk_lint_file (path : String) (src : String) (ds : List ParseDecl) : LintFile :=
    let surface : List DeclS := surface_decls_of src in
    LintFile.mk path src ds surface (decl_ranges_of_source src)

/// The parse diagnostic this module can give without re-implementing the
/// parser's error rendering. `decls_skip`'s `fail` arm is the END of a
/// lenient walk, not a diagnostic, so the located version belongs to
/// `monad check` -- which already re-parses strictly for exactly this reason.
pub def parse_failure_message (path : String) : String :=
    String.concat path
        " could not be parsed, so it was not linted. Run `monad check` for the located error."

// ─── Pairing declarations with their ranges ────────────────────────────

/// A declaration and the range it occupies. `range` is `none` when the range
/// list ran short -- reported honestly rather than papered over with a
/// zero-width range at the origin.
pub struct Located {
    decl : ParseDecl,
    range : Option SourceRange,
}

pub def located_decl (l : Located) : ParseDecl := l.decl

pub def located_range (l : Located) : Option SourceRange := l.range

/// The first line of a finding's range. `SourceRange.start` is a `Location`
/// already, so no second scan is needed.
pub def located_location (l : Located) : Option Location :=
    match l.range {
        Option.none => Option.none,
        Option.some sr => Option.some sr.start,
    }

/// Zip declarations against ranges. A short `ranges` list yields `none` for
/// the whole tail rather than stopping: every declaration is still linted,
/// and one without a range renders as `<file>:-:-`, which is the honest and
/// visible answer.
///
/// ONE self-recursive def rather than a `pair_decls`/`pair_one` pair. Those
/// two called EACH OTHER, so neither called itself -- which is what the
/// termination checker and `scripts/style_metrics.py`'s
/// `partial_attr_no_self_call` both read, and it forced an unnecessary
/// `#[partial]` on each. Folding the range test into the `List.cons` arm makes
/// the recursion direct, so the attribute goes and the check is a real one
/// again rather than an escape hatch.
pub def pair_decls
    (ds : List ParseDecl) (rs : List DeclRange) (acc : List Located) : List Located :=
    match ds {
        List.empty => reverse_located acc List.empty,
        List.cons d rest =>
            match rs {
                List.empty =>
                    rest_without_ranges rest (List.cons (Located.mk d Option.none) acc),
                List.cons r rrest =>
                    pair_decls rest rrest
                        (List.cons (Located.mk d (Option.some (decl_range_span r))) acc),
            },
    }

/// The tail after the ranges run out: every remaining declaration is still
/// linted, just without a position.
#[partial]
def rest_without_ranges (ds : List ParseDecl) (acc : List Located) : List Located :=
    match ds {
        List.empty => reverse_located acc List.empty,
        List.cons d rest => rest_without_ranges rest (List.cons (Located.mk d Option.none) acc),
    }

#[terminating]
def reverse_located (xs : List Located) (acc : List Located) : List Located :=
    match xs {
        List.empty => acc,
        List.cons x rest => reverse_located rest (List.cons x acc),
    }

/// The declaration rules' walk: raw `ParseDecl`s paired with ranges.
///
/// ─── THE ALIGNMENT GUARD ───────────────────────────────────────────────
///
/// `ranges` is aligned with the SURFACE tree (`LintFile`'s note says why), and
/// the raw parse is NOT the surface tree: `cfg_filter_parse_decls` drops
/// `#[cfg]`-false declarations and unwraps `attrs_d`, and lowering expands one
/// `with Dotted.Name { ... }` declaration into its inner ones. So the two
/// lists agree in length and order for a file that uses neither feature --
/// which is almost every file -- and can disagree in both for a file that
/// uses one.
///
/// This function therefore pairs only when the lengths MATCH, and otherwise
/// gives every declaration `none` as its range. That renders as
/// `<file>:-:-`: ugly, and visibly a missing position rather than a position
/// that happens to be wrong. A finding on the wrong line is worse than a
/// finding with no line -- an editor jumps somewhere the code is fine, and the
/// user has no way to tell that from a real finding.
///
/// The alternative -- aligning the two trees properly -- is what the FILE
/// rules already do, by reading the surface tree throughout. The declaration
/// rules cannot, because `#[allow]` is only present pre-lowering; see
/// `rules.mo`'s header. So this path keeps the attributes and accepts the
/// degraded position, and `located_surface` keeps the position and accepts
/// that `use`/`open` have no attributes there.
pub def located_decls (f : LintFile) : List Located :=
    let raw : List ParseDecl := lint_file_parse_decls f in
    let rs : List DeclRange := lint_file_ranges f in
    if I64.beq (List.length raw) (List.length rs)
    then pair_decls raw rs List.empty
    else raw_without_ranges raw List.empty

#[partial]
def raw_without_ranges (ds : List ParseDecl) (acc : List Located) : List Located :=
    match ds {
        List.empty => reverse_located acc List.empty,
        List.cons d rest => raw_without_ranges rest (List.cons (Located.mk d Option.none) acc),
    }

/// `Located` is a `ParseDecl` and an `Option SourceRange`, both immutable;
/// a field-wise duplicate is a value copy.
pub instance Copy Located {
    def copy (l : Located) : Pair Located Located :=
        match l {
            mk decl range =>
                let a : Located := { decl := decl, range := range } in
                let b : Located := { decl := decl, range := range } in
                Pair.pair a b,
        }
}

// ─── The surface twin: declarations for the FILE-level rules ───────────
//
// `Located` above carries a `ParseDecl`, which is what a declaration-level
// rule and `#[allow]` need. A file-level rule needs the SURFACE tree instead
// (`lang::use_completeness.decl_refs` is written against `DeclS`), so it gets
// its own located type rather than forcing either side to convert.
//
// The two lists are different lengths on purpose and the difference is not a
// bug to reconcile: `decl_ranges_of_source` runs the cfg-FILTERED, `with`-
// flattened lowering, so `ranges` is aligned with the surface tree by
// construction. Pairing the surface tree with it is therefore the exact
// pairing; pairing the raw parse with it would drift in any file that uses
// `#[cfg]` or a `with` block.


pub def pair_surface
    (ds : List DeclS) (rs : List DeclRange) (acc : List LocatedS) : List LocatedS :=
    match ds {
        List.empty => reverse_located_s acc List.empty,
        List.cons d rest =>
            match rs {
                List.empty =>
                    surface_without_ranges rest (List.cons (LocatedS.mk d Option.none) acc),
                List.cons r rrest =>
                    pair_surface rest rrest
                        (List.cons (LocatedS.mk d (Option.some (decl_range_span r))) acc),
            },
    }

#[partial]
def surface_without_ranges (ds : List DeclS) (acc : List LocatedS) : List LocatedS :=
    match ds {
        List.empty => reverse_located_s acc List.empty,
        List.cons d rest => surface_without_ranges rest (List.cons (LocatedS.mk d Option.none) acc),
    }

#[terminating]
def reverse_located_s (xs : List LocatedS) (acc : List LocatedS) : List LocatedS :=
    match xs {
        List.empty => acc,
        List.cons x rest => reverse_located_s rest (List.cons x acc),
    }

/// The surface declarations with positions: what a file-level rule walks.
pub def located_surface (f : LintFile) : List LocatedS :=
    pair_surface (lint_file_surface_decls f) (lint_file_ranges f) List.empty


// ─── Running the rules ─────────────────────────────────────────────────

/// Every finding for one located declaration, from every rule.
///
/// The rule is applied to the declaration's KIND, so a rule that does not
/// care about this kind answers `List.empty` -- the no-match arm IS the
/// per-rule kind filter, which is why the registry needs none.
#[partial]
pub def decl_findings
    (path : String) (config : LintConfig) (rules : List Rule) (l : Located)
    (acc : List LintDiagnostic) : List LintDiagnostic :=
    match rules {
        List.empty => acc,
        List.cons rule rest =>
            decl_findings path config rest l
                (List.append acc (one_rule_findings path config rule l)),
    }

/// One rule's findings for one declaration. The level is consulted first, so
/// an `allow`-level rule costs a lookup and nothing else.
///
/// The rule's NAME and LEVEL are threaded rather than the `Rule` record: a
/// `Rule` holds a function, so it is affine and reading three of its fields
/// would be three uses. Its name and default level are the whole of what a
/// diagnostic needs.
def one_rule_findings (path : String) (config : LintConfig) (rule : Rule) (l : Located)
    : List LintDiagnostic :=
    one_rule_at path config (rule_name rule) (rule_default_level rule) (rule_check rule) l

def one_rule_at
    (path : String) (config : LintConfig) (name : String) (default : LintLevel)
    (check : ParseDeclKind -> List String) (l : Located) : List LintDiagnostic :=
    let level : LintLevel := effective_level default config name in
    if Bool.not (level_reports level) then List.empty
    else if suppressed name l then List.empty
    else names_to_diags path name l (check (decl_kind_of l)) List.empty

// ─── `#[allow <rule>]`, at declaration scope ───────────────────────────
//
// The linter can honour this where the COMPILER cannot, and the asymmetry is
// worth stating because it is easy to get backwards: lowering unwraps
// `ParseDeclKind.attrs_d` (`lang/src/parser/lower_parse.mo:1260`) so the
// attribute is gone from every `Decl`, while the linter's declaration
// registry walks the PRE-lowering `ParseDecl` where it still exists. So the
// suppression is a linter feature precisely because the linter reads the
// earlier stage -- see `rules.mo`'s header, which predicted this.
//
// Scope: ONE declaration. A file-wide `#![allow]` and `mote.toml [lint]` are
// `plans/implementations/linter.md` Phase 3 and are not here.

/// Whether this declaration carries `#[allow <rule>]` (or `#[allow all]`).
///
/// The rule name is matched against the attribute's ARGUMENTS, not its name:
/// the spelling is `#[allow unused_open]`, so `allow` is the attribute and
/// `unused_open` is an argument. `#[allow [a b]]` (the group form the plan
/// specifies) is matched item by item.
#[partial]
def suppressed (rule : String) (l : Located) : Bool :=
    let attrs : List (List Attribute) := attr_lists_of l in
    if List.is_empty attrs then false else allow_grants rule attrs

/// The attribute lists attached to a declaration's kind. `attrs_d` is one of
/// them; a `use`/`open` has no other slot, which is why this exists.
def attr_lists_of (l : Located) : List (List Attribute) :=
    let d : ParseDecl := located_decl l in
    attr_lists_of_kind d.kind

#[partial]
def attr_lists_of_kind (k : ParseDeclKind) : List (List Attribute) :=
    match k {
        ParseDeclKind.attrs_d attrs _inner => List.cons attrs List.empty,
        ParseDeclKind.def_d pd => List.cons pd.attrs List.empty,
        ParseDeclKind.inductive_d pi => List.cons pi.attrs List.empty,
        ParseDeclKind.struct_d ps => List.cons ps.attrs List.empty,
        ParseDeclKind.def_macro_d pd => List.cons pd.attrs List.empty,
        ParseDeclKind.decl_gen_d _n _p _ds attrs => List.cons attrs List.empty,
        _ => List.empty,
    }

#[partial]
def allow_grants (rule : String) (lists : List (List Attribute)) : Bool :=
    match lists {
        List.empty => false,
        List.cons attrs rest =>
            if allow_list_grants rule attrs then true else allow_grants rule rest,
    }

#[partial]
def allow_list_grants (rule : String) (attrs : List Attribute) : Bool :=
    match attrs {
        List.empty => false,
        List.cons a rest =>
            if Bool.and (is_allow a) (attr_args_grant rule a)
            then true
            else allow_list_grants rule rest,
    }

def is_allow (a : Attribute) : Bool :=
    String.beq (show_identifier a.name) "allow"

/// Whether this `#[allow ...]`'s arguments name `rule` or `all`. An
/// `#[allow]` with NO arguments grants nothing: it is a typo, and treating
/// it as "allow everything" would silence a whole declaration by accident.
#[partial]
def attr_args_grant (rule : String) (a : Attribute) : Bool :=
    let args : List AttrArg := a.args in
    if List.is_empty args then false else args_grant rule args

#[partial]
def args_grant (rule : String) (args : List AttrArg) : Bool :=
    match args {
        List.empty => false,
        List.cons arg rest =>
            if arg_text_is_rule rule arg then true else args_grant rule rest,
    }

/// One attribute argument as written. `AttrArg` is a name, a string, a
/// number or a group; every spelling of a rule name is accepted, because
/// `#[allow "unused_use"]`, `#[allow unused_use]` and the group form
/// `#[allow [unused_use]]` should not mean three different things.
def arg_text_is_rule (rule : String) (arg : AttrArg) : Bool :=
    word_is_rule rule (attr_arg_words arg)

#[partial]
def word_is_rule (rule : String) (words : List String) : Bool :=
    match words {
        List.empty => false,
        List.cons w rest =>
            if Bool.or (String.beq w rule) (String.beq w "all") then true
            else word_is_rule rule rest,
    }

/// The words one attribute argument contributes. A group contributes its
/// items; every other form contributes its own text (a number contributes
/// nothing, since no rule is named by one).
def attr_arg_words (arg : AttrArg) : List String :=
    match arg {
        AttrArg.ident id => List.cons (show_identifier id) List.empty,
        AttrArg.str s => List.cons s List.empty,
        AttrArg.num _n => List.empty,
        AttrArg.named _n v => attr_arg_words v,
        AttrArg.group items => attr_list_words items List.empty,
    }

#[partial]
def attr_list_words (args : List AttrArg) (acc : List String) : List String :=
    match args {
        List.empty => acc,
        List.cons a rest => attr_list_words rest (List.append acc (attr_arg_words a)),
    }


/// A located declaration's kind, read once.
def decl_kind_of (l : Located) : ParseDeclKind :=
    let d : ParseDecl := located_decl l in d.kind

// ─── File-level rules ──────────────────────────────────────────────────
//
// A declaration-level rule answers "what is wrong with THIS decl", which is
// the wrong question for every hygiene rule: "this imported name is never
// referenced" is a statement about the whole file. Those rules get their own
// registry rather than a widened `Rule`, and the reason is not tidiness --
// widening `check` to take a `LintFile` would make the four working
// declaration rules read a file they never look at, and the `allow`-level
// short circuit that makes an unopted rule free would have to move into
// every rule.
//
// The types (`FileRule`, `FileFinding`, `LocatedS`) live in `finding.mo`
// so this module and the rule modules depend on them ONE way; see that
// module's header for the cycle that forced the split.

/// Every file-level rule's findings, re-levelled and rendered.
///
/// The level is consulted BEFORE the rule runs, so an `allow`-level file
/// rule costs a lookup and nothing else -- the same property the
/// declaration path has, and the reason the two registries share a level
/// model instead of each inventing one.
///
/// `raw` is the PRE-lowering located list, and it is threaded only so
/// `#[allow]` can be honoured: a `use`/`open` carries its attributes there
/// (`ParseDeclKind.attrs_d`) and nowhere else, because lowering unwraps them.
#[partial]
pub def file_findings
    (path : String) (config : LintConfig) (rules : List FileRule) (ls : List LocatedS)
    (raw : List Located) (src : String) (acc : List LintDiagnostic) : List LintDiagnostic :=
    match rules {
        List.empty => acc,
        List.cons r rest =>
            file_findings path config rest ls raw src
                (List.append acc (one_file_rule_findings path config r ls raw src)),
    }

def one_file_rule_findings
    (path : String) (config : LintConfig) (r : FileRule) (ls : List LocatedS)
    (raw : List Located) (src : String) : List LintDiagnostic :=
    let name : String := file_rule_name r in
    let level : LintLevel := effective_level (file_rule_default_level r) config name in
    if Bool.not (level_reports level) then List.empty
    else
        let found : List FileFinding := apply_file_check (file_rule_check r) ls src in
        file_findings_to_diags path name (drop_allowed name raw found List.empty) List.empty

/// Apply one file rule through a single binding. A `FileRule` holds a
/// function, so reading `file_rule_check r` twice would be two uses of an
/// affine binder.
def apply_file_check (check : List LocatedS -> String -> List FileFinding)
    (ls : List LocatedS) (src : String) : List FileFinding := check ls src

// `#[allow]` FOR FILE RULES is applied here, and it has to read the RAW
// tree: a `use`/`open` carries its attributes only in `ParseDeclKind.attrs_d`,
// which lowering unwraps away, so the surface declaration has none. The two
// trees are matched by SOURCE POSITION rather than by list index -- a `with`
// block expands one raw declaration into several surface ones, so an index
// would attach an attribute to the wrong declaration in exactly the files
// that use the feature.

/// The findings of one file rule with `#[allow <rule>]` applied per finding.
#[partial]
pub def drop_allowed
    (rule : String) (raw : List Located) (fs : List FileFinding) (acc : List FileFinding)
    : List FileFinding :=
    match fs {
        List.empty => acc,
        List.cons f rest =>
            if finding_allowed rule raw f
            then drop_allowed rule raw rest acc
            else drop_allowed rule raw rest (List.cons f acc),
    }

/// Whether the declaration this finding is about carries `#[allow <rule>]`.
///
/// ─── KNOWN LIMITATION: no suppression without a position ───
///
/// Matching is by source position, and `located_s_location` answers `none`
/// whenever the surface declaration could not be paired with a range. In that
/// case this answers `false` -- the finding is NOT suppressed.
///
/// That is not a corner case: `located_decls` degrades to
/// no-positions-for-anyone when the raw parse and the range list differ in
/// length, which is every file using `#[cfg]` or a `with` block (see its own
/// note). So in a file that uses either feature, `#[allow]` on a `use`/`open`
/// silently stops working, and the user sees the warning they suppressed.
///
/// Measured, not inferred: `test_allow_is_lost_in_a_cfg_file` pins the
/// current behaviour, and `test_cfg_file_reports_without_allow` is its control
/// -- the same file without the `#[allow]`, so the fixture is known to parse
/// and the rule is known to fire. The direction of the failure is the SAFE
/// one: a suppression that under-fires shows a warning rather than hiding a
/// real finding, which is why this ships documented instead of blocking the
/// rules.
///
/// The fix is to stop matching on POSITION: carry a declaration identity from
/// the rule (a `DeclS` discriminant plus the name it introduces has a
/// counterpart in `ParseDeclKind`) and join the two trees on that. That is a
/// real design change to `FileFinding`, so it is a follow-up rather than
/// something to bolt onto this branch.
#[partial]
def finding_allowed (rule : String) (raw : List Located) (f : FileFinding) : Bool :=
    match located_s_location f.decl {
        Option.none => false,
        Option.some loc => allowed_at rule loc raw,
    }

#[partial]
def allowed_at (rule : String) (loc : Location) (raw : List Located) : Bool :=
    match raw {
        List.empty => false,
        List.cons l rest =>
            if located_is_at loc l
            then raw_decl_allows rule l
            else allowed_at rule loc rest,
    }

#[partial]
def located_is_at (loc : Location) (l : Located) : Bool :=
    match located_location l {
        Option.none => false,
        Option.some b => loc_eq loc b,
    }

#[partial]
def raw_decl_allows (rule : String) (l : Located) : Bool :=
    let attrs : List (List Attribute) := attr_lists_of l in
    if List.is_empty attrs then false else allow_grants rule attrs

def loc_eq (a : Location) (b : Location) : Bool :=
    Bool.and (I64.beq a.line b.line) (I64.beq a.column b.column)

#[partial]
def file_findings_to_diags
    (path : String) (rule : String) (fs : List FileFinding) (acc : List LintDiagnostic)
    : List LintDiagnostic :=
    match fs {
        List.empty => acc,
        List.cons f rest =>
            let d : LintDiagnostic :=
                mk_lint rule (finding_message rule f.name) path
                    (located_s_location f.decl) (finding_help rule) in
            file_findings_to_diags path rule rest (List.cons d acc),
    }

/// The names a rule rejected, as diagnostics. Each shares the declaration's
/// location: a finding is about the declaration, and `Location`-level spans
/// inside a body are what `Term.ctx` would be needed for.
#[partial]
def names_to_diags
    (path : String) (rule : String) (l : Located) (names : List String)
    (acc : List LintDiagnostic) : List LintDiagnostic :=
    match names {
        List.empty => acc,
        List.cons n rest =>
            let d : LintDiagnostic :=
                mk_lint rule (finding_message rule n) path
                    (located_location l) (finding_help rule) in
            names_to_diags path rule l rest (List.cons d acc),
    }

// ─── Finding text ──────────────────────────────────────────────────────
//
// One message per rule, phrased around the NAME the rule rejected. Kept here
// rather than in `rules.mo` so a rule module stays a pure classifier with no
// prose -- the split `lang/src/typecheck/diagnostic.mo` makes for the
// compiler's own errors.

pub def finding_message (rule : String) (name : String) : String :=
    if String.beq rule rule_name_type_name_case
    then String.concat_all ["type `", name, "` is not UpperCamelCase"]
    else if String.beq rule rule_name_def_name_case
        then String.concat_all ["def `", name, "` is not lower_snake_case"]
    else if String.beq rule rule_name_ctor_name_case
        then String.concat_all ["constructor `", name, "` is not lower_snake_case"]
    else if String.beq rule rule_name_type_var_case
        then String.concat_all ["type variable `", name, "` is not UpperCamelCase"]
    else if String.beq rule rule_name_single_ctor_type
        then String.concat_all ["type `", name, "` has exactly one constructor, so it could be a `struct`"]
    else if String.beq rule rule_name_unused_use
        then String.concat_all ["imported name `", name, "` is never used"]
    else if String.beq rule rule_name_unused_open
        then String.concat_all ["opened name `", name, "` is never used"]
    else if String.beq rule rule_name_unused_def
        then String.concat_all ["`priv` def `", name, "` is never referenced in this file"]
    else if String.beq rule rule_name_redundant_use
        then String.concat_all ["`use ", name, " {...}` repeats names an earlier `use` of it already imports"]
    else if String.beq rule rule_name_nested_if
        then String.concat_all ["`", name, "` nests an `if` inside an `if`"]
    else if String.beq rule rule_name_wide_positional_pattern
        then String.concat_all ["`", name, "` destructures a struct-like value positionally"]
    else if String.beq rule rule_name_list_cons_chain
        then String.concat_all ["`", name, "` builds a list with explicit `List.cons` applications"]
    else if String.beq rule rule_name_forwarder
        then String.concat_all ["`", name, "` is a nullary shim for another definition"]
    else String.concat_all ["`", name, "` fails `", rule, "`"]

/// The `= help:` line, or `none` when the finding is self-explanatory.
pub def finding_help (rule : String) : Option String :=
    if String.beq rule rule_name_type_name_case
    then Option.some "rename it UpperCamelCase (`SourceRange`, `Functor`)"
    else if String.beq rule rule_name_def_name_case
        then Option.some "rename it lower_snake_case (`mk_param`, `show_loaded_modules`)"
    else if String.beq rule rule_name_ctor_name_case
        then Option.some "rename it lower_snake_case (`some`, `none`, `ok`)"
    else if String.beq rule rule_name_type_var_case
        then Option.some "type variables are CamelCase (`M I J A`) -- AGENTS.md, style rule 2"
    else if String.beq rule rule_name_single_ctor_type
        then Option.some
            "`struct` buys bare `{ f := v }` literals and `{ base with ... }` updates; converting carries the hazard plans/implementations/code-style-and-lint-enforcement.md Phase 7 records"
    else if String.beq rule rule_name_unused_use
        then Option.some "remove it from the `use` filter, or `#[allow unused_use]` the line"
    else if String.beq rule rule_name_unused_open
        then Option.some "remove it from the `open` filter, or `#[allow unused_open]` the line"
    else if String.beq rule rule_name_unused_def
        then Option.some
            "delete it, or mark it `pub` if another mote reaches it; `#[allow unused_def]` silences this one"
    else if String.beq rule rule_name_redundant_use
        then Option.some "delete this `use` and keep the earlier one"
    else if String.beq rule rule_name_nested_if
        then Option.some "use `match` for multi-way dispatch, or `&&`/`||` to combine conditions (AGENTS.md rule 4)"
    else if String.beq rule rule_name_wide_positional_pattern
        then Option.some "prefer `{ field1, field2, .. }` over positional binders on a struct (AGENTS.md rule 2)"
    else if String.beq rule rule_name_list_cons_chain
        then Option.some
            "prefer the `[a, b]` literal; note it resolves through `FromListLiteral`, so this is a suggestion"
    else if String.beq rule rule_name_forwarder
        then Option.some "call the target directly rather than through a one-line shim (AGENTS.md rule 7)"
    else Option.none
