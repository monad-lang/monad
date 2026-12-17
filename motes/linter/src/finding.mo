/// The file-level finding, and the located surface declaration it is about.
///
/// A separate module so the dependency runs ONE way: the rule modules
/// (`rules_unused`, `rules_style`) read these types, and `driver` reads the
/// rules. Keeping them in `driver` made `driver <-> rules_style` a module
/// cycle the loader refuses.
///
/// Why a file rule needs both a declaration and a name: unlike a
/// declaration-level rule, whose finding is about the declaration itself, a
/// file-level finding is about one PART of a declaration -- the unused item
/// on line 12 of a `use`. The declaration supplies the position; the name
/// supplies the message.

use lang::surface {DeclS}
use lang::types {Location, SourceRange}
use lib::config {LintLevel}

/// A surface declaration and the range it occupies.
pub struct LocatedS {
    decl : DeclS,
    range : Option SourceRange,
}

pub def located_s_decl (l : LocatedS) : DeclS := l.decl

pub def located_s_range (l : LocatedS) : Option SourceRange := l.range

/// The first line of a finding's range.
pub def located_s_location (l : LocatedS) : Option Location :=
    match l.range {
        Option.none => Option.none,
        Option.some sr => Option.some sr.start,
    }

/// `LocatedS` is a `DeclS` and an `Option SourceRange`, both immutable;
/// a field-wise duplicate is a value copy.
pub instance Copy LocatedS {
    def copy (l : LocatedS) : Pair LocatedS LocatedS :=
        match l {
            mk decl range =>
                let a : LocatedS := { decl := decl, range := range } in
                let b : LocatedS := { decl := decl, range := range } in
                Pair.pair a b,
        }
}

/// One file-level finding: the declaration it is about, and the name to
/// interpolate into the rule's message.
pub struct FileFinding {
    decl : LocatedS,
    name : String,
}

pub def file_finding_of (l : LocatedS) (name : String) : FileFinding :=
    FileFinding.mk l name

/// A rule that judges the file, not one declaration. `check` is given the
/// file's surface declarations WITH positions, in source order, and its
/// source text.
///
/// The text is threaded because `unused_use`/`unused_open` need one coarse
/// textual check that no structural tree can answer -- see `refs.mo`'s
/// `word_in_source`. Passing it here keeps that decision in the rule module
/// rather than making the driver special-case two rule names.
pub struct FileRule {
    name : String,
    default_level : LintLevel,
    check : List LocatedS -> String -> List FileFinding,
}

pub def file_rule_name (r : FileRule) : String := r.name

pub def file_rule_default_level (r : FileRule) : LintLevel := r.default_level

pub def file_rule_check (r : FileRule) : List LocatedS -> String -> List FileFinding := r.check
