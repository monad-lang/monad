/// The selector grammar: `Simple` parts, `Combinator`s, specificity.
///
/// `plans/library-ideas/css.md` Phase 3. A selector is parsed into a list of COMPOUND parts
/// separated by combinators (`a > b c` is `parts = [a, b, c]`, `combs = [child, descendant]`),
/// which is the shape a matcher walks right-to-left and the shape specificity sums over. The
/// plan's `Selector.text` field is still there, so a selector this grammar cannot model is
/// reproduced verbatim by the printer rather than lost.
///
/// ## Why a `List Simple` per part, and not one flat list
///
/// `a.b > c` is two COMPOUND parts: `[type a, class b]` and `[type c]`. Flattening them would
/// lose the boundary that a combinator step depends on. `Selector.parts` is therefore
/// `List (List Simple)`, and `Selector.combs` is one shorter than it -- the plan's sketch says
/// `parts : List Css.Simple`, which cannot express `.a.b` and `a.b` differently; that is the
/// one place this phase departs from the sketch, and the departure is forced.
///
/// ## Specificity is computed from the same structure the matcher walks
///
/// The plan's property: "specificity is computed from the same structure, so the two can never
/// disagree". `Simple.add_specificity` is one clause per constructor, and every constructor
/// contributes exactly what Selectors Level 4 says:
///
///   * `#id` -> (1, 0, 0);
///   * `.class`, `[attr]`, `:pseudo-class` -> (0, 1, 0);
///   * `type`, `::pseudo-element` -> (0, 0, 1);
///   * `*`, `&` -> nothing;
///   * `:where(…)` -> nothing (its whole purpose);
///   * `:is(…)`, `:not(…)`, `:has(…)` -> its MOST specific argument;
///   * `:nth-child(an+b of S)` -> (0,1,0) plus `S`'s; the plain form is (0,1,0).
///
/// A pseudo-class this grammar does not model keeps its raw argument and contributes (0,1,0), so
/// an unknown selector is never silently worth more or less than a known one.
use std::list {}
use std::derive {derive_beq}
use lib::lex {Cursor}

// ═══ The parts ═══

/// One simple selector: the atom a compound part is made of.
///
/// `simple_type` carries a `String` rather than an interned name: a type selector is compared
/// against a document's tag, and the document's tag is a `String` (Understory's `Node`), so
/// interning here would only move the comparison.
#[derive BEq]
pub type Simple {
    /// A type selector: `div`, `rect`, `text`.
    simple_type (name : String),
    /// `*`.
    simple_universal,
    /// `.name`.
    simple_class (name : String),
    /// `#name`.
    simple_id (name : String),
    /// `[name]`, `[name=value]`, `[name~=value]`, … -- `op` is `""` for the bare form.
    simple_attr (name : String) (op : String) (value : String),
    /// `:name`, `:name(arg)`. `arg` is the RAW text between the parentheses, because
    /// `:nth-child(2n+1)` is a grammar of its own and `:is(…)` is a nested selector list this
    /// phase parses on demand rather than eagerly.
    simple_pseudo (name : String) (arg : Option String),
    /// `::name`.
    simple_pseudo_element (name : String),
    /// `&`, the nesting selector. A `Simple` rather than a parse error, so a nested rule's
    /// selector is a value like any other; resolving it is a nested-CSS concern, not a grammar one.
    simple_nesting,
}

pub instance Copy Simple {
    def copy (s : Simple) : Pair Simple Simple := Pair.pair s s
}

/// How two compound parts are joined.
#[derive BEq]
pub type Combinator {
    /// Whitespace: `a b`.
    comb_descendant,
    /// `>`.
    comb_child,
    /// `+`.
    comb_next_sibling,
    /// `~`.
    comb_later_sibling,
}

pub instance Copy Combinator {
    def copy (c : Combinator) : Pair Combinator Combinator := Pair.pair c c
}

/// A complex selector: compound parts zipped with the combinators between them.
///
/// Invariant: `List.length combs == List.length parts - 1` for a non-empty selector, and both are
/// empty for a selector the grammar could not model -- in which case `text` is the whole answer
/// and `specificity` falls back to counting what it can see (`specificity_of_text`).
#[derive BEq]
pub struct Selector {
    /// The compound parts, left to right.
    parts : List (List Simple),
    /// The combinators BETWEEN the parts.
    combs : List Combinator,
    /// The source spelling, normalised (one space per trivia run, `", "` after a comma is the
    /// caller's business -- this holds ONE complex selector).
    text : String,
}

pub instance Copy Selector {
    def copy (s : Selector) : Pair Selector Selector := Pair.pair s s
}

/// `(ids, classes, types)`, compared lexicographically in that order.
#[derive BEq]
pub struct Specificity {
    ids : I64,
    classes : I64,
    types : I64,
}

pub instance Copy Specificity {
    def copy (s : Specificity) : Pair Specificity Specificity := Pair.pair s s
}

/// The zero specificity `*` and `:where(…)` contribute.
pub def Specificity.none : Specificity :=
    { ids := 0i64, classes := 0i64, types := 0i64 }

/// Component-wise sum -- the operation specificity's definition is built from (`:is(…)` takes a
/// maximum, everything else a sum).
pub def Specificity.add (a : Specificity) (b : Specificity) : Specificity :=
    { ids := I64.add a.ids b.ids,
        classes := I64.add a.classes b.classes,
        types := I64.add a.types b.types }

/// Ascending: `true` when `a` LOSES to `b` under the cascade.
///
/// The comparison order is CSS's, and it is not `I64.lt` on a packed number: ids first, then
/// classes, then types, each level taking precedence over everything below it, so
/// `(0, 100, 0)` loses to `(1, 0, 0)`. Spelled out rather than folded, because a packed encoding
/// would silently change the answer at the first level that overflows its field.
pub def Specificity.lt (a : Specificity) (b : Specificity) : Bool :=
    if I64.lt a.ids b.ids then true
    else if I64.gt a.ids b.ids then false
    else if I64.lt a.classes b.classes then true
    else if I64.gt a.classes b.classes then false
    else I64.lt a.types b.types

/// Whether `a` and `b` rank the same.
pub def Specificity.eq (a : Specificity) (b : Specificity) : Bool :=
    Bool.and (I64.beq a.ids b.ids) (Bool.and (I64.beq a.classes b.classes) (I64.beq a.types b.types))

/// The greater of two specificities -- `:is`/`:not`/`:has`'s rule.
pub def Specificity.max (a : Specificity) (b : Specificity) : Specificity :=
    if Specificity.lt a b then b else a

/// The three fields, for a test that wants to print one.
pub def Specificity.ids (s : Specificity) : I64 := s.ids

/// The class-level field.
pub def Specificity.classes (s : Specificity) : I64 := s.classes

/// The type-level field.
pub def Specificity.types (s : Specificity) : I64 := s.types

/// `(ids, classes, types)` as `"a,b,c"`, the form a specificity table reads best in.
pub def Specificity.to_string (s : Specificity) : String :=
    String.concat_list
        ["(", I64.to_string s.ids, ",", I64.to_string s.classes, ",", I64.to_string s.types, ")"]

// ═══ Constructors ═══

/// A type selector.
pub def Simple.type_sel (name : String) : Simple := Simple.simple_type name

/// `.name`.
pub def Simple.cls (name : String) : Simple := Simple.simple_class name

/// `#name`.
pub def Simple.id (name : String) : Simple := Simple.simple_id name

/// `[name]`.
pub def Simple.attr (name : String) : Simple :=
    Simple.simple_attr name "" ""

/// `[name=value]` (or any other operator), with the value already unquoted.
pub def Simple.attr_op (name : String) (op : String) (value : String) : Simple :=
    Simple.simple_attr name op value

/// `:name`.
pub def Simple.pseudo (name : String) : Simple :=
    Simple.simple_pseudo name Option.none

/// `:name(arg)`.
pub def Simple.pseudo_arg (name : String) (arg : String) : Simple :=
    Simple.simple_pseudo name (Option.some arg)

/// A selector from parts and combinators, carrying `text`.
pub def Selector.of (parts : List (List Simple)) (combs : List Combinator) (text : String) : Selector :=
    let s : Selector := { parts := parts, combs := combs, text := text } in s

/// A selector with a single compound part (`div.a`).
pub def Selector.single (part : List Simple) (text : String) : Selector :=
    let s : Selector := { parts := List.cons part List.empty, combs := List.empty, text := text } in s

/// The selector's compound parts.
pub def Selector.parts (s : Selector) : List (List Simple) := s.parts

/// The combinators between them.
pub def Selector.combs (s : Selector) : List Combinator := s.combs

/// The source spelling.
pub def Selector.text (s : Selector) : String := s.text

/// How many compound parts the selector has (not how many simples).
pub def Selector.part_count (s : Selector) : I64 :=
    List.length s.parts

// ═══ Comparisons ═══
//
// `I64` ships `lt`/`gt`/`beq` and NOT `le`/`ge` (`init/src/number.mo`), so the two inclusive forms
// are spelled here rather than at thirty call sites. `Bool.not` around a strict comparison is also
// what keeps a NaN out of it: these are integers, but the habit is the one `canopy_layout` uses.

/// `a <= b`.
pub def le_i64 (a : I64) (b : I64) : Bool := Bool.not (I64.gt a b)

/// `a >= b`.
pub def ge_i64 (a : I64) (b : I64) : Bool := Bool.not (I64.lt a b)

// ═══ Specificity ═══

/// One simple selector's contribution, per Selectors Level 4.
///
/// Every clause is the standard's own rule, and the two that surprise people are spelled out:
/// `:where(…)` contributes NOTHING (that is its entire purpose next to `:is`), and
/// `:is`/`:not`/`:has` contribute their MOST SPECIFIC argument rather than a fixed (0,1,0) --
/// which is why they are re-parsed here instead of being scored as a plain pseudo-class.
pub def Simple.add_specificity (s : Simple) : Specificity :=
    match s {
        Simple.simple_type _ => Specificity.of 0i64 0i64 1i64,
        Simple.simple_universal => Specificity.none,
        Simple.simple_nesting => Specificity.none,
        Simple.simple_class _ => Specificity.of 0i64 1i64 0i64,
        Simple.simple_id _ => Specificity.of 1i64 0i64 0i64,
        Simple.simple_attr _ _ _ => Specificity.of 0i64 1i64 0i64,
        Simple.simple_pseudo_element _ => Specificity.of 0i64 0i64 1i64,
        Simple.simple_pseudo name arg => Specificity.pseudo name arg,
    }

/// A `Specificity` from its three fields.
pub def Specificity.of (ids : I64) (classes : I64) (types : I64) : Specificity :=
    { ids := ids, classes := classes, types := types }

/// A pseudo-class's contribution: `:where` zero, the selector-list pseudo-classes their most
/// specific argument, and everything else (0,1,0).
///
/// The `of` clause of `:nth-child(2n+1 of S)` is handled inside `specificity_of_arg`, so a
/// pseudo-class with an argument this grammar does not recognise still scores (0,1,0) rather than
/// zero -- an unknown selector must never be worth LESS than a known one, or it would silently
/// lose the cascade.
pub def Specificity.pseudo (name : String) (arg : Option String) : Specificity :=
    let lower : String := String.to_lowercase name in
    if String.beq lower "where" then Specificity.none
    else if is_selector_list_pseudo lower then max_of_arg arg
    else if String.beq lower "nth-child" then nth_specificity arg
    else if String.beq lower "nth-last-child" then nth_specificity arg
    else Specificity.of 0i64 1i64 0i64

/// Whether a pseudo-class's argument is a selector list: `:is`, `:not`, `:has`, and `:matches`
/// (the older name for `:is`).
pub def is_selector_list_pseudo (lower : String) : Bool :=
    if String.beq lower "is" then true
    else if String.beq lower "not" then true
    else if String.beq lower "has" then true
    else String.beq lower "matches"

/// The maximum specificity over a selector list, or `(0,1,0)` when there is no argument.
///
/// NO `(0,1,0)` BASE. `:is(…)`/`:not(…)`/`:has(…)` contribute their most specific argument and
/// nothing themselves -- so `:is(a, b)` is `(0,0,1)`, not `(0,1,1)`. Seeding the maximum with
/// `(0,1,0)` was this module's first bug, and the specificity table caught it: the seed wins every
/// comparison against an argument made only of type selectors.
pub def max_of_arg (arg : Option String) : Specificity :=
    match arg {
        Option.none => Specificity.of 0i64 1i64 0i64,
        Option.some text => max_of_list text,
    }

/// The maximum over the comma-separated selectors in `text`.
def max_of_list (text : String) : Specificity :=
    max_of_split (split_on_comma text)

/// `List.map specificity_of_text` then `List.foldl Specificity.max` -- written as a loop so an
/// empty list needs no seed special case.
#[terminating]
def max_of_split (parts : List String) : Specificity :=
    match parts {
        List.empty => Specificity.none,
        List.cons first rest => fold_max rest (specificity_of_text first),
    }

/// Fold the maximum over `rest`, starting at `best`.
#[terminating]
def fold_max (rest : List String) (best : Specificity) : Specificity :=
    match rest {
        List.empty => best,
        List.cons first tail => fold_max tail (Specificity.max best (specificity_of_text first)),
    }

/// `:nth-child(An+B of S)` / `:nth-last-child(…)`: (0,1,0) plus the `of S` list's maximum.
///
/// The `An+B` part is NOT parsed -- it contributes nothing to specificity, so there is no reason to
/// understand it. Only the `of S` suffix can change the answer, and it is found by searching for
/// the ` of ` keyword rather than by parsing a microsyntax.
pub def nth_specificity (arg : Option String) : Specificity :=
    match arg {
        Option.none => Specificity.of 0i64 1i64 0i64,
        Option.some text => nth_of (Specificity.of 0i64 1i64 0i64) (find_of text),
    }

/// Add the `of S` list's maximum to a base, when there is one.
def nth_of (base : Specificity) (suffix : Option String) : Specificity :=
    match suffix {
        Option.none => base,
        Option.some text => Specificity.add base (max_of_list text),
    }

/// The text after a standalone ` of ` in `text`, or `none`.
pub def find_of (text : String) : Option String :=
    find_of_at text 0i64 (String.length text)

/// The search loop for `find_of`. Linear in the length, since `String.slice` at an increasing index
/// is the one thing the compiled `String.get` rule forbids in a hot loop but this is not hot.
#[terminating]
def find_of_at (text : String) (i : I64) (n : I64) : Option String :=
    if ge_i64 i (I64.sub n 4i64) then Option.none
    else if String.beq (String.slice text i 4i64) " of "
    then Option.some (String.trim (String.drop (I64.add i 4i64) text))
    else find_of_at text (I64.add i 1i64) n

/// Split `text` at top-level commas (no bracket tracking: a selector-list argument's commas are
/// all top level once the nested parentheses are part of a single selector).
pub def split_on_comma (text : String) : List String :=
    split_comma_at text 0i64 List.empty List.empty

/// The split loop: `pieces` is the current part's bytes (reversed), `acc` the FINISHED pieces.
///
/// One order only. The first version wrapped this in `List.reverse` at the call site as well, which turned
/// `".a, .b"` into `[" .b", ".a"]` -- so `:is(.a, .b)` tested `.b` first and, worse, a selector list's parts came
/// back back-to-front for every caller. The matcher test caught it.
#[terminating]
def split_comma_at (text : String) (i : I64) (pieces : List String) (acc : List String) : List String :=
    if ge_i64 i (String.length text) then close_comma_piece pieces acc
    else if String.beq (String.slice text i 1i64) "," then
        split_comma_at text (I64.add i 1i64) List.empty
            (List.cons (String.trim (String.concat_all (List.reverse pieces))) acc)
    else split_comma_at text (I64.add i 1i64) (List.cons (String.slice text i 1i64) pieces) acc

/// Fold the last piece in when it is not empty.
#[terminating]
def close_comma_piece (pieces : List String) (acc : List String) : List String :=
    let last : String := String.trim (String.concat_all (List.reverse pieces)) in
    if String.is_empty last then acc else List.cons last acc

// ═══ The selector's specificity ═══

/// A selector's specificity: the sum over its compound parts of the sum over their simples.
///
/// A selector with no `parts` (one this grammar could not model) falls back to
/// `specificity_of_text`, which counts what it can SEE in the source -- so an unmodelled selector
/// still outranks a `*` and still yields to an `#id`, and the cascade never has to skip it.
pub def Selector.specificity (s : Selector) : Specificity :=
    if is_empty_parts s.parts then specificity_of_text s.text
    else sum_parts s.parts

/// Whether a parts list is empty.
def is_empty_parts (ps : List (List Simple)) : Bool :=
    match ps {
        List.empty => true,
        List.cons _ _ => false,
    }

/// Sum over the compound parts.
#[terminating]
def sum_parts (parts : List (List Simple)) : Specificity :=
    match parts {
        List.empty => Specificity.none,
        List.cons first rest => Specificity.add (sum_simples first) (sum_parts rest),
    }

/// Sum over one compound part's simples.
#[terminating]
def sum_simples (simples : List Simple) : Specificity :=
    match simples {
        List.empty => Specificity.none,
        List.cons first rest => Specificity.add (Simple.add_specificity first) (sum_simples rest),
    }

/// A specificity for selector TEXT, by counting what the source introduces.
///
/// The fallback for a selector the grammar could not model, and deliberately CONSERVATIVE in the
/// one direction that cannot break a cascade: it may OVER-count (a `#` inside an attribute value is
/// counted as an id) but it never scores a selector below `*`, so `*` stays the weakest thing in the
/// sheet and an unmodelled selector keeps a place in the cascade instead of being skipped.
///
/// It counts all THREE levels, including TYPES: an ident run that is not introduced by `.`, `#`, `:`
/// or `[` is a type selector. Missing that was this module's second bug -- `:is(a, b)` scored
/// `(0,0,0)` and lost to `*`, which is exactly the failure the conservative floor exists to prevent.
pub def specificity_of_text (text : String) : Specificity :=
    count_levels (Cursor.of text) 0u8 Specificity.none

/// Whether `b` introduces a class-level simple (`.`, `[`, `:`), an id (`#`), or neither.
///
/// `prev` is the byte BEFORE the one being examined, which is what distinguishes a type selector
/// (`a` at the start of a part) from an ident that is part of an attribute name or an argument.
#[terminating]
def count_levels (c : Cursor) (prev : U8) (acc : Specificity) : Specificity :=
    match Cursor.peek c {
        Option.none => acc,
        Option.some b => count_byte c b prev acc,
    }

/// One byte of the count.
#[terminating]
def count_byte (c : Cursor) (b : U8) (prev : U8) (acc : Specificity) : Specificity :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 35i64 then
        count_levels (Cursor.advance c 1i64) b (Specificity.add acc (Specificity.of 1i64 0i64 0i64))
    else if I64.beq n 46i64 then
        count_levels (Cursor.advance c 1i64) b (Specificity.add acc (Specificity.of 0i64 1i64 0i64))
    else if I64.beq n 91i64 then
        count_levels (Cursor.advance c 1i64) b (Specificity.add acc (Specificity.of 0i64 1i64 0i64))
    else if I64.beq n 58i64 then count_pseudo (Cursor.advance c 1i64) b acc
    else if starts_type_at b prev then
        count_type_run (Cursor.advance c 1i64) (Specificity.add acc (Specificity.of 0i64 0i64 1i64))
    else count_levels (Cursor.advance c 1i64) b acc

/// A `:`: count the pseudo-class, then SKIP its name and (if present) its whole balanced argument.
///
/// Skipping rather than counting is what makes the fallback agree with the structural path for the
/// selector-list pseudo-classes: `:is(a, b)` is worth its most specific argument, which the fallback
/// cannot compute -- so it must not count the argument's `a` and `b` as types either. Counting them
/// was this module's third bug, caught by the specificity table.
#[terminating]
def count_pseudo (c : Cursor) (prev : U8) (acc : Specificity) : Specificity :=
    let counted : Specificity := Specificity.add acc (Specificity.of 0i64 1i64 0i64) in
    let after_name : Cursor := skip_ident_run c in
    after_pseudo_name after_name counted

/// After a pseudo-class's name: a `(` starts an argument to skip, anything else resumes the count.
#[terminating]
def after_pseudo_name (after_name : Cursor) (counted : Specificity) : Specificity :=
    match Cursor.peek after_name {
        Option.none => counted,
        Option.some b => pseudo_name_byte after_name b counted,
    }

/// The typed-byte half of `after_pseudo_name`.
#[terminating]
def pseudo_name_byte (after_name : Cursor) (b : U8) (counted : Specificity) : Specificity :=
    if U8.beq b 40u8 then skip_balanced (Cursor.advance after_name 1i64) 1i64 counted
    else count_levels after_name b counted

/// Skip an ident run, leaving the cursor on its first non-ident byte.
#[terminating]
def skip_ident_run (c : Cursor) : Cursor :=
    match Cursor.peek c {
        Option.none => c,
        Option.some b => skip_ident_byte c b,
    }

/// One byte of `skip_ident_run`, typed.
#[terminating]
def skip_ident_byte (c : Cursor) (b : U8) : Cursor :=
    if is_ident_byte b then skip_ident_run (Cursor.advance c 1i64) else c

/// Skip to the `)` matching an already-consumed `(`, keeping no text.
#[terminating]
def skip_balanced (c : Cursor) (depth : I64) (acc : Specificity) : Specificity :=
    match Cursor.peek c {
        Option.none => acc,
        Option.some b => skip_balanced_byte c b depth acc,
    }

/// One byte of `skip_balanced`.
#[terminating]
def skip_balanced_byte (c : Cursor) (b : U8) (depth : I64) (acc : Specificity) : Specificity :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 41i64 then
        if le_i64 depth 1i64
        then skip_resume (Cursor.advance c 1i64) acc
        else skip_balanced (Cursor.advance c 1i64) (I64.sub depth 1i64) acc
    else if I64.beq n 40i64 then skip_balanced (Cursor.advance c 1i64) (I64.add depth 1i64) acc
    else skip_balanced (Cursor.advance c 1i64) depth acc

/// Back to the ordinary count after a skipped argument.
#[terminating]
def skip_resume (c : Cursor) (acc : Specificity) : Specificity :=
    match Cursor.peek c {
        Option.none => acc,
        Option.some b => count_levels c b acc,
    }

/// Whether `b` begins a type selector in the light of `prev`.
///
/// A non-prefix byte whose predecessor is not one of `.`, `#`, `:`, `-`, `_` or an ident byte: so
/// `a` and `body` count, while the `href` in `[href]` and the `x` in `.x` do not.
pub def starts_type_at (b : U8) (prev : U8) : Bool :=
    if is_ident_byte b then Bool.and (Bool.not (is_prefix_byte prev)) (Bool.not (is_ident_byte prev))
    else Bool.false

/// Whether `b` is a byte that introduces a lower specificity level.
pub def is_prefix_byte (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 46i64 then true
    else if I64.beq n 35i64 then true
    else if I64.beq n 58i64 then true
    else if I64.beq n 45i64 then true
    else I64.beq n 95i64

/// Whether `b` could be part of an ident.
pub def is_ident_byte (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 45i64 then true
    else if I64.beq n 95i64 then true
    else if I64.lt n 48i64 then false
    else if le_i64 n 57i64 then true
    else if I64.lt n 65i64 then false
    else if le_i64 n 90i64 then true
    else if I64.lt n 97i64 then false
    else le_i64 n 122i64

/// Skip the rest of a type-selector run, so a six-letter tag counts once and not six times.
#[terminating]
def count_type_run (c : Cursor) (acc : Specificity) : Specificity :=
    match Cursor.peek c {
        Option.none => acc,
        Option.some b => count_type_byte c b acc,
    }

/// One byte of a type-selector run. A TYPED `(b : U8)` because this tests the byte and then passes it
/// on as `prev`; a `Option.some` binder is typed by the payload variable and would be an affine use.
#[terminating]
def count_type_byte (c : Cursor) (b : U8) (acc : Specificity) : Specificity :=
    if is_ident_byte b
    then count_type_run (Cursor.advance c 1i64) acc
    else count_levels c b acc

// ═══ Where the two passes meet ═══

/// A selector's specificity, with the ARGUMENT-AWARE clauses in `parse/selection.mo` disabled.
///
/// Kept as a public def because it is the honest answer to "how much of this is structure and how much
/// is the fallback", which is a question the Phase 3 findings ask. `Selector.specificity` is the one
/// callers should use.
pub def specificity_sum_only (s : Selector) : Specificity :=
    if is_empty_parts s.parts then specificity_of_text s.text else sum_parts s.parts

/// A selector with its structure but no source text.
///
/// The MATCHER's constructor: once a selector is parsed, matching only needs `parts` and `combs`, and a retry loop
/// must hand the remainder on more than once. `text` is what the PRINTER needs, so an empty one here is a claim
/// about use rather than a loss -- `Selector.text` on such a selector answers `""` and nothing else reads it.
pub def Selector.without_text (parts : List (List Simple)) (combs : List Combinator) : Selector :=
    let s : Selector := { parts := parts, combs := combs, text := "" } in s
