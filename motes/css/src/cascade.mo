/// The element a selector matches, and everything the cascade ranks a declaration by.
///
/// `plans/library-ideas/css.md` Phase 4, the ranking half. Matching lives in `src/match.mo`; this file
/// owns `CssElement` (the smallest description a selector can be answered from), `Origin`, and `Matched`
/// with the four-key comparison.
///
/// ## `css` does not know about documents
///
/// The mote is markup-agnostic -- Phase 0's gate is that it imports neither `oak` nor `xml_html` -- so it
/// cannot match against Understory's `Node` or oak's DOM. A caller describes its element instead: a tag,
/// the attributes, a parent link and a previous-sibling link. Nothing else is needed, because a selector
/// is matched RIGHT TO LEFT and so only ever looks at ancestors and preceding siblings (see `match.mo`).
/// One small struct per node, built by whoever owns the tree, and `motes/understory`'s style stage is the
/// intended builder.
///
/// ## The cascade order
///
///   1. **importance**: an `!important` declaration beats a normal one, whatever its origin;
///   2. **origin**, whose DIRECTION flips for important declarations (normal: user-agent < user <
///      author; important: author < user < user-agent), which is exactly why importance is the outer key
///      rather than a modifier on origin;
///   3. **specificity** (`Specificity.lt`, Selectors Level 4);
///   4. **source order**, later winning.
///
/// `Matched.lt` is the "loses to" direction so that a stable sort with it puts the WINNER last.
use std::list {List.all}
use std::derive {derive_beq}
use lib::value {CssDecl}
use lib::selector {Specificity}

// ═══ The element ═══

/// A document element, as much of it as a selector can ask about.
///
/// `parent` is one level up; the ancestor chain is followed through those links. `prev` is the
/// immediately preceding SIBLING, and `~`/`:nth-child` walk that same chain. There is deliberately no
/// `children` field: right-to-left matching never needs one, and requiring a caller to build one would
/// make this struct a document model instead of a view.
#[derive BEq]
pub struct CssElement {
    tag : String,
    attrs : List (Pair String String),
    parent : Option CssElement,
    prev : Option CssElement,
}

pub instance Copy CssElement {
    def copy (e : CssElement) : Pair CssElement CssElement := Pair.pair e e
}

/// An element with a tag and nothing else.
pub def CssElement.of (tag : String) : CssElement :=
    { tag := tag, attrs := List.empty, parent := Option.none, prev := Option.none }

/// The same element with `name` set to `value`, replacing any existing binding.
pub def CssElement.with_attr (e : CssElement) (name : String) (value : String) : CssElement :=
    let attrs : List (Pair String String) := List.cons (Pair.pair name value) (remove_attr name e.attrs) in
    { tag := e.tag, attrs := attrs, parent := e.parent, prev := e.prev }

/// The same element with a parent link.
pub def CssElement.with_parent (e : CssElement) (parent : CssElement) : CssElement :=
    { tag := e.tag, attrs := e.attrs, parent := Option.some parent, prev := e.prev }

/// The same element with a previous-sibling link.
pub def CssElement.with_prev (e : CssElement) (prev : CssElement) : CssElement :=
    { tag := e.tag, attrs := e.attrs, parent := e.parent, prev := Option.some prev }

/// The element's tag.
pub def CssElement.tag (e : CssElement) : String := e.tag

/// An attribute's value, or `""` when absent.
pub def CssElement.attr (e : CssElement) (name : String) : String :=
    attr_value e.attrs name

/// Whether the element has an attribute named `name`.
pub def CssElement.has_attr (e : CssElement) (name : String) : Bool :=
    has_attr_in e.attrs name

/// Whether the element's `class` list contains `name`.
pub def CssElement.has_class (e : CssElement) (name : String) : Bool :=
    word_member name (CssElement.attr e "class")

/// The element's parent, if any.
pub def CssElement.parent (e : CssElement) : Option CssElement := e.parent

/// The element's previous sibling, if any.
pub def CssElement.prev (e : CssElement) : Option CssElement := e.prev

/// The element's attributes, in the order they were set.
pub def CssElement.attrs (e : CssElement) : List (Pair String String) := e.attrs

/// Remove every binding of `name`, keeping the rest in order.
#[terminating]
def remove_attr (name : String) (attrs : List (Pair String String)) : List (Pair String String) :=
    match attrs {
        List.empty => List.empty,
        List.cons head tail => keep_or_drop name head tail,
    }

/// The cons arm of `remove_attr`, with the pair destructured into TYPED parameters.
#[terminating]
def keep_or_drop
    (name : String) (head : Pair String String) (tail : List (Pair String String))
    : List (Pair String String) :=
    match head {
        Pair.pair k v => keep_or_drop_at name k v tail,
    }

/// The destructured arm of `keep_or_drop`. `k` arrives as a TYPED `(k : String)` parameter -- `String` is `Copy`
/// (an immutable pointer) -- so testing it and keeping it is not an affine use, which a `Pair.pair` binder
/// (typed by the payload variable) would have made it.
#[terminating]
def keep_or_drop_at
    (name : String) (k : String) (v : String) (tail : List (Pair String String))
    : List (Pair String String) :=
    if String.beq k name
    then remove_attr name tail
    else List.cons (Pair.pair k v) (remove_attr name tail)

/// The first binding of `name`'s value.
#[terminating]
def attr_value (attrs : List (Pair String String)) (name : String) : String :=
    match attrs {
        List.empty => "",
        List.cons head tail =>
            match head {
                Pair.pair k v => if String.beq k name then v else attr_value tail name,
            },
    }

/// Whether `name` is bound.
#[terminating]
def has_attr_in (attrs : List (Pair String String)) (name : String) : Bool :=
    match attrs {
        List.empty => false,
        List.cons head tail =>
            match head {
                Pair.pair k _ => if String.beq k name then true else has_attr_in tail name,
            },
    }

/// Whether `word` is one of the whitespace-separated words of `list`.
///
/// BOTH boundaries are required: `.btn` must not select `class="oak-btn"`. Checking only the FOLLOWING
/// boundary -- which the first version did, because the scan started at every index rather than at a word
/// start -- matched every word SUFFIX, so `.btn` selected `oak-btn` and the cascade quietly applied button
/// styles to unrelated elements. The matcher test caught it.
#[terminating]
pub def word_member (word : String) (list : String) : Bool :=
    if String.is_empty word then false
    else if String.beq list word then true
    else word_scan word list 0i64

/// The scan for `word` as a whole word of `list`.
#[terminating]
def word_scan (word : String) (list : String) (i : I64) : Bool :=
    if I64.gt (I64.add i (String.length word)) (String.length list) then false
    else if is_word_start list i then word_try word list i
    else word_scan word list (I64.add i 1i64)

/// Whether `i` begins a word: byte 0, or preceded by a separator.
pub def is_word_start (list : String) (i : I64) : Bool :=
    if I64.beq i 0i64 then true else is_sep_at list (I64.sub i 1i64)

/// A word starts at `i`; does it end at the other boundary? Descends through `word_scan`, whose cursor is a
/// native advance the structural check cannot follow -- `#[terminating]` states the real measure (an index
/// towards the end of `list`).
#[terminating]
def word_try (word : String) (list : String) (i : I64) : Bool :=
    if String.beq (String.slice list i (String.length word)) word
    then is_sep_at list (I64.add i (String.length word))
    else word_scan word list (I64.add i 1i64)

/// Whether the byte at `i` is a class-list separator (or `i` is one past the end).
pub def is_sep_at (list : String) (i : I64) : Bool :=
    if le_i64 (String.length list) i then true
    else
        let c : String := String.slice list i 1i64 in
        if String.beq c " " then true
        else if String.beq c "\n" then true
        else if String.beq c "\t" then true
        else String.beq c "\r"

// ═══ Comparisons ═══
//
// `I64` ships `lt`/`gt`/`beq` and not `le`/`ge` (`init/src/number.mo`), so the inclusive forms are spelled
// once here rather than at every call site.

/// `a <= b`.
pub def le_i64 (a : I64) (b : I64) : Bool := Bool.not (I64.gt a b)

/// `a >= b`.
pub def ge_i64 (a : I64) (b : I64) : Bool := Bool.not (I64.lt a b)

// ═══ Origin ═══

/// Where a declaration came from.
///
/// `css` only ever PARSES author sheets, so `origin_author` is what a caller reaches for; the other two
/// exist because the cascade's second key is meaningless without them and a caller composing a UA sheet
/// with its own must be able to say so.
#[derive BEq]
pub type Origin {
    origin_user_agent,
    origin_user,
    origin_author,
}

pub instance Copy Origin {
    def copy (o : Origin) : Pair Origin Origin := Pair.pair o o
}

/// An origin's rank: higher wins, and the order FLIPS for important declarations.
///
/// User-agent 1, user 2, author 3 for a normal declaration; author 1, user 2, user-agent 3 for an important
/// one. The flip is the reason importance is the outer key rather than a modifier on origin: an
/// `!important` user-agent rule must be able to beat an `!important` author rule while a normal user-agent
/// rule loses to a normal author rule.
pub def origin_rank (origin : Origin) (important : Bool) : I64 :=
    let normal : I64 := origin_normal_rank origin in
    if important then I64.sub 4i64 normal else normal

/// The normal-cascade rank of an origin.
pub def origin_normal_rank (origin : Origin) : I64 :=
    match origin {
        Origin.origin_user_agent => 1i64,
        Origin.origin_user => 2i64,
        Origin.origin_author => 3i64,
    }

// ═══ A matched declaration ═══

/// A declaration that matched, with everything the cascade ranks it by.
#[derive BEq]
pub struct Matched {
    /// The declaration itself.
    decl : CssDecl,
    /// Its selector's specificity.
    specificity : Specificity,
    /// Where it came from.
    origin : Origin,
    /// Its index in source order across the whole sheet; later wins.
    order : I64,
}

pub instance Copy Matched {
    def copy (m : Matched) : Pair Matched Matched := Pair.pair m m
}

/// A matched declaration.
pub def Matched.of
    (decl : CssDecl) (specificity : Specificity) (origin : Origin) (order : I64) : Matched :=
    { decl := decl, specificity := specificity, origin := origin, order := order }

/// The declaration a match carries.
pub def Matched.decl (m : Matched) : CssDecl := m.decl

/// The specificity it was ranked by.
pub def Matched.specificity (m : Matched) : Specificity := m.specificity

/// Its source position.
pub def Matched.order (m : Matched) : I64 := m.order

/// Whether two importance flags differ (`Bool` ships no equality).
pub def important_differs (a : Bool) (b : Bool) : Bool :=
    if a then Bool.not b else b

/// Whether `a` LOSES to `b`.
///
/// The "loses to" direction, so `List.sort_with Matched.lt` (a stable sort) leaves the winner last and a
/// caller reads the last element. The four keys are importance, origin, specificity, order -- in that
/// order, and the origin comparison's direction depends on importance (see `origin_rank`).
pub def Matched.lt (a : Matched) (b : Matched) : Bool :=
    let a_important : Bool := a.decl.important in
    let b_important : Bool := b.decl.important in
    if important_differs a_important b_important
    then Bool.and b_important (Bool.not a_important)
    else if I64.lt (origin_rank a.origin a_important) (origin_rank b.origin b_important)
    then true
    else if I64.gt (origin_rank a.origin a_important) (origin_rank b.origin b_important)
    then false
    else if Specificity.lt a.specificity b.specificity then true
    else if Specificity.lt b.specificity a.specificity then false
    else I64.lt a.order b.order
