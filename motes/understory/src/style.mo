/// The style stage: the real cascade, over `motes/css`'s matching and ranking.
///
/// `plans/products/understory-architecture.md` S6's CSS column, M2. This replaces the
/// reference stage's "every rule applies to every node, last declaration wins" with what
/// the cascade actually is: a node is selected by a rule's SELECTOR, the winning
/// declaration per property is ranked by importance, origin, specificity and source
/// order, and a node no selector matches gets nothing.
///
/// ## The shape: a work list, not a recursive document walk
///
/// The obvious spelling -- `node_trees sheets doc key` consing `one_tree sheets doc key`
/// onto `node_trees sheets doc rest` -- does not type-check, and the reason is structural
/// rather than tactical. `Document` is a struct of owned `List`s and `List Sheet` holds
/// owned `Rule`s, so neither is `Copy` (`init/src/copy.mo` declines `Copy (List A)` on
/// purpose), and the recursion reads each of them once per frame. The checker rejects it:
/// *"`doc` cannot be used more than once"*.
///
/// The two escape hatches do not fit either. A `Shared` handle cannot be matched through --
/// its payload is an opaque `View` -- and `Clone.clone` on a `List` selects the bare class
/// method, finds no instance, and fails at RUNTIME in a compiled binary while `monad check`
/// is clean.
///
/// So each context is read once per NODE rather than once per recursion frame:
///
///   * `Document.nodes` goes behind a `Shared` handle ONCE, and `Shared.read_with` hands the
///     payload to a lambda that matches on it inside a single `List.get` per node -- a
///     `Node` is never stored, only the `String` and freshly built lists that come back
///     out of the read;
///   * `List Sheet` goes behind a `Shared` handle the same way, and each sheet is handed to
///     `Css.cascade` one at a time as an owned value read out of the handle.
///
/// The walk is then a numbered fold over the arena (`style_walk`), which is also a better
/// shape than native recursion for a 900-node document. `M0-NOTES.md` S11 records the
/// blocker and this fix; the probe below is what settled which of the two hatches works.
///
/// ## Why the output is a flat `List StyledNode`
///
/// One entry per element, in document order, holding the properties that resolved and the
/// node they resolved for. A map would be tempting, but the order is what a caller diffs,
/// and an entry per arena slot (including text nodes, which carry no style) keeps the
/// `StyledNode.index` a direct arena index -- which is what the layout stage's `NodeKey`
/// already is.
use std::list {List.sort_by}
use std::array {Array}
use std::concurrent::fiber {Fiber, FiberError, forkIO}
use std::concurrent::combine {all}
use std::derive {derive_beq}
use init::shared {Shared, Shared.read_with}
use init::clone {Clone}
// `Matched` and the matching entry points come from the `css::lib` hub, which is where
// `motes/css` re-exports them. (The hub is also where `Item` comes from -- there is no second
// `Item` in this program any more: `canopy_layout::solver`'s private one was renamed `LineItem`,
// which was what made a hub import of `Item` ambiguous for the test driver's whole-program
// qualifier. `M0-NOTES.md` S10 is the same class of hazard.)
use css::lib {CssDecl, CssElement, Item, Origin, ParsedItem, Sheet}
use css::lib {CssDecl.prop, Rule.decls, Sheet.items}
use css::lib {Matched, Matched.decl, Matched.lt, Matched.of, Matched.order, Matched.specificity}
use css::lib {append_matched, cascade, matched_declarations_parsed, parse_sheet_selectors}
use lib::ua_sheet {ua_sheet}
use lib::custom_props {Binding, any_custom, any_var_use, bindings_of, has_custom_list, substitute_shared}
use lib::types {
    Attr, Document, Document.nodes, Node, NodeKey, NodeKey.index, Node.node_is_element,
}

// ═══ The styled tree ═══

/// One node's resolved style: which node, the property/values that won, and where the
/// node sits in the document.
///
/// ## Why the tree links live HERE rather than as a `Document` on `StyledTree`
///
/// `layout` needs the styles AND the shape (children, parents, siblings). The obvious
/// carrier is a second field on `StyledTree` -- but `Document` is deliberately not
/// `Copy` (`types.mo`'s header), so `StyledTree { nodes, doc }` could only be read in a
/// single record pattern, and every consumer that wanted `node_count` and then the walk
/// would have to restructure around that. Carrying the links per NODE costs one
/// `Option NodeKey` and one `List NodeKey` per entry (both `Copy`: a key is a two-field
/// record, and a key list is rebuilt by the reader rather than stored) and leaves the
/// tree one owned field, so `StyledTree`'s shape is unchanged for `node_count`,
/// `nodes`, the bench and every existing test.
///
/// The links are read out of the arena by the style walk, which already visits every
/// slot in order -- so this costs that walk one extra pattern field and nothing else.
///
/// `children` and `parent` carry DEFAULTS, and that is load-bearing rather than
/// cosmetic: a named struct literal may omit a field that has one, so `{ index, decls }`
/// still type-checks. Every literal that predates the field (the two sentinels in the
/// test files, `style_reference`'s `repeat_node`) therefore keeps working, and a node
/// with no children and no parent is exactly what those literals mean.
#[derive BEq]
pub struct StyledNode {
    index : I64,
    decls : List CssDecl,
    /// The element's children, in document order. Empty for a text run, which cannot
    /// have any.
    children : List NodeKey := List.empty,
    /// The element's parent, when it has one. `none` for a root.
    parent : Option NodeKey := Option.none,
    /// A TEXT run's content, and `none` for anything else.
    ///
    /// This field is why layout needs no `Document` at all: the solver has to measure a
    /// run's text and paint (M5) has to draw it, and both would otherwise have to walk
    /// back into the markup. With it, the whole layout input is the styled tree, which is
    /// what S4.1's stage signature already claims (`StyledTree -> Viewport -> List Box`).
    text : Option String := Option.none,
}

/// The styled tree the style stage hands to layout.
///
/// Named `StyledTree`, the name S4.1 gives this intermediate, and a plain wrapper so
/// that adding a field later (a computed-value cache, an inheritance pass) does not
/// change every signature.
#[derive BEq]
pub struct StyledTree {
    nodes : List StyledNode,
}

pub instance Copy StyledNode {
    def copy (n : StyledNode) : Pair StyledNode StyledNode := Pair.pair n n
}

/// `Clone CssDecl` lets a caller hold two owners of a declaration list
/// (`Clone (List CssDecl)` resolves through it). Without it the constraint is satisfiable
/// in a signature but has no instance to pass, and the failure is a RUNTIME "no instance
/// found" in a compiled binary. A `CssDecl` is immutable, so its clone is itself: one owner
/// in, two owners out, per `Clone`'s contract. (`Copy CssDecl` itself is `css`'s --
/// `motes/css` owns the value model, so this mote does not repeat the instance.)
pub instance Clone CssDecl {
    def clone (x : CssDecl) : Pair CssDecl CssDecl := Pair.pair x x
}

/// `StyledNode` is immutable data (an index, a `List CssDecl`, two links and a text run), so
/// its clone is itself, again one owner in and two out. `CssDecl` above is the same instance
/// one level down.
pub instance Clone StyledNode {
    def clone (x : StyledNode) : Pair StyledNode StyledNode := Pair.pair x x
}

/// A styled tree over `nodes`.
pub def StyledTree.of (nodes : List StyledNode) : StyledTree :=
    { nodes := nodes }

/// The tree's nodes, in document order.
pub def StyledTree.nodes (t : StyledTree) : List StyledNode := t.nodes

/// The tree's roots: every styled node that has no parent, in document order.
///
/// DERIVED rather than carried, and that is the point: the style walk already records each
/// node's `parent`, so the roots are a pure function of the data this value holds. Carrying a
/// second `List NodeKey` field would mean reading `Document.roots` in `style_cascade` -- a
/// second read of an affine `Document`, the exact cost `style.mo`'s header describes
/// restructuring around. It also means `Reference.style`, which never sees a
/// `Document.roots`, produces a tree layout can walk.
///
/// A text run with no parent is a root too, which is correct: a bare text document lays out
/// as one line.
#[terminating]
pub def StyledTree.roots (t : StyledTree) : List NodeKey :=
    match t {
        { nodes, .. } => roots_of nodes,
    }

/// The indices in a node list with no parent, as keys.
///
/// The list form exists so a caller that has ALREADY destructured the tree can ask for the
/// roots without a second read of the binder (`StyledTree` is affine). `layout_block` is
/// that caller.
#[terminating]
pub def roots_of (nodes : List StyledNode) : List NodeKey :=
    parentless nodes

/// The indices in `nodes` with no parent, as keys.
#[terminating]
def parentless (nodes : List StyledNode) : List NodeKey :=
    match nodes {
        List.empty => List.empty,
        List.cons n rest =>
            match StyledNode.parent n {
                Option.some _ => parentless rest,
                Option.none =>
                    List.cons (NodeKey.of 0i64 (StyledNode.index n)) (parentless rest),
            },
    }

/// How many nodes got a style.
pub def StyledTree.node_count (t : StyledTree) : I64 :=
    List.length t.nodes

/// A node's declarations, in the order they won.
pub def StyledNode.decls (n : StyledNode) : List CssDecl := n.decls

/// A node's arena index.
pub def StyledNode.index (n : StyledNode) : I64 := n.index

// ═══ The stage ═══

/// The real cascade: `sheets` against `doc`, one styled node per arena slot.
///
/// `sheets` comes first because it is the argument a caller composes once and reuses
/// (`Stage.style` fixes the order), and because the document is the thing that varies per
/// `frame` call.
///
/// This is the AUTHOR sheets only, and it stays that way deliberately: it is the entry point
/// every differential and P6 test drives with a hand-built fixture, and a caller comparing two
/// cascades wants the sheets it passed to be the only input. The engine's own policy of which
/// sheets exist at all -- including the user-agent sheet -- is `style_document` below, which is
/// what `Stage.real` runs.
pub def style_cascade (sheets : List Sheet) (doc : Document) : StyledTree :=
    style_ranked (author_ranked sheets) doc

/// The real cascade over the sheets a DOCUMENT is rendered with: the user-agent sheet, then
/// the author's, ranked by `motes/css`'s origin rule.
///
/// The UA sheet has to be here rather than prepended by a caller, because origin is the ONLY
/// thing that makes it lose to an author rule of equal specificity. `StyleSheet.origin` exists
/// in `types.mo` for the same reason, one level up: which origin a sheet belongs to is part of
/// what a sheet IS, not an ordering a caller can fake by list position.
///
/// The consequence to know: `display: none` for `head`/`title`/`style`/`script` and `inline`
/// for `span`/`a`/`code`/`em` arrive from HERE (`ua_sheet.mo`), not from `ComputedStyle.initial`
/// -- so a caller that drives `style_cascade` directly gets the pre-B1 behaviour, and a caller
/// that runs a frame gets a page it can read. `ua_sheet_tests.mo` pins both sides.
pub def style_document (sheets : List Sheet) (doc : Document) : StyledTree :=
    style_ranked (List.cons ua_ranked (author_ranked sheets)) doc

/// One sheet as an `author`-origin `RankedSheet`.
///
/// Its own def rather than a literal inside `author_ranked`'s `List.cons`, because a
/// BARE struct literal in ARGUMENT position mis-infers in the Rust host: `monad-rs
/// check motes/understory` reported `` `List.cons` has no field named `origin` `` at the
/// `author_ranked` arm -- the literal's fields were resolving against `List.cons`
/// itself. It did not surface from a plain load, only from the meta re-check
/// `#[derive BEq]` performs, so it reached CI (`pre-commit-checks`) while
/// `monad check` stayed green. A declared return type is the shape both hosts accept.
def rank_author (sheet : Sheet) : RankedSheet :=
    { origin := Origin.origin_author, parsed := parse_sheet_selectors sheet }

/// Every sheet ranked as an AUTHOR sheet, with its selectors parsed once.
#[terminating]
def author_ranked (sheets : List Sheet) : List RankedSheet :=
    match sheets {
        List.empty => List.empty,
        List.cons head tail => List.cons (rank_author head) (author_ranked tail),
    }

/// The user-agent sheet, ranked as such.
///
/// Re-parsed per frame rather than cached: it is seventeen rules, and a cache in a pure stage
/// would be the first mutable cell in this mote. `bench/src/style_bench.mo`'s linear-in-rules
/// shape says this costs seventeen selector parses, which is below the resolution of any
/// measurement that matters here.
def ua_ranked : RankedSheet :=
    { origin := Origin.origin_user_agent, parsed := parse_sheet_selectors ua_sheet }

/// The cascade proper, over already-ranked sheets.
def style_ranked (ranked : List RankedSheet) (doc : Document) : StyledTree :=
    style_with_flags (Shared.of ranked) doc

/// Whether ANY ranked sheet declares a custom property.
///
/// One walk of the sheets per cascade, so a document whose sheets never mention `--x` pays nothing
/// for `var()` support beyond this: the per-node ancestor walk is skipped entirely, and that walk
/// would otherwise be an EXTRA cascade pass per ancestor on every node.
#[terminating]
def any_custom_in (ranked : List RankedSheet) : Bool :=
    match ranked {
        List.empty => Bool.false,
        List.cons r rest =>
            if any_custom r.parsed then Bool.true else any_custom_in rest,
    }

/// `style_ranked`'s body, over the ranked sheets behind a handle.
///
/// The handle is what makes "any custom property?" (a walk of the sheets) and "the parsed sheets"
/// (the walk of the arena) cost ONE owning read between them: `List RankedSheet` is affine, so
/// testing the flag and then handing the list on is two uses of one binder -- the restructure
/// `style.mo`'s header records for `Document`. Both the flag and the handle are `Copy`.
def style_with_flags (ranked : Shared (List RankedSheet)) (doc : Document) : StyledTree :=
    let customs : Bool := Shared.read_with (fn sheets => any_custom_in sheets) ranked in
    // `doc` is read ONCE here, into a `Shared` handle: the hand-written spelling that reads
    // `Document.nodes doc` for the count and again for the walk is rejected ("`doc` is used
    // 2 times but is affine"). The handle is `Copy` unconditionally, so the walk may carry
    // it and the count may be taken through it.
    let arena : Shared (List Node) := Shared.of (Document.nodes doc) in
    // The selectors are parsed ONCE here, not once per (node, rule) pair. That is the
    // whole difference between this and the obvious walk: `matching.mo`'s string entry
    // point re-parses a rule's selector text on every element it tests, which measured
    // as 116 ms per 1000-node cascade pass against a 20-rule sheet -- all of it
    // `parse_selector` (`bench/src/style_bench.mo`). `parse_sheet_selectors` returns the
    // sheet with each selector parsed exactly once, and `matched_declarations_parsed`
    // walks that. Same answers: `matching.mo`'s own suite diffs the two entry points.
    let parsed : Shared (List RankedSheet) := ranked in
    // ONE pass over the arena, carrying the tail as it goes. The `List.get`-per-slot
    // spelling (`element_slot arena i` inside a counter) is quadratic: `List.get` walks
    // from the head every time, so a 1000-node frame walked the arena 1000 times and
    // read about a million cons cells. Measured as the empty-sheet floor of
    // `bench/src/style_bench.mo` (3.9 ms per 1000-node pass, against 0.12 ms for the
    // reference stage, which walks once). A flat counter plus `List.get` also reads
    // worse than it needs to for the affine rule -- this shape reads the arena exactly
    // once, which is the same rule's preferred spelling.
    //
    // `arena` is handed on to the walk as WELL as being destructured here: the walk
    // advances a separate cursor, while the handle stays pointed at the whole list
    // because the ancestor and sibling lookups index it absolutely (`style_pass`'s doc
    // comment records the cycle that spelling caused). `Shared.read_with` hands the walk its
    // cursor -- the payload -- without extracting an owner from the handle.
    StyledTree.of (Shared.read_with (fn nodes => style_pass arena nodes parsed customs 0i64) arena)

/// One sheet with its selectors parsed once, and the origin its declarations rank at.
///
/// A struct rather than a `Pair`, and carrying the ORIGIN rather than assuming author: the
/// cascade's second key is origin (`cascade.mo`'s `origin_rank`), so a UA sheet ranked as an
/// author one would beat an author's own rule on source order. That is the whole reason the
/// user-agent sheet is passed as a ranked sheet instead of prepended to the author's list.
pub struct RankedSheet {
    origin : Origin,
    parsed : List ParsedItem,
}

pub instance Copy RankedSheet {
    def copy (r : RankedSheet) : Pair RankedSheet RankedSheet := Pair.pair r r
}

/// The origin this sheet's declarations rank at.
pub def RankedSheet.origin (r : RankedSheet) : Origin := r.origin

/// The sheet's items, with every selector parsed once.
pub def RankedSheet.parsed (r : RankedSheet) : List ParsedItem := r.parsed

/// One styled node per arena slot, in arena order.
///
/// TWO list binders, and they are different things -- this is the shape the whole
/// neighbourhood machinery depends on:
///
///   * `rest`, the tail of the arena, is what this walk consumes: it is the source of
///     "the node at the CURRENT slot", one step at a time.
///   * `arena`, the WHOLE arena behind a `Shared` handle, is what `style_slot_style` is
///     handed. It has to be the whole thing, because `element_of` resolves a node's
///     parent and previous sibling by ARENA INDEX (`element_slot` does `List.get i`
///     inside a `Shared.read_with` of the handle), not relative to a cursor. Advancing the
///     handle and still indexing absolutely -- which is what this def did until 2026-12-16 -- resolves the
///     wrong slots from slot 1 on, and a wrong `parent` link makes `parent_element`
///     follow a cycle, so the walk recursed until the stack died (`driver exited -1`).
///     It went unnoticed because every cascade fixture left `parent` as `Option.none`,
///     which hits `parent_element`'s base case before the index is ever used.
///
/// The two-binder split is also what the affine rule wants: `rest` is read once per step
/// and `arena` is a `Copy` handle, so neither binder is used twice.
#[terminating]
def style_pass (arena : Shared (List Node)) (rest : List Node)
    (parsed : Shared (List RankedSheet)) (customs : Bool) (i : I64) : List StyledNode :=
    match rest {
        List.empty => List.empty,
        List.cons head tail =>
            List.cons (style_slot_style arena parsed customs head i)
                (style_pass arena tail parsed customs (I64.add i 1i64)),
    }

/// One node's styled node: its index, its declarations, and its place in the tree.
///
/// The node is matched ONCE, into a `SlotInfo` that carries the links AND the optional
/// element view. That single match is what keeps this inside the affine rule: the walk
/// now wants the declarations, the children and the parent, and three reads of one
/// `Node` binder is an error ("`n` is used 3 times but is affine"). A struct's fields
/// destructured together are one use; three accessor calls are three.
///
/// This is THE UNIT OF WORK of the style stage, and it is `pub` because M4's fan-out runs
/// it on a fiber per batch of slots: a slot's style is a pure function of the arena, the
/// parsed sheets and the slot, which is exactly what S3.1's "per element, each element
/// independent" claim needs to be true rather than aspirational. Nothing about it
/// changes when it runs on a fiber -- that is the point of P6.
pub def style_slot_style (arena : Shared (List Node)) (parsed : Shared (List RankedSheet))
    (customs : Bool) (n : Node) (i : I64) : StyledNode :=
    let info : SlotInfo := slot_info n i in
    // `text` is written here and was NOT until M5: `slot_info` computed it, nothing read it,
    // and every text run reached layout with `text := Option.none` -- so a document laid out
    // with no text in it at all. `layout.mo`'s text path (and with it M5's runs) needs the
    // field, and the styled tree is where it belongs: it is a fact about the node, not a
    // declaration the cascade resolved.
    { index := i,
        decls := decls_for info arena parsed customs,
        children := info.children,
        parent := info.parent,
        text := info.text }

/// Everything the style walk reads from one node, from one pattern match.
///
/// `Copy`, like `ArenaSlot` and for the same reason: the walk reads the links for its own
/// `StyledNode` and the element view for the cascade, and both come out of this record.
struct SlotInfo {
    children : List NodeKey,
    parent : Option NodeKey,
    element : Option ArenaSlot,
    /// A text run's content, and `none` for an element or a root.
    text : Option String,
}

pub instance Copy SlotInfo {
    def copy (s : SlotInfo) : Pair SlotInfo SlotInfo := Pair.pair s s
}

/// A node's links, element view and text run, in one match.
///
/// The document ROOT carries children: a root is not an element (it has no tag for a
/// selector to match) but it certainly has a subtree, and layout walks it.
def slot_info (n : Node) (i : I64) : SlotInfo :=
    match n {
        Node.node_is_element { tag, attrs, children, parent, .. } =>
            // The fields go into the `ArenaSlot` ONCE and the links are read back out of
            // it: a pattern binder is moved by its first use, so mentioning `children`
            // both here and in the slot is "moved 2 times". `ArenaSlot` is `Copy`, so
            // reading three of its fields costs nothing.
            let slot : ArenaSlot :=
                { index := i, tag := tag, attrs := pairs_of attrs, children := children,
                    parent := parent } in
            { children := slot.children, parent := slot.parent, element := Option.some slot,
                text := Option.none },
        Node.node_is_text { text, parent, .. } =>
            { children := List.empty, parent := parent, element := Option.none,
                text := Option.some text },
        Node.node_is_root children =>
            { children := children, parent := Option.none, element := Option.none,
                text := Option.none },
    }

/// A styled node for arena slot `i` with NO declarations but real tree links.
///
/// The reference style stage's building block (`reference.mo`'s `Reference.style`): it
/// styles every node with nothing, and layout still has to walk the tree, so the links
/// are the one thing it cannot skip. One read of `n`, which is what keeps the reference
/// walk inside the affine rule.
pub def styled_from_node (i : I64) (n : Node) : StyledNode :=
    let info : SlotInfo := slot_info n i in
    { index := i, decls := List.empty, children := info.children, parent := info.parent,
        text := info.text }

/// A node's children, in document order.
pub def StyledNode.children (n : StyledNode) : List NodeKey := n.children

/// A node's parent, when it has one.
pub def StyledNode.parent (n : StyledNode) : Option NodeKey := n.parent

/// A text run's content, or `none` for an element.
pub def StyledNode.text (n : StyledNode) : Option String := n.text

/// Whether `s` is empty or entirely HTML whitespace, so that drawing it would put no ink on the
/// page.
///
/// The companion of `layout.mo`'s zero-height rule for blank runs and of `markup.mo`'s
/// `is_blank`: markup drops the inter-element runs it can see, this catches the ones that
/// survive (a `pre`'s indentation, or a run that is spaces between two inline elements), and
/// layout must charge neither a line. HTML's four whitespace bytes and no others -- a form feed
/// is not one, and treating it as one would silently drop a character the author wrote.
#[partial]
def StyledNode.is_blank_run (s : String) : Bool :=
    blank_at s 0i64

#[partial]
def blank_at (s : String) (i : I64) : Bool :=
    match String.get s i {
        Option.none => Bool.true,
        Option.some b =>
            if html_space b then blank_at s (I64.add i 1i64) else Bool.false,
    }

/// One HTML whitespace byte: space, tab, LF, CR.
def html_space (b : U8) : Bool :=
    Bool.or (U8.beq b 32u8) (Bool.or (U8.beq b 9u8) (Bool.or (U8.beq b 10u8) (U8.beq b 13u8)))

/// Every declaration selecting the node described by `info`, cascaded across `sheets` in
/// order.
///
/// A node with no element view (a text run, or the document root) has no tag for a
/// selector to match, so it resolves to nothing -- CSS's own answer, except that those
/// nodes inherit, and inheritance is M3's job in `layout.mo` rather than the cascade's.
///
/// ## `var()` is substituted HERE, because only the tree knows the chain
///
/// A custom property inherits, so `var(--bg)` on a paragraph is answered by whichever ancestor
/// declared `--bg` (in practice `:root`). `computed.mo`'s `apply_decl` sees one declaration block
/// and no ancestors, so the substitution has to happen where the parent links are -- this def,
/// which already has the arena. `custom_props.mo` owns the substitution itself; this def only
/// collects the chain: every ancestor's block, OLDEST first, then the element's own, so that
/// `lookup`'s "search to the end" answers the NEAREST declaration and no second precedence rule is
/// invented here.
///
/// The chain costs one extra cascade pass per ANCESTOR, which is why the common case -- no custom
/// property anywhere -- is tested first and skips it entirely. A sheet that never mentions `--x`
/// therefore pays exactly what it paid before this landed.
def decls_for (info : SlotInfo) (arena : Shared (List Node))
    (parsed : Shared (List RankedSheet)) (customs : Bool) : List CssDecl :=
    // The `customs` flag is a whole-document answer computed once: when no sheet declares a custom
    // property, no node's chain can hold one, so the ancestor walk is skipped for every node.
    if Bool.not customs
    then
        match info.element {
            Option.none => List.empty,
            Option.some slot => winners_of (collect_all parsed (element_of arena slot)),
        }
    else
        match info.element {
            Option.none => List.empty,
            Option.some slot => decls_with_custom parsed arena slot,
        }

/// `decls_for`'s element arm: the block, plus `var()` substitution when the chain has anything to
/// substitute.
///
/// `decls_for`'s element arm: the block, plus `var()` substitution when anything needs it.
///
/// A named def rather than an arm body, because `slot` is read THREE times here (the cascade, the
/// chain, and the substitution) and a `match` binder is affine -- the same trap `computed.mo`'s
/// `numeric_part` records. A typed `(slot : ArenaSlot)` parameter may be read freely, because
/// `ArenaSlot` is `Copy`.
///
/// Both the block and the chain go behind handles BEFORE either is tested: each is read twice (once
/// to ask "does this need substituting?", once to substitute) and a list is affine. Two handles
/// rather than one record because they are different types and `Shared` is `Copy`.
def decls_with_custom (parsed : Shared (List RankedSheet)) (arena : Shared (List Node))
    (slot : ArenaSlot) : List CssDecl :=
    let own : Shared (List CssDecl) :=
        Shared.of (winners_of (collect_all parsed (element_of arena slot))) in
    let chain : Shared (List Binding) := Shared.of (custom_chain parsed arena slot) in
    // Two reasons to run the pass: the chain has a binding to resolve against, or this block has a
    // `var()` of its own -- which may be a pure FALLBACK (`var(--nope, red)` needs no declaration
    // anywhere, and skipping it would leave `var(...)` in the value, which nothing downstream reads).
    if Bool.or (Shared.read_with (fn bs => has_custom_list bs) chain)
        (Shared.read_with (fn ds => any_var_use ds) own)
    then substitute_shared own chain
    else Shared.read_with (fn ds => ds) own

/// `List CssDecl` is `Copy`: a declaration is an immutable record of `String`s, so a
/// duplicate SHARES one list rather than copying it. This is what lets the no-substitution
/// branch of `decls_with_custom` leave its payload through `Shared.read_with` without cloning
/// an affine list -- exactly the shape `motes/clap` uses for `Copy (List Cli.ArgValue)`.
///
/// CONCRETE, not `[Copy A] Copy (List A)`: a parametric instance's premise is not discharged by
/// this checker (it accepts `Copy (Box (Cell I64))`), so that spelling would license duplicating
/// a list of linear handles. See plans/type-system/parametric-instance-premise-not-discharged.md.
pub instance Copy (List CssDecl) {
    def copy (ds : List CssDecl) : Pair (List CssDecl) (List CssDecl) := Pair.pair ds ds
}

/// Every custom property on `slot`'s ancestor chain followed by its own: OLDEST first.
///
/// Built in two parts -- the ancestors (reversed, so the oldest comes first) and then the
/// element's own -- because `custom_chain_at` already walks up, and appending the own block at the
/// end is what makes `lookup`'s "last wins" mean "nearest wins".
def custom_chain (parsed : Shared (List RankedSheet)) (arena : Shared (List Node))
    (slot : ArenaSlot) : List Binding :=
    let parents : List Binding := custom_chain_at parsed arena slot.parent in
    List.append parents (bindings_of (slot_decls parsed arena slot) List.empty)

/// The custom properties of the element at `link` and every ancestor of it, oldest first.
#[partial]
def custom_chain_at (parsed : Shared (List RankedSheet)) (arena : Shared (List Node))
    (link : Option NodeKey) : List Binding :=
    match link {
        Option.none => List.empty,
        Option.some k => custom_chain_linked parsed arena (NodeKey.index k),
    }

/// `custom_chain_at` at arena position `p`.
#[partial]
def custom_chain_linked (parsed : Shared (List RankedSheet)) (arena : Shared (List Node))
    (p : I64) : List Binding :=
    match element_slot arena p {
        Option.none => List.empty,
        Option.some slot => chain_linked parsed arena slot,
    }

/// `custom_chain_linked`'s element arm, named so `slot` may be read twice (`ArenaSlot` is `Copy`,
/// a `match` binder is not).
#[partial]
def chain_linked (parsed : Shared (List RankedSheet)) (arena : Shared (List Node))
    (slot : ArenaSlot) : List Binding :=
    let parents : List Binding := custom_chain_at parsed arena slot.parent in
    List.append parents (bindings_of (slot_decls parsed arena slot) List.empty)

/// Every declaration selecting `slot`, cascaded: the block whose custom properties the chain
/// carries.
def slot_decls (parsed : Shared (List RankedSheet)) (arena : Shared (List Node))
    (slot : ArenaSlot) : List CssDecl :=
    winners_of (collect_all parsed (element_of arena slot))

/// Every matching declaration across ALL sheets, in source order, with a GLOBAL order index.
///
/// The obvious spelling -- fold `Css.cascade` per sheet and let the later sheet replace the
/// property -- is WRONG, and this file's own test caught it: with `.oak-btn { color: red }` in
/// one sheet and `button { color: blue }` in the next, a per-sheet fold answers `blue`, because
/// the second sheet's answer replaces the first's. The cascade ranks by SPECIFICITY BEFORE
/// source order, so `red` must win. CSS numbers source order across the whole document, which
/// is exactly why `Stylesheet.order` exists.
///
/// So the shape is `motes/css`'s own: concatenate every sheet's matches, then number the
/// concatenation ONCE from zero. That is why no counter is threaded through the fold -- the
/// numbering happens after collection, so a sheet's per-sheet order values are irrelevant and
/// simply overwritten. (`motes/css`'s `matched_declarations` does the same inside one sheet;
/// this is the same two-step across a list of them.)
#[terminating]
def collect_all (parsed : Shared (List RankedSheet)) (element : CssElement) : List Matched :=
    number_from 0i64 (gather parsed element)

/// Every sheet's matches, concatenated in input order.
#[partial]
def gather (parsed : Shared (List RankedSheet)) (element : CssElement) : List Matched :=
    Shared.read_with (fn sheets =>
        match sheets {
            List.empty => List.empty,
            List.cons s rest =>
                append_matched (ranked_matches s element)
                    (gather (Shared.of rest) element),
        }) parsed

/// One ranked sheet's matches: its declarations, ranked at ITS origin.
def ranked_matches (r : RankedSheet) (element : CssElement) : List Matched :=
    matched_declarations_parsed r.parsed element r.origin

/// `ms` with order indices assigned from `from`, in list order.
#[partial]
def number_from (from : I64) (ms : List Matched) : List Matched :=
    match ms {
        List.empty => List.empty,
        List.cons m rest =>
            List.cons (Matched.of (Matched.decl m) (Matched.specificity m) m.origin from)
                (number_from (I64.add from 1i64) rest),
    }

/// The winners of `ms`: one `CssDecl` per property.
///
/// A separate entry point so that `decls_at` reads as one expression.
def winners_of (ms : List Matched) : List CssDecl :=
    winners (List.sort_by Matched.lt ms) List.empty

/// Every matched declaration's `CssDecl`, one per property, in RANK ORDER ascending.
///
/// `List.sort_by Matched.lt` is stable and `Matched.lt` is the "loses to" direction, so walking
/// the sorted list from its head visits the LOSER first and the WINNER last. `put_decl` keeps a
/// property's first position while replacing its value, which is `motes/css`'s own rule and what
/// `cascade_tests.mo` ("the first position of a property is kept") pins. So the list a styled
/// node carries is ordered by the first time each property appeared in the RANKING, not by its
/// winning declaration's position.
///
/// ## Why the ORDER matters now, when it did not before
///
/// `computed.mo`'s fold is "last wins", which needs no order for DISTINCT properties. It does
/// need one for a SHORTHAND and its longhands: CSS resolves `margin: 1em 0` then `margin-top:
/// 6px` by source order (the longhand wins), and the reverse order the other way. Since the list
/// is rank-ordered, the same fold answers exactly that when a later-ranked declaration wins --
/// which is the case in a single rule, where every declaration shares specificity, origin and
/// importance and only source order separates them. (A higher-specificity shorthand in an
/// earlier rule beating a later longhand would need the winning declaration's position rather
/// than the first-appearance one; that is a v2 refinement `computed.mo`'s `apply_decl` documents,
/// because it needs the declaration's ORDER on the `CssDecl` and `motes/css`'s winner list is the
/// one shape every consumer shares.)
#[terminating]
def winners (sorted : List Matched) (acc : List CssDecl) : List CssDecl :=
    match sorted {
        List.empty => acc,
        List.cons head tail => winners tail (put_decl (Matched.decl head) acc),
    }

/// Replace `decl`'s property in `acc`, or append it.
#[terminating]
def put_decl (decl : CssDecl) (acc : List CssDecl) : List CssDecl :=
    match acc {
        List.empty => List.cons decl List.empty,
        List.cons head tail =>
            if String.beq (CssDecl.prop head) (CssDecl.prop decl)
            then List.cons decl tail
            else List.cons head (put_decl decl tail),
    }

// ═══ The element view the matcher is handed ═══

/// One arena slot, as the style walk needs it.
///
/// `Copy` by a hand-written instance, the way `CssElement` is and for the same reason:
/// every field is immutable data, and the walk reads several of them (`index` for the
/// sibling scan, `parent` for the ancestor chain, `tag`/`attrs` for the element). A
/// `#[derive Copy]` would not do -- the derive macro is registered by `std::derive` and
/// `motes/understory` writes its instances by hand anyway (`types.mo`'s header).
struct ArenaSlot {
    index : I64,
    tag : String,
    attrs : List (Pair String String),
    children : List NodeKey,
    parent : Option NodeKey,
}

pub instance Copy ArenaSlot {
    def copy (s : ArenaSlot) : Pair ArenaSlot ArenaSlot := Pair.pair s s
}

/// Slot `i`, if it is an element.
///
/// `List.get` inside `Shared.read_with` is a read of the payload, not a store of it: the `Node`
/// is matched inside `slot_of` and only `Copy` data comes back out. This is the one place
/// the document is consulted, so a whole style pass costs its node count in `List.get`
/// calls and nothing more.
pub def element_slot (arena : Shared (List Node)) (i : I64) : Option ArenaSlot :=
    Shared.read_with (fn nodes =>
        match List.get i nodes {
            Option.none => Option.none,
            Option.some n => slot_of n i,
        }) arena

/// One node's slot facts, or none when the node is not an element.
def slot_of (n : Node) (i : I64) : Option ArenaSlot :=
    match n {
        Node.node_is_element { tag, attrs, children, parent } =>
            Option.some {
                index := i, tag := tag, attrs := pairs_of attrs, children := children,
                parent := parent,
            },
        Node.node_is_text { .. } => Option.none,
        Node.node_is_root { .. } => Option.none,
    }

/// A node's attributes as owned pairs. The boolean-attribute form becomes `""`, which is
/// what `CssElement.attr` reports for an absent value and what `[disabled]` tests for
/// presence rather than value.
#[terminating]
def pairs_of (attrs : List Attr) : List (Pair String String) :=
    match attrs {
        List.empty => List.empty,
        List.cons a rest => List.cons (pair_of a) (pairs_of rest),
    }

/// One attribute as a pair.
def pair_of (a : Attr) : Pair String String :=
    match a.value {
        Option.some v => Pair.pair a.name v,
        Option.none => Pair.pair a.name "",
    }

/// The `CssElement` for `slot`, with its ancestor chain and previous sibling filled in.
///
/// Both neighbourhoods are looked up in the arena: `parent` for the ancestor chain that
/// `>`/descendant and `:root` follow, `prev` for the sibling chain that `+`/`~` and
/// `:first-child`/`:nth-child` follow. The chain is rebuilt lazily here rather than carried
/// on a work list, because right-to-left matching only ever follows it when a selector
/// actually names an ancestor -- so a document with no descendant selectors costs one
/// `CssElement` per node and no chain at all.
#[terminating]
def element_of (arena : Shared (List Node)) (slot : ArenaSlot) : CssElement :=
    { tag := slot.tag, attrs := slot.attrs,
        parent := parent_element arena slot.parent,
        prev := previous_of arena (sibling_children arena slot.parent) slot.index Option.none }

/// The parent element named by `link`, with its own chain.
#[terminating]
def parent_element (arena : Shared (List Node)) (link : Option NodeKey) : Option CssElement :=
    match link {
        Option.none => Option.none,
        Option.some k => linked_element arena (NodeKey.index k),
    }

/// The element at arena position `p`.
#[terminating]
def linked_element (arena : Shared (List Node)) (p : I64) : Option CssElement :=
    match element_slot arena p {
        Option.none => Option.none,
        Option.some slot => Option.some (element_of arena slot),
    }

/// The child list of the parent named by `link` (empty when there is none).
#[terminating]
def sibling_children (arena : Shared (List Node)) (link : Option NodeKey) : List NodeKey :=
    match link {
        Option.none => List.empty,
        Option.some k => children_at arena (NodeKey.index k),
    }

/// The child list at arena position `p`.
#[terminating]
def children_at (arena : Shared (List Node)) (p : I64) : List NodeKey :=
    match element_slot arena p {
        Option.none => List.empty,
        Option.some slot => slot.children,
    }

/// The element immediately before `index` in `children`, carrying the last one seen.
///
/// A running `last` rather than a look-back: `List` has no `get`-by-key and the scan is one
/// pass either way. The first child gets `Option.none`, which is what `:first-child` reads.
#[terminating]
def previous_of
    (arena : Shared (List Node)) (children : List NodeKey) (index : I64) (last : Option CssElement)
    : Option CssElement :=
    match children {
        List.empty => Option.none,
        List.cons k rest =>
            if I64.beq (NodeKey.index k) index then last
            else previous_of arena rest index (linked_element arena (NodeKey.index k)),
    }

// ═══ M4: the cascade fanned out over the arena ═══
//
// S3.1 names exactly two places a browser engine is embarrassingly parallel. The layout one is
// `layout.mo`'s M4 section; this is the other, stated in S3.1 as:
//
//     "**Style is parallel per element.** Matching selectors for element E reads the document
//      and the stylesheet list, and writes only E's computed style. That is a pure function
//      `(Document, List Stylesheet, NodeKey) -> ComputedStyle`, so `all` over the element list
//      is deterministic."
//
// That claim is already TRUE of `style_slot_style` -- it reads the arena and the parsed sheets
// through `Shared` handles and returns one `StyledNode` -- so the fan-out does not change what a
// slot's style IS. It only decides WHAT to call, in what order to concatenate the answers, and
// that is why P6 is an equality rather than a redesign.
//
// ## Why this is much simpler than layout's M4
//
// Layout needed a PARTITION argument, because a block child's y depends on its siblings'
// heights, so "fan out over children" is not by itself sound. Style has no such dependency: a
// slot's declarations depend on the arena (which the matcher reads for ancestor and sibling
// chains, all already complete and read-only) and on nothing about any other slot's ANSWER. So
// the unit of work is a contiguous RANGE of slots and there is no barrier, no partition fold and
// no second phase. S3.1's "two phases and one barrier" describes layout only.
//
// The one thing a range needs is the node at each slot, and `List.get` walks from the head --
// the quadratic `style.mo`'s header and `element_slot` already had to fix once. A range is
// therefore read out of an `Array Node`, which is `Copy` (a pointer duplicate, `std/src/
// array.mo`), so it can be handed to every fiber exactly as `LayoutEnv.nodes` is. That is the
// same choice, made for the same measured reason: 1000 slots x 1000 cons cells was 3.9 ms of
// pure list traversal.
//
// ## Why the pure path is untouched
//
// `style_cascade` is what `Stage.style` is (`stage.mo`'s `Stage.real`), and it stays the
// sequential single-pass walk with NO array. Two reasons, both worth stating because this is a
// second entry point rather than a replacement:
//
//   * `Stage` is pure by construction (`stage.mo`'s header: its fields are total functions with
//     no `IO` in their types). A fiber lives in `IO`, so a parallel driver CANNOT be a `Stage`.
//     This is the same boundary `layout.mo`'s M4 header draws.
//   * the array is a real cost (one `Array.from_list` over the arena) and the pure path does not
//     need it: a left-to-right walk already has each node in hand. Paying for it unconditionally
//     would slow the stage down to make the executor possible.
//
// ## Which backend actually parallelizes
//
// `runtime/src/platform_posix.c` gives every fiber its own pthread, so `forkIO` there is real
// parallelism. The Rust host's `fork_io` is LAZY -- it defers the action and runs it on `await`
// (`rust/core/src/runtime/global.rs`) -- so on the host this executor is CORRECT but sequential.
// P6 is therefore stated as a property (identical output at any fiber count, which holds on both
// backends) and the speedup is claimed only for the compiled backend. S8's own prediction for
// this milestone is that style will NOT pay: a 1000-node, 20-rule cascade is 12 ms against a
// 137 ms cold canopy frame, so the honest expectation is that the fan-out buys little and the
// measurement in `bench/src/style_bench.mo` is what settles it.

/// One contiguous range of arena slots: `count` slots starting at `first`.
///
/// A struct rather than two parameters because it travels into a fiber and out of one, and a
/// `Copy` record is what `forkIO`'s action can close over. The fields are read back through
/// accessors so a caller does not depend on the layout.
pub struct StyleBatch {
    first : I64,
    count : I64,
}

pub instance Copy StyleBatch {
    def copy (b : StyleBatch) : Pair StyleBatch StyleBatch := Pair.pair b b
}

/// The range's first slot.
pub def StyleBatch.first (b : StyleBatch) : I64 := b.first

/// How many slots the range holds.
pub def StyleBatch.count (b : StyleBatch) : I64 := b.count

/// Everything a batch's fiber reads, with the handles already resolved.
///
/// `Copy` for the reason `layout.mo`'s `RunPlan` is: `forkIO`'s action closes over it, and
/// without the instance the fork is rejected with "`plan` is used 2 times but is affine" -- S3.2
/// records that error as the design working.
pub struct StylePlan {
    /// The arena, indexed by slot. `Copy`: a pointer duplicate.
    arena : Array Node,
    /// The arena, as the matcher wants it (`element_of` walks ancestors and siblings in it).
    /// A handle, because a `List Node` is affine and the matcher may not own one.
    handle : Shared (List Node),
    /// Every sheet's selectors, parsed once, with the origin each ranks at.
    parsed : Shared (List RankedSheet),
    /// Whether any sheet declares a custom property (computed once, see `style_ranked`).
    customs : Bool,
}

pub instance Copy StylePlan {
    def copy (p : StylePlan) : Pair StylePlan StylePlan := Pair.pair p p
}

/// `slots` split into at most `workers` contiguous ranges.
///
/// The split is even, with the remainder in the EARLIER ranges: `slots = 10, workers = 3` gives
/// 4 + 3 + 3. That shape rather than 4 + 4 + 2 so the longest range is as short as possible --
/// the batch nobody finishes late is the point of splitting at all.
///
/// `workers` below 1 clamps to 1: a batch of ZERO slots would fork a fiber that does nothing, and
/// the same clamp `layout.mo`'s `clamp_workers` makes. `slots <= 0` gives NO batches rather than
/// one empty one, so an empty document forks nothing.
#[partial]
def split_slots (slots : I64) (first : I64) (left : I64)
    (acc : List StyleBatch) : List StyleBatch :=
    if I64.lt slots 1i64 then List.reverse acc
    else if Bool.not (I64.gt left 0i64) then List.reverse acc
    else
        let count : I64 := range_size slots left in
        let here : StyleBatch := { first := first, count := count } in
        let next_left : I64 := I64.sub left 1i64 in
        let next_slots : I64 := I64.sub slots count in
        let next_first : I64 := I64.add first count in
        split_slots next_slots next_first next_left (List.cons here acc)

/// The size of the next range when `slots` remain over `left` more ranges: the ceiling of the
/// even split, so the remainder lands in the earlier ranges.
///
/// `left` is never zero here (`split_slots` checks before calling), and `slots` is never less
/// than `left` until the last range, so the answer is at least 1.
def range_size (slots : I64) (left : I64) : I64 :=
    if I64.gt left slots then 1i64
    else
        let q : I64 := I64.div slots left in
        if I64.beq (I64.mul q left) slots then q else I64.add q 1i64

/// `slots` contiguous arena ranges, for `workers` workers.
///
/// The public spelling of the split, and the one the gate tests inspect directly: a fan-out that
/// reversed its batch list would still style every slot exactly once, so the ORDER of this list
/// is a property of its own (the bug `std/src/concurrent/combine.mo`'s `all` had until
/// 2026-12-15, where a reversal was invisible to every `List.length` assertion).
pub def style_batches_of (slots : I64) (workers : I64) : List StyleBatch :=
    let n : I64 := clamp_style_workers workers in
    split_slots slots 0i64 n List.empty

/// `n`, but at least 1 -- a batch of zero slots would fork a fiber that does nothing.
def clamp_style_workers (n : I64) : I64 :=
    if I64.gt 1i64 n then 1i64 else n

/// One batch's styled nodes, in slot order.
///
/// `first` is carried rather than derived per element and the count down rather than re-measured,
/// for the reason `layout.mo`'s `run_fold` records: an affine list cannot be a `match` scrutinee
/// and its arm's argument, the pattern that would do both in one step (`as whole`) is miscompiled
/// as of 2026-12-15, and an `I64` counter dodges both problems for free.
#[partial]
def batch_nodes (plan : StylePlan) (slot : I64) (left : I64) (acc : List StyledNode)
    : List StyledNode :=
    if I64.lt left 1i64 then List.reverse acc
    else
        match Array.get plan.arena slot {
            Option.none => List.reverse acc,
            Option.some node =>
                let here : StyledNode :=
                    style_slot_style plan.handle plan.parsed plan.customs node slot in
                batch_nodes plan (I64.add slot 1i64) (I64.sub left 1i64) (List.cons here acc),
        }

/// One batch's styled nodes, from its range.
pub def style_batch_nodes (plan : StylePlan) (b : StyleBatch) : List StyledNode :=
    batch_nodes plan (StyleBatch.first b) (StyleBatch.count b) List.empty

/// Fork one fiber per batch, in order.
#[partial]
def fork_style_batches (plan : StylePlan) (batches : List StyleBatch)
    (acc : List (Fiber (List StyledNode))) : IO (List (Fiber (List StyledNode))) :=
    match batches {
        List.empty => IO.pure (List.reverse acc),
        List.cons b rest => do {
            let f <- forkIO (fn (_ : Unit) => IO.pure (style_batch_nodes plan b));
            fork_style_batches plan rest (List.cons f acc)
        },
    }

/// The batches' answers concatenated, in order.
///
/// `all` answers in the CALLER's order (`combine.mo`'s contract, and now its behaviour after
/// 2026-12-15), so concatenating in list order reproduces arena order. A failed fiber contributes
/// no nodes rather than aborting the tree, and that is stated rather than papered over: the
/// result is a `List StyledNode`, so a partial tree is not representable, and the only way a
/// style fiber fails is the runtime refusing to start a thread. The alternative -- answering an
/// `IO (Result FiberError ...)` -- would push a failure a caller cannot act on into every
/// `Stage.style`-adjacent signature.
#[partial]
def concat_style_results (answers : Result FiberError (List (List StyledNode)))
    (acc : List StyledNode) : List StyledNode :=
    match answers {
        Result.err _ => List.reverse acc,
        Result.ok lists => concat_style_lists lists acc,
    }

#[partial]
def concat_style_lists (lists : List (List StyledNode)) (acc : List StyledNode)
    : List StyledNode :=
    match lists {
        List.empty => List.reverse acc,
        List.cons xs rest => concat_style_lists rest (append_nodes_rev xs acc),
    }

/// `nodes` consed onto `acc`, reversed.
#[terminating]
def append_nodes_rev (nodes : List StyledNode) (acc : List StyledNode) : List StyledNode :=
    match nodes {
        List.empty => acc,
        List.cons n rest => append_nodes_rev rest (List.cons n acc),
    }

/// The real cascade, fanned out over the arena on `workers` fibers.
///
/// Equal to `style_cascade sheets doc`, which is P6 and what `style_parallel_tests.mo` checks at
/// 1, 2, 4 and 8 workers. `workers` below 1 takes the pure path, because a fan-out of one is
/// strictly worse than not fanning out -- and because a caller asking for no parallelism should
/// get the very function `Stage.style` is, not a copy of it.
pub def style_parallel (sheets : List Sheet) (doc : Document) (workers : I64)
    : IO StyledTree :=
    if I64.lt workers 1i64
    then IO.pure (style_cascade sheets doc)
    else build_parallel_style sheets doc workers

/// `style_parallel`'s fan-out half: one array, one parse of the sheets, one fiber per batch.
///
/// The sheets are parsed ONCE, exactly as `style_cascade` does, and read through a `Shared`
/// handle: parsing them per fiber would multiply the selector parse by the worker count, which is
/// the whole cost `parse_sheet_selectors` exists to hoist.
def build_parallel_style (sheets : List Sheet) (doc : Document) (workers : I64)
    : IO StyledTree := do {
    // ONE record pattern, for the reason `style_cascade` records and `layout_block` repeats:
    // `doc` is affine, and `Document.nodes doc` twice is "`doc` is used 2 times but is affine".
    // Destructuring is one use and yields both the array and the handle.
    let plan : StylePlan :=
        match doc {
            { nodes, .. } =>
                let ranked : Shared (List RankedSheet) := Shared.of (author_ranked sheets) in
                { arena := Array.from_list nodes,
                    handle := Shared.of nodes,
                    parsed := ranked,
                    customs := Shared.read_with (fn rs => any_custom_in rs) ranked },
        };
    let total : I64 := Array.length plan.arena;
    let batches : List StyleBatch := style_batches_of total workers;
    let fibers <- fork_style_batches plan batches List.empty;
    let answers <- all fibers;
    IO.pure (StyledTree.of (concat_style_results answers List.empty));
}

// ═══ The reference stage, kept as the oracle ═══

/// Apply `sheets` to `node_count` elements, last declaration per property wins.
///
/// The reference cascade, and the oracle `style_cascade` is diffed against (S4.3): every
/// selector matches every node, so the effective result is "the union of all declarations,
/// later declarations overriding earlier ones". Kept after M2 landed because a reference
/// stage survives every milestone, and because the difference between the two IS the
/// cascade.
///
/// Node count is a parameter rather than a `Document` because this stage must not need
/// the markup model: that is what keeps `motes/css` and this module both markup-agnostic.
pub def style_reference (node_count : I64) (sheets : List Sheet) : StyledTree :=
    // One styled node per element, each carrying the SAME resolved declarations --
    // because the reference selector matcher matches everything, every element gets the
    // identical set. `decls_of` therefore runs once here, not once per node.
    let resolved : List CssDecl := decls_of sheets in
    StyledTree.of (repeat_node node_count (Shared.of resolved))

/// `node_count` styled nodes, each carrying a fresh copy of `decls`.
///
/// The copy is `duplicate_decls`, not `Clone.clone`: a `List CssDecl` is affine and there
/// is no `Copy (List A)` instance, so one OWNED binding cannot be handed to every node.
/// A `Shared` HANDLE is `Copy` unconditionally, so the handle is what is reused, and each
/// node rebuilds an owned list out of a `Shared.read_with` of it. (`Clone.clone` on the list does not
/// resolve here -- the bare class method is selected and a compiled binary then reports
/// "no instance found" at RUNTIME, which cost a debugging round; a hand-written walk is
/// both clearer and checkable.)
#[partial]
def repeat_node (node_count : I64) (decls : Shared (List CssDecl)) : List StyledNode :=
    if I64.lt node_count 1i64 then List.empty
    else
        let copy : List CssDecl := duplicate_decls decls List.empty in
        let here : StyledNode := { index := 0i64, decls := copy } in
        let rest : List StyledNode := repeat_node (I64.sub node_count 1i64) decls in
        List.cons here rest

/// A copy of `ds`, consed onto `acc` in order.
///
/// `CssDecl` is `Copy`, so each element is duplicated by the compiler; the list spine is
/// what is rebuilt here. `acc` is the reverse accumulator that keeps this self-recursive
/// (and therefore a loop once `#[terminating]` is honoured).
#[partial]
def duplicate_decls (ds : Shared (List CssDecl)) (acc : List CssDecl) : List CssDecl :=
    Shared.read_with (fn decls =>
        match decls {
            List.empty => reverse_decls acc List.empty,
            // `CssDecl` is `Copy`, so the element is duplicated by the compiler and only
            // the LIST spine is rebuilt here; the tail goes back behind a handle because
            // a list is affine.
            List.cons d rest =>
                duplicate_decls (Shared.of rest) (List.cons d acc),
        }) ds

/// `acc` reversed onto `done`.
#[terminating]
def reverse_decls (acc : List CssDecl) (done : List CssDecl) : List CssDecl :=
    match acc {
        List.empty => done,
        List.cons d rest => reverse_decls rest (List.cons d done),
    }

/// Every declaration in `sheets`, in source order, with last-per-property winning.
#[terminating]
def decls_of (sheets : List Sheet) : List CssDecl :=
    dedupe_last (collect_decls sheets)

/// All declarations from all sheets' rules, in source order. Nested at-rule bodies are
/// walked too -- the reference stage does not evaluate `@media`, but it must not DROP
/// the declarations inside one, which would silently lose style rather than ignore a
/// condition.
#[terminating]
def collect_decls (sheets : List Sheet) : List CssDecl :=
    match sheets {
        List.empty => List.empty,
        List.cons s rest => append (sheet_decls s) (collect_decls rest),
    }

/// One sheet's declarations.
def sheet_decls (s : Sheet) : List CssDecl :=
    item_decls (Sheet.items s)

/// An item list's declarations.
#[terminating]
def item_decls (is : List Item) : List CssDecl :=
    match is {
        List.empty => List.empty,
        List.cons i rest =>
            match i {
                Item.item_rule rule => append (Rule.decls rule) (item_decls rest),
                Item.item_at_rule _ _ body => append (item_decls body) (item_decls rest),
            },
    }

/// `a` then `b`.
#[terminating]
def append (a : List CssDecl) (b : List CssDecl) : List CssDecl :=
    match a {
        List.empty => b,
        List.cons x rest => List.cons x (append rest b),
    }

/// Keep only the LAST declaration for each property, preserving the position of that
/// last occurrence. The reference cascade's whole content.
#[terminating]
def dedupe_last (ds : List CssDecl) : List CssDecl :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            if appears_later (CssDecl.prop d) rest
            then dedupe_last rest
            else List.cons d (dedupe_last rest),
    }

/// Whether `prop` is declared again in `ds`.
#[terminating]
def appears_later (prop : String) (ds : List CssDecl) : Bool :=
    match ds {
        List.empty => Bool.false,
        List.cons d rest =>
            if String.beq prop (CssDecl.prop d) then Bool.true else appears_later prop rest,
    }

/// A cascade's output list, read through a `Shared` handle in
/// `style_cascade`. `StyledNode` is `Copy` (an immutable record of scalars,
/// `Copy` declarations and keys), so duplicating the list shares one spine and
/// cannot duplicate a linear handle.
///
/// CONCRETE, because a parametric `[Copy A] Copy (List A)` is unsound on this
/// checker -- it would resolve for `List (Cell I64)` too (see
/// plans/type-system/parametric-instance-premise-not-discharged.md). The
/// `Copy (Option Color)` in `std/src/ansi.mo` is the same precedent.
pub instance Copy (List StyledNode) {
    def copy (xs : List StyledNode) : Pair (List StyledNode) (List StyledNode) :=
        Pair.pair xs xs
}

/// The per-sheet matched-item lists `gather` builds.
pub instance Copy (List Matched) {
    def copy (xs : List Matched) : Pair (List Matched) (List Matched) := Pair.pair xs xs
}

/// The declaration lists a styled node carries.
pub instance Copy (List CssDecl) {
    def copy (xs : List CssDecl) : Pair (List CssDecl) (List CssDecl) := Pair.pair xs xs
}

/// `element_slot` answers an `Option ArenaSlot`, and it is read through a
/// `Shared (List Node)` handle, so the `[Copy B]` gate needs this. `ArenaSlot`
/// is `Copy`, so duplicating the option duplicates only its `Copy` fields.
pub instance Copy (Option ArenaSlot) {
    def copy (o : Option ArenaSlot) : Pair (Option ArenaSlot) (Option ArenaSlot) :=
        match o {
            some s => match Copy.copy s {
                Pair.pair a b => Pair.pair (some a) (some b),
            },
            none => Pair.pair none none,
        }
}

/// A whole cascade result. Its only field is `List StyledNode`, which is `Copy`
/// (see above), so duplicating a `StyledTree` shares one immutable spine. A
/// benchmark that times a cascade needs to hold the result and read it for a
/// node count, which is what requires this.
pub instance Copy StyledTree {
    def copy (t : StyledTree) : Pair StyledTree StyledTree := Pair.pair t t
}
