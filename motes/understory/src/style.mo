/// The reference style stage: last-declaration-wins, no cascade.
///
/// `plans/products/understory-architecture.md` S6's reference column for CSS, now
/// built on `motes/css`'s value model instead of being a constant. This is the first
/// real consumer of that mote, and it is deliberately the REFERENCE behaviour rather
/// than the cascade: for each element, every rule's declarations are applied in source
/// order and the last declaration for a property wins. No specificity, no selector
/// matching, no inheritance -- those are M2 proper.
///
/// WHY THIS SHAPE IS THE RIGHT M2 SEAM. Two things had to be true before a real cascade
/// could land, and both now are:
///
///   * a stylesheet has a typed VALUE to walk (`Css.Sheet`, not a `String`), so the
///     stage is a pure function over data;
///   * the stage is still `IO`-free and still a field of `Stage`, so the differential
///     test in S4.3 can compare it against anything else with the same signature.
///
/// The output is a `List StyledNode`: one entry per element, holding the properties
/// that resolved and the node they resolved for. A map would be tempting, but the
/// order is what a caller diffs, and `M2`'s real cascade must produce the same order
/// from the same input -- which is the property this stage exists to pin.
use std::list {}
use std::derive {derive_beq}
use init::shared {Shared}
use init::clone {Clone}
use css::lib {CssDecl, Component, Sheet, Rule, Item}
use css::lib {CssDecl.prop, CssDecl.value, Sheet.items, Rule.decls, Rule.selectors}

/// One node's resolved style: which node, and the property/values that won.
#[derive BEq]
pub struct StyledNode {
    index : I64,
    decls : List CssDecl,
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

pub instance Copy CssDecl {
    def copy (d : CssDecl) : Pair CssDecl CssDecl := Pair.pair d d
}

/// `Clone CssDecl` is what makes `Clone (List CssDecl)` resolve at `repeat_node`'s call
/// site. Without it the constraint is satisfiable in the signature but has no instance
/// to pass, and the failure is a RUNTIME "no instance found" in a compiled binary --
/// which is how this one was found. A `CssDecl` is immutable, so its clone is itself.
pub instance Clone CssDecl {
    def clone (x : Shared CssDecl) : CssDecl := Shared.get x
}

pub instance Copy StyledNode {
    def copy (n : StyledNode) : Pair StyledNode StyledNode := Pair.pair n n
}

/// A styled tree over `nodes`.
pub def StyledTree.of (nodes : List StyledNode) : StyledTree :=
    { nodes := nodes }

/// The tree's nodes, in document order.
pub def StyledTree.nodes (t : StyledTree) : List StyledNode := t.nodes

/// How many nodes got a style.
pub def StyledTree.node_count (t : StyledTree) : I64 :=
    List.length t.nodes

/// A node's declarations, in the order they won.
pub def StyledNode.decls (n : StyledNode) : List CssDecl := n.decls

/// A node's arena index.
pub def StyledNode.index (n : StyledNode) : I64 := n.index

/// Apply `sheets` to `node_count` elements, last declaration per property wins.
///
/// The reference cascade. Every selector matches every node (`no selector matching` is
/// the reference behaviour, not an omission to be fixed here), so the effective result
/// is "the union of all declarations, later declarations overriding earlier ones".
///
/// Node count is a parameter rather than a `Document` because this stage must not need
/// the markup model: that is what keeps `motes/css` and this module both markup-agnostic
/// and lets M1's parser land independently.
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
/// node rebuilds an owned list from the borrowed view. (`Clone.clone` on the list does not
/// resolve here -- the bare class method is selected and a compiled binary then reports
/// "no instance found" at RUNTIME, which cost a debugging round; a hand-written walk is
/// both clearer and checkable.) This is also the shape M2 wants: a real cascade gives
/// each element its own resolved set.
#[terminating]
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
#[terminating]
def duplicate_decls (ds : Shared (List CssDecl)) (acc : List CssDecl) : List CssDecl :=
    match Shared.get ds {
        List.empty => reverse_decls acc List.empty,
        // `CssDecl` is `Copy`, so the view can be duplicated out -- but the LIST spine
        // still has to be rebuilt, and the tail must go back behind a handle because a
        // list is affine. `Clone.clone` on the element is the sanctioned exit from the
        // view (`View`/`Shared` reject storing one).
        List.cons d rest =>
            duplicate_decls (Shared.of rest) (List.cons (Clone.clone (Shared.of d)) acc),
    }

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
