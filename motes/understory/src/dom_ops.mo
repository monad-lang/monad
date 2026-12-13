/// The DOM operations a script declares: the only way a script may affect a document.
///
/// `plans/library-ideas/javascript-engine.md` S7.1 fixes this boundary, and the type is
/// what makes it enforceable. Understory's S0 says a frame is a PURE function of
/// `(Document, List Stylesheet, Viewport)`; a script that mutated a document in place
/// would make that false. So a script does not mutate -- it declares:
///
///     script runs -> List DomOp   (a value)
///                 -> apply       (pure, this file)
///                 -> frame       (pure, S0)
///
/// The plan calls the engine's half `CbDomOp` and says the browser owns the data type.
/// This is that type on Understory's side, and it carries no canebrake type on purpose: an
/// op names a parent, a tag, an attribute or a text run -- everything any document model
/// has -- so the whole engine never has to know what a `CbVal` is. `dom_ops.mo` is the
/// other half of the seam (running a script and reading its ops); `script.mo` is the stage
/// that wires the two together.
use lib::types {
    Attr, Document, Node, NodeKey, NodeKey.arena, NodeKey.index,
    Document.index_of, Document.text_at, Document.fresh_key, Document.push_child,
    Document.set_attrs_at, Document.set_text_at, Document.remove_at,
    Node.node_of_element, Node.node_of_text,
}

/// One declared mutation.
///
/// `parent` names an EXISTING node, and a created node's key is the arena's next slot -- so
/// an op's meaning never depends on the document having grown a particular way first. That
/// is what keeps a list of ops applicable one walk at a time.
pub type DomOp {
    /// Create an element `tag` with `attrs` under `parent`.
    dom_create_element (parent : NodeKey) (tag : String) (attrs : List Attr),
    /// Create a text run under `parent`.
    dom_create_text (parent : NodeKey) (text : String),
    /// Replace `node`'s attributes. A `set`, not a `merge`: a merge would make the result
    /// depend on the op's position in a list whose order is the SCRIPT's.
    dom_set_attrs (node : NodeKey) (attrs : List Attr),
    /// Replace `node`'s text (only meaningful for a text run).
    dom_set_text (node : NodeKey) (text : String),
    /// Remove `node` and, transitively, its subtree.
    dom_remove (node : NodeKey),
}

/// `DomOp` is `Copy`: every field is `NodeKey`/`String`/`List Attr`, and a list of ops is
/// read by a test that asserts on it and then applies it -- two uses of one value, which is
/// ordinary code rather than a semantic duplicate (the `types.mo` rule).
pub instance Copy DomOp {
    def copy (o : DomOp) : Pair DomOp DomOp := Pair.pair o o
}

/// A script's effect on a document: the ops it declared, in the order it declared them.
///
/// A `List` and not a set: `dom_remove` before a `dom_set_attrs` on the same node differs
/// from the reverse, and the engine's emission order is meaningful enough to preserve.
pub struct ScriptEffect {
    ops : List DomOp,
}

pub def ScriptEffect.of (ops : List DomOp) : ScriptEffect :=
    { ops := ops }

/// No effect: what a script that did nothing, failed to compile or threw before any op
/// yields. Applying it is the identity, which is what makes the absent-script path provably
/// a no-op rather than merely believed to be one.
pub def ScriptEffect.none : ScriptEffect :=
    { ops := List.empty }

pub def ScriptEffect.ops (e : ScriptEffect) : List DomOp := e.ops

/// Why an op list could not be applied.
///
/// A closed sum rather than a `String`, so a test asserts on the CLASS of failure (a browser
/// must tell "the page's script is wrong" from "the engine is wrong") and only renders text
/// at the edge.
pub type DomOpError {
    /// The op named a node the document being applied to does not have.
    dom_op_missing_node (key : NodeKey),
    /// `dom_set_text` was aimed at a node that is not a text run.
    dom_op_not_text (key : NodeKey),
}

pub def DomOpError.render (e : DomOpError) : String :=
    match e {
        DomOpError.dom_op_missing_node k =>
            String.concat "dom: no such node " (render_key k),
        DomOpError.dom_op_not_text k =>
            String.concat "dom: not a text node " (render_key k),
    }

/// A key as `arena:index`, the spelling every diagnostic in this engine uses.
pub def render_key (k : NodeKey) : String :=
    String.concat (I64.to_string (NodeKey.arena k))
        (String.concat ":" (I64.to_string (NodeKey.index k)))

// ---------------------------------------------------------------------------
// Applying an op list
// ---------------------------------------------------------------------------

/// Apply a whole effect to a document, or say which op was impossible.
///
/// PURE, and total on the well-formed case: the only failures are an op naming a slot the
/// document does not have, or a text op aimed at an element. Every mutator below answers
/// `Option Document` so the check happens INSIDE its own traversal -- one walk, and no
/// window in which the key could have stopped existing. (The affine rule would reject a
/// check-then-mutate spelling anyway: `Document` is not `Copy`, so reading it twice is an
/// error.)
pub def apply_effect (d : Document) (e : ScriptEffect) : Result DomOpError Document :=
    apply_ops d (ScriptEffect.ops e)

def apply_ops (d : Document) (ops : List DomOp) : Result DomOpError Document :=
    match ops {
        List.empty => Result.ok d,
        List.cons op rest => apply_one d op rest,
    }

/// One op, then the rest: a fold whose step can fail.
#[terminating]
def apply_one (d : Document) (op : DomOp) (rest : List DomOp)
    : Result DomOpError Document :=
    match op {
        DomOp.dom_create_element parent tag attrs =>
            updated (Document.push_child d parent (fn (_key : NodeKey) =>
                Node.node_of_element tag attrs (Option.some parent))) parent rest,
        DomOp.dom_create_text parent text =>
            updated (Document.push_child d parent (fn (_key : NodeKey) =>
                Node.node_of_text text (Option.some parent))) parent rest,
        DomOp.dom_set_attrs node attrs =>
            updated (Document.set_attrs_at d node attrs) node rest,
        DomOp.dom_set_text node text =>
            // `set_text_at` already answers `none` for a non-text slot, so asking with
            // `text_at` first would read `d` twice for the same question.
            match Document.set_text_at d node text {
                Option.none => Result.err (DomOpError.dom_op_not_text node),
                Option.some applied => apply_ops applied rest,
            },
        DomOp.dom_remove node =>
            updated (Document.remove_at d node) node rest,
    }

/// The rest of the fold, given a mutator's answer. A `none` means the op named a slot the
/// document does not have, which is the page's bug and is reported as one.
def updated (next : Option Document) (node : NodeKey) (rest : List DomOp)
    : Result DomOpError Document :=
    match next {
        Option.none => Result.err (DomOpError.dom_op_missing_node node),
        Option.some applied => apply_ops applied rest,
    }
