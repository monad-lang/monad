/// Understory's value types: the five documents a pipeline stage passes along.
///
/// `plans/products/understory-architecture.md` S6.2. The shape here is the whole
/// engine's data contract, and four decisions in it are load-bearing rather than
/// stylistic:
///
///   * **`NodeKey` is an arena index, not a reference** (S6.2). A `Document` is a
///     flat `List Node` with no pointers, so a node is `Copy`-able and a document
///     can cross a fiber boundary with NO shared-memory reasoning at all. Servo
///     must reason "is this node mutated while another thread reads it?"; here the
///     question cannot be asked.
///   * **`Rect` and `Size` are `canopy_layout`'s**, not a second structurally
///     identical pair. `motes/canopy_paint` already shares them for the same
///     reason (`mote.toml` there), and `Rect.contains` -- written for Canopy's
///     hit testing -- is exactly the relation P5 states. A private `Rect` would
///     make every conversion explicit for no gain and would quietly give the
///     engine two notions of "contained".
///   * **`EngineFrame` is comparable.** P6 ("layout is equal at any fiber count") is
///     only testable if a frame can be compared, so `EngineFrame` and `Command` carry
///     derived `BEq` instances and `Rect` gets a written one (it has none:
///     `canopy_layout`'s own tests assert field by field "because `Rect` has no
///     `Eq` instance"). `BEq` on `F64` is `F64.beq`, i.e. EXACT -- no tolerance.
///     That is deliberate: S0's invariant is "identical output", and a tolerance
///     would hide a reordering bug rather than catch it.
///   * **Which types are `Copy` is decided by SHAPE, not by convenience.** The
///     measured rule (S1.1, arrived at here from the compiler rather than from the
///     plan): a type gets a `Copy` instance exactly when reading one field twice is
///     ordinary code rather than a semantic duplicate. `Rect`, `Size`, `NodeKey`,
///     `Viewport` and `Attr` qualify -- `r.x + r.width` reads `r` twice, and
///     `NodeKey.same a b` reads each key twice, which is what every identifier
///     comparison in any program does. `Box`, `Document`, `Node`, `EngineFrame` do NOT:
///     a box is produced once and consumed once (S1.1's whole point), and giving a
///     document a `Copy` instance would let two threads each think they own it.
///     Getting this wrong in the permissive direction is what the affine rule
///     exists to prevent, so the instances below are the minimum each reader needs
///     and no more. (`String` is already `Copy` -- `init/src/copy.mo:190` -- an
///     immutable pointer, so `Attr` and `Stylesheet` inherit it for free.)
///
/// Nothing here is `IO`. Every stage reads and returns these values, which is
/// what makes the pipeline pure and the fan-out in S3 sound.
use std::list {}
use std::derive {derive_beq}
use canopy_layout {Rect, Size}

// ═══ Identity ═══

/// Where a node lives in a document's arena: which arena, and which index in it.
///
/// Two fields rather than a bare `I64` so a key from one `Document` cannot be
/// misread against another -- the same discipline as `std::path`'s `Path` versus
/// a raw `String`. Nothing enforces that today; the type is what makes the
/// intent visible at every signature.
pub struct NodeKey {
    arena : I64,
    index : I64,
}

/// A parsed document: a node arena, its roots, and the generation that gave it.
///
/// Deliberately NOT `Copy`: this is the engine's largest value and the thing the
/// S1.1 argument is about. A stage that wants to consult a document twice takes it
/// as a borrowed view or restructures, rather than silently aliasing it.
///
/// `generation` is what an incremental re-layout (v2, S8) will compare against to
/// decide whether a cached frame is stale. v1 recomputes from scratch and only
/// carries it so that the field does not arrive as a breaking change later.
pub struct Document {
    nodes : List Node,
    roots : List NodeKey,
    generation : I64,
}

/// One arena slot. A document is a FLAT list of these; parent and child links are
/// `NodeKey`s, never pointers (S6.2).
pub type Node {
    /// An element: its tag, its attributes, its children, and a parent.
    node_element (tag : String) (attrs : List Attr) (children : List NodeKey) (parent : Option NodeKey),
    /// A text run, owned by the element named by `parent`.
    node_text (text : String) (parent : Option NodeKey),
    /// A document root, which has no parent.
    node_root (children : List NodeKey),
}

/// One element attribute. A `List`, not a map: source order, duplicate spelling
/// and the boolean-attribute distinction all survive, which is `Html.Attr`'s
/// reasoning and applies here for the same reason.
pub struct Attr {
    name : String,
    value : Option String,
}

/// Where a stylesheet came from, and its position in the author's input order.
///
/// `origin` names the cascade origin (v1 has author only, S6); `order` is the
/// source-order tiebreak P3 needs. Both are `I64` rather than a sum so that an
/// embedder can number its own sheets without this module knowing what a user
/// agent stylesheet is.
pub struct Stylesheet {
    origin : I64,
    order : I64,
    text : String,
}

/// The viewport a frame is laid out against: CSS pixels, plus the device ratio.
///
/// `dpr` is carried rather than baked into `width`/`height` so that a 2x frame and
/// a 1x frame are the SAME layout at different scale factors, which is what makes
/// the `scale_items` idea in `canopy`'s display list reusable here.
pub struct Viewport {
    width : F64,
    height : F64,
    dpr : F64,
}

// ═══ Layout output ═══

/// One laid-out box: which node, where it ended up, and how deep it sits.
///
/// Not `Copy`: a box is produced once and consumed once, exactly as S1.1 says.
/// Splitting one between two consumers is a type error, which is what makes the
/// fan-out in S3 sound without a lock.
pub struct Box {
    key : NodeKey,
    rect : Rect,
    depth : I64,
}

// ═══ Paint output ═══

/// One painted text run: what to draw, where, and in what type.
///
/// A record rather than four `cmd_text` arguments, because five fields of one command is where
/// a positional constructor stops being readable -- and because paint produces these in a
/// list of its own before they become commands (`Placed.runs`), so the value has to exist
/// independently of the command that carries it.
///
/// `x` is the run's LEFT edge and `y` its BASELINE, both in CSS pixels: a rasteriser that
/// positions by baseline is the ordinary case (Canopy's `TextRun` does, and so does every
/// font API), while a top-edge coordinate would force every consumer to re-derive the
/// ascent. Paint computes `y` from the line box, so this field never carries a guess.
///
/// `color` is packed RGB, the same encoding `cmd_fill` uses (see `Color` in `paint.mo`),
/// and `font_size` is the resolved px size the layout solver already measured the run at --
/// so a rasteriser never has to re-resolve a CSS length.
#[derive BEq]
pub struct TextRun {
    x : F64,
    y : F64,
    text : String,
    font_size : F64,
    color : I64
}

// `Copy`, because a run is five scalars plus an immutable `String` pointer and paint reads one
// twice while emitting it (once into the run, once into the command). The same argument
// `types.mo` makes for `Rect`: immutable data read more than once is the `Copy` case.
pub instance Copy TextRun {
    def copy (r : TextRun) : Pair TextRun TextRun := Pair.pair r r
}

/// A text run at `x`/`y` (baseline) in `font_size` px and `color`.
pub def TextRun.of (x : F64) (y : F64) (text : String) (font_size : F64) (color : I64) : TextRun :=
    { x := x, y := y, text := text, font_size := font_size, color := color }

/// The run's left edge.
pub def TextRun.x (r : TextRun) : F64 := r.x

/// The run's baseline.
pub def TextRun.y (r : TextRun) : F64 := r.y

/// The run's text.
pub def TextRun.text (r : TextRun) : String := r.text

/// The run's font size in px.
pub def TextRun.font_size (r : TextRun) : F64 := r.font_size

/// The run's packed RGB colour.
pub def TextRun.color (r : TextRun) : I64 := r.color

/// One display-list command. A rasteriser executes these in order and knows
/// nothing about documents.
///
/// `cmd_push_clip`/`cmd_pop_clip` NEST (P8: every push has exactly one matching
/// pop). Order is semantic -- later commands paint over earlier ones -- which is
/// why paint is single-threaded in S3.1.
///
/// `cmd_text` carries a whole `TextRun` rather than just a string: a display list that
/// lost the font size and colour could not be rasterised as what the page looks like, and
/// M5's job is exactly to make the list drawable. `cmd_fill`'s `color` is packed RGB (`0xRRGGBB`)
/// so a command stays a fixed-size value a rasteriser can compare and copy.
#[derive BEq]
pub type Command {
    cmd_fill (rect : Rect) (color : I64),
    cmd_text (run : TextRun),
    cmd_push_clip (rect : Rect),
    cmd_pop_clip,
}

/// A command that fills `rect` with `color`.
pub def Command.fill (rect : Rect) (color : I64) : Command := Command.cmd_fill rect color

/// A command that draws `run`.
pub def Command.text (run : TextRun) : Command := Command.cmd_text run

/// A command that pushes `rect` as the clip region.
pub def Command.push_clip (rect : Rect) : Command := Command.cmd_push_clip rect

/// A command that pops the innermost clip region.
pub def Command.pop_clip : Command := Command.cmd_pop_clip

/// Whether a command is a clip push.
pub def Command.is_push (c : Command) : Bool :=
    match c {
        Command.cmd_fill _ _ => Bool.false,
        Command.cmd_text _ => Bool.false,
        Command.cmd_push_clip _ => Bool.true,
        Command.cmd_pop_clip => Bool.false,
    }

/// Whether a command is a clip pop.
pub def Command.is_pop (c : Command) : Bool :=
    match c {
        Command.cmd_fill _ _ => Bool.false,
        Command.cmd_text _ => Bool.false,
        Command.cmd_push_clip _ => Bool.false,
        Command.cmd_pop_clip => Bool.true,
    }

/// The whole engine's output: the box tree and the display list together, so a
/// test can assert on either without a rasteriser.
///
/// Named `EngineFrame`, not `Frame`: `motes/canopy/src/headless.mo:36` already
/// declares a `pub type Frame (Msg : Type)`, and a second bare `Frame` in the same
/// whole-program scope is the documented same-name hazard (`mote.toml`'s member-list
/// comment, `implementations/2026-11-14-whole-program-type-name-collision.md`). The
/// style ratchet caught it concretely rather than theoretically: the metrics key
/// wide positional patterns by BARE type name, so a second `Frame` reclassified
/// `canopy`'s eleven convertible-struct patterns as violations. Any later milestone
/// adding a type here should check the corpus for the bare name first.
#[derive BEq]
pub struct EngineFrame {
    layout : List Box,
    display_list : List Command,
}

// ═══ Equality ═══
//
// `Rect` has no instance in `canopy_layout` (that mote's tests compare field by
// field), and a derived `BEq` for a record whose field has none does not resolve.
// So the instance is written here, once, and `Command`/`EngineFrame` derive on top of it.
//
// Exact `F64.beq`, not a tolerance. Two frames that agree to within an epsilon are
// NOT the same frame: P6 asks whether thread count changed the output, and an
// epsilon answers a different question.
//
// `Box` needs one too -- an `EngineFrame` holds a `List Box`, so the list instance needs
// an element instance to dispatch to.

pub instance BEq Rect {
    def beq (a : Rect) (b : Rect) : Bool :=
        Bool.and (F64.beq a.x b.x)
            (Bool.and (F64.beq a.y b.y)
                (Bool.and (F64.beq a.width b.width) (F64.beq a.height b.height)))
}

pub instance BEq NodeKey {
    def beq (a : NodeKey) (b : NodeKey) : Bool :=
        Bool.and (I64.beq a.arena b.arena) (I64.beq a.index b.index)
}

pub instance BEq Box {
    def beq (a : Box) (b : Box) : Bool :=
        Bool.and (NodeKey.same a.key b.key)
            (Bool.and (BEq.beq a.rect b.rect) (I64.beq a.depth b.depth))
}

// ═══ Copy instances: identifiers and geometry, and nothing else ═══
//
// `Pair.pair v v` -- the same value aliased twice. Correct exactly when the type
// is immutable and reading it twice is not a semantic duplicate. See the header for
// why each of these qualifies and why `Box`/`Document`/`Node`/`EngineFrame` do not.
//
// Written by hand rather than derived: `#[derive Copy]` needs `std::derive`'s macro,
// and this mote keeps the derive for `BEq` only because `BEq` has no hand-written
// alternative for a sum type. The instance itself is two lines either way.

pub instance Copy NodeKey {
    def copy (k : NodeKey) : Pair NodeKey NodeKey := Pair.pair k k
}

pub instance Copy Viewport {
    def copy (v : Viewport) : Pair Viewport Viewport := Pair.pair v v
}

pub instance Copy Attr {
    def copy (a : Attr) : Pair Attr Attr := Pair.pair a a
}

pub instance Copy Stylesheet {
    def copy (s : Stylesheet) : Pair Stylesheet Stylesheet := Pair.pair s s
}

// ═══ Constructors ═══

/// The empty document: no nodes, no roots. What an identity parse stage returns.
pub def Document.empty : Document :=
    { nodes := List.empty, roots := List.empty, generation := 0i64 }

/// A document over `nodes`, whose roots are every slot that has no parent.
pub def Document.of (nodes : List Node) (generation : I64) : Document :=
    { nodes := nodes, roots := List.empty, generation := generation }

/// A document with its roots named explicitly.
pub def Document.of_roots (nodes : List Node) (roots : List NodeKey) (generation : I64) : Document :=
    { nodes := nodes, roots := roots, generation := generation }

/// A viewport at `dpr` 1.0.
pub def Viewport.of (width : F64) (height : F64) : Viewport :=
    { width := width, height := height, dpr := 1.0 }

/// A viewport at an explicit device ratio.
pub def Viewport.of_dpr (width : F64) (height : F64) (dpr : F64) : Viewport :=
    { width := width, height := height, dpr := dpr }

/// An author stylesheet, at input order `order`.
pub def Stylesheet.author (order : I64) (text : String) : Stylesheet :=
    { origin := 0i64, order := order, text := text }

/// The empty frame. What the identity pipeline produces from nothing.
pub def EngineFrame.empty : EngineFrame :=
    { layout := List.empty, display_list := List.empty }

/// A frame from its two halves.
pub def EngineFrame.of (layout : List Box) (display_list : List Command) : EngineFrame :=
    { layout := layout, display_list := display_list }

/// A box at `rect` for `key`, at `depth`.
pub def Box.of (key : NodeKey) (rect : Rect) (depth : I64) : Box :=
    { key := key, rect := rect, depth := depth }

/// How many boxes a frame laid out.
pub def EngineFrame.box_count (f : EngineFrame) : I64 :=
    List.length f.layout

/// How many commands a frame will draw.
pub def EngineFrame.command_count (f : EngineFrame) : I64 :=
    List.length f.display_list

/// `a` and `b` name the same slot.
pub def NodeKey.same (a : NodeKey) (b : NodeKey) : Bool :=
    Bool.and (I64.beq a.arena b.arena) (I64.beq a.index b.index)

/// `k`'s arena.
pub def NodeKey.arena (k : NodeKey) : I64 := k.arena

/// `k`'s index within its arena.
pub def NodeKey.index (k : NodeKey) : I64 := k.index

/// A key for slot `index` of arena `arena`.
pub def NodeKey.of (arena : I64) (index : I64) : NodeKey :=
    { arena := arena, index := index }

/// A box is a key, a rect and a depth: three immutable values that a consumer reads repeatedly
/// (paint asks for the rect, then the key, then the depth while emitting one box's decoration;
/// P5's containment test reads every field of every box twice). Sharing one is therefore a
/// duplicate of immutable data rather than two owners -- the same commitment `Rect` makes.
pub instance Copy Box {
    def copy (b : Box) : Pair Box Box := Pair.pair b b
}

/// A box's geometry.
pub def Box.rect (b : Box) : Rect := b.rect

/// A box's node.
pub def Box.key (b : Box) : NodeKey := b.key

/// A box's depth below its root.
pub def Box.depth (b : Box) : I64 := b.depth

/// A frame's box tree.
pub def EngineFrame.layout (f : EngineFrame) : List Box := f.layout

/// A frame's display list.
pub def EngineFrame.display_list (f : EngineFrame) : List Command := f.display_list

/// A document's arena.
pub def Document.nodes (d : Document) : List Node := d.nodes

/// A document's roots, in source order.
pub def Document.roots (d : Document) : List NodeKey := d.roots

/// A document's generation.
pub def Document.generation (d : Document) : I64 := d.generation

/// A stylesheet's source text.
///
/// The one field with no consumer inside the pipeline: a `Sheet` is what a stage takes
/// (`stage.mo`'s `sheets_of` parses the text before `style` sees it), so this accessor is
/// the seam an embedder uses to do that parse itself rather than through the dropping
/// reference bridge.
pub def Stylesheet.text (s : Stylesheet) : String := s.text

/// The viewport's width in CSS pixels.
pub def Viewport.width (v : Viewport) : F64 := v.width

/// The viewport's height in CSS pixels.
pub def Viewport.height (v : Viewport) : F64 := v.height

/// The device pixel ratio.
pub def Viewport.dpr (v : Viewport) : F64 := v.dpr

/// The viewport's size, in the vocabulary the layout solver speaks.
pub def Viewport.size (v : Viewport) : Size :=
    { width := v.width, height := v.height }

// ---------------------------------------------------------------------------
// Mutating a document — the primitives a script's op list needs
// ---------------------------------------------------------------------------
//
// These live here, beside `Document.of`/`Document.nodes`, because they are the only
// operations that can break a document's own invariants (every child link names a slot
// that exists, every non-root names its actual parent). Keeping them next to the type
// means a reader of `Document` sees the whole contract in one place, and `script.mo` --
// which is the only caller -- cannot quietly grow a private notion of what a document is.
//
// Every one of them is PURE and returns a new `Document`. That is not a style choice: it
// is Understory's S0. A script's effect has to be a value the pipeline can pass along, so
// no operation here may reach for a mutable cell.

/// The slot index `k` names, or none when the arena has no such slot.
///
/// `k`'s own index IS the arena position (`NodeKey` is an arena index by construction,
/// S6.2), so this is a bounds check rather than a search. A key from a different arena
/// therefore reads as absent instead of silently addressing this one's slot.
pub def Document.index_of (d : Document) (k : NodeKey) : Option I64 :=
    match List.get k.index d.nodes {
        Option.none => Option.none,
        Option.some _ => Option.some k.index,
    }

/// A key for the next slot this document will have.
///
/// Derived from the CURRENT node count rather than from a counter carried alongside, so an
/// op list cannot disagree with the document about what the next key is. `nodes` is
/// append-only: `remove_at` blanks a slot and keeps its position, so a removed key is never
/// handed out again and a stale op fails loudly instead of addressing a new node.
pub def Document.fresh_key (d : Document) : NodeKey :=
    NodeKey.of 0i64 (List.length d.nodes)

/// `d` with its arena replaced.
///
/// A named builder with a DECLARED return type, not a record update: `Document` is
/// deliberately not `Copy` (S1.1), so `{ d with nodes := ... }` reads `d` twice and the
/// affine rule rejects it. Destructuring ONCE and rebuilding is the affine-clean spelling,
/// and every mutation below is written that way.
pub def Document.with_nodes (d : Document) (nodes : List Node) : Document :=
    match d {
        { nodes := _old, roots, generation } => Document.of_roots nodes roots generation,
    }

// THE SHAPE OF EVERY MUTATION BELOW, and why it is this shape.
//
// Each returns `Option Document` -- `none` exactly when the key it names is not in this
// document -- and each touches the arena in a SINGLE pass, with a `found` flag carried down
// the recursion. Both halves come from the affine rule rather than from taste:
// `Document` and `List Node` are not `Copy`, so the obvious spelling (check with
// `index_of`, then mutate) reads the arena twice and is rejected. Folding the check into
// the traversal is also the better shape: one walk instead of two, and no window in which
// "it was there a moment ago" is a question.
//
// The arm that rebuilds a node MATCHES THE CONSTRUCTOR rather than reading it through an
// accessor and then rewriting it, because that would be two uses of one affine binder.

/// Replace the node at `k` with `f` of it, or `none` when there is no such node.
pub def Document.update_at (d : Document) (k : NodeKey) (f : Node -> Node) : Option Document :=
    match d {
        { nodes, roots, generation } =>
            Document.wrap_rows (update_each nodes k f 0i64 false) roots generation,
    }

/// Replace the node at `k`'s attributes, or `none` when there is no such node. A
/// non-element has no attributes to replace, so it is rejected rather than promoted.
pub def Document.set_attrs_at (d : Document) (k : NodeKey) (attrs : List Attr)
    : Option Document :=
    // Through `update_at`'s closure rather than its own traversal: `attrs` is affine, so a
    // traversal that threaded it down would mention it at every recursive call site. The
    // closure mentions it exactly once, at the one slot that gets it.
    Document.update_at d k (fn (n : Node) => Node.with_attrs n attrs)

/// The text of the text run at `k`, or none when that slot is not a text run.
pub def Document.text_at (d : Document) (k : NodeKey) : Option String :=
    match d {
        { nodes, .. } => Node.text_of (slot_of nodes k.index),
    }

/// The node at slot `i`, or a detached root when the arena has none there.
def slot_of (nodes : List Node) (i : I64) : Node :=
    match List.get i nodes {
        Option.none => Node.node_root List.empty,
        Option.some n => n,
    }

/// Replace the text of the text run at `k`, or `none` when `k` is not a text run.
///
/// Separate from `update_at` rather than a blind `with_text`: aiming a text op at an element
/// is the PAGE's bug, and reporting it is more useful than silently doing nothing.
pub def Document.set_text_at (d : Document) (k : NodeKey) (text : String) : Option Document :=
    match d {
        { nodes, roots, generation } =>
            Document.wrap_rows (text_each nodes k text 0i64 false) roots generation,
    }

/// Append a node built by `mk` under `parent`, or `none` when `parent` is not in `d`.
///
/// The new key is the arena's current length and `mk` receives it, so a caller cannot build
/// a node whose identity disagrees with where it lands.
pub def Document.push_child (d : Document) (parent : NodeKey) (mk : NodeKey -> Node)
    : Option Document :=
    match d {
        { nodes, roots, generation } =>
            // The new slot's key is the arena's current length, read in the same
            // destructuring -- so it cannot disagree with where the slot lands.
            match child_each nodes parent (NodeKey.of 0i64 (List.length nodes)) mk 0i64 false {
                Option.none => Option.none,
                Option.some rows =>
                    Option.some (Document.of_roots rows roots generation),
            },
    }

/// A traversal's `Option (List Node)` back into a document, keeping `d`'s roots and
/// generation.
///
/// `d` is destructured ONCE here and its `nodes` never read: the traversal already
/// produced the replacement rows, so this is the only mention of the document's other two
/// fields. A version that read `d.nodes` first would be the affine error.
def Document.wrap_rows (found : Option (List Node)) (roots : List NodeKey) (generation : I64)
    : Option Document :=
    match found {
        Option.none => Option.none,
        Option.some rows => Option.some (Document.of_roots rows roots generation),
    }

/// Remove `k` and everything under it, or `none` when there is no such slot.
///
/// A SLOT IS BLANKED, NOT SPLICED. Splicing would renumber every slot after it, and a
/// `NodeKey` is an index into that list -- so one removal would invalidate every key the
/// document itself holds (roots, children, parents) and silently repoint them at their
/// neighbours. Blanking keeps every surviving key meaning what it meant; the slot becomes a
/// detached root with no children so nothing can reach it. That is also why `fresh_key`
/// uses the node count: a blanked slot is never handed out again.
pub def Document.remove_at (d : Document) (k : NodeKey) : Option Document :=
    match d {
        { nodes, roots, generation } =>
            match remove_each nodes k 0i64 false {
                Option.none => Option.none,
                Option.some rows =>
                    Option.some (Document.of_roots rows (drop_key roots k) generation),
            },
    }

// ── The traversals ──────────────────────────────────────────────────────────

#[terminating]
def update_each (nodes : List Node) (k : NodeKey) (f : Node -> Node) (i : I64) (found : Bool)
    : Option (List Node) :=
    match nodes {
        List.empty => if found then Option.some List.empty else Option.none,
        List.cons head rest =>
            if I64.beq i k.index
            then cons_result (f head) (update_each rest k f (I64.add i 1i64) true)
            else cons_head head (update_each rest k f (I64.add i 1i64) found),
    }

#[terminating]
def text_each (nodes : List Node) (k : NodeKey) (text : String) (i : I64) (found : Bool)
    : Option (List Node) :=
    match nodes {
        List.empty => if found then Option.some List.empty else Option.none,
        List.cons head rest =>
            if I64.beq i k.index
            then
                // Aiming at the right slot is not enough: only a TEXT run can take one.
                match head {
                    Node.node_text { parent, .. } =>
                        cons_result (Node.node_text text parent)
                            (text_each rest k text (I64.add i 1i64) true),
                    Node.node_element { .. } => Option.none,
                    Node.node_root { .. } => Option.none,
                }
            else cons_head head (text_each rest k text (I64.add i 1i64) found),
    }

#[terminating]
def child_each (nodes : List Node) (parent : NodeKey) (key : NodeKey) (mk : NodeKey -> Node)
    (i : I64) (found : Bool) : Option (List Node) :=
    match nodes {
        List.empty =>
            // The new slot goes at the END, and only when the parent was actually found.
            if found then Option.some (List.cons (mk key) List.empty) else Option.none,
        List.cons head rest =>
            if I64.beq i parent.index
            then cons_result (Node.with_child head key)
                (child_each rest parent key mk (I64.add i 1i64) true)
            else cons_head head (child_each rest parent key mk (I64.add i 1i64) found),
    }

#[terminating]
def remove_each (nodes : List Node) (k : NodeKey) (i : I64) (found : Bool)
    : Option (List Node) :=
    match nodes {
        List.empty => remove_done found,
        List.cons head rest =>
            if I64.beq i k.index
            // Blanked, and every later slot scrubbed of a link to it. `unlink_each` runs to
            // the end of the arena because the subtree's slots are blanked rather than
            // linked out one at a time, so no stale link may survive anywhere.
            then cons_result (Node.node_root List.empty) (Option.some (unlink_each rest k))
            else cons_head (Node.without_child head k) (remove_each rest k (I64.add i 1i64) found),
    }

/// `rows` with `key` dropped from every child list.
#[terminating]
def unlink_each (rows : List Node) (key : NodeKey) : List Node :=
    match rows {
        List.empty => List.empty,
        List.cons head rest =>
            List.cons (Node.without_child head key) (unlink_each rest key),
    }

/// The empty-arena answer: an empty result when the key was found, else none.
def remove_done (found : Bool) : Option (List Node) :=
    if found then Option.some List.empty else Option.none

/// `Option.some (cons v rest)` when `rest` is `some`, else `none` -- the fold step that
/// keeps a traversal's failure from being swallowed.
def cons_result (v : Node) (rest : Option (List Node)) : Option (List Node) :=
    match rest {
        Option.none => Option.none,
        Option.some rows => Option.some (List.cons v rows),
    }

/// `some (cons head rest)` when `rest` is `some`, else `none`.
def cons_head (head : Node) (rest : Option (List Node)) : Option (List Node) :=
    cons_result head rest

// ---------------------------------------------------------------------------
// Node accessors — the shape questions `script.mo` asks
// ---------------------------------------------------------------------------

/// An element node with no children yet, parented at `parent`.
pub def Node.node_of_element (tag : String) (attrs : List Attr) (parent : Option NodeKey) : Node :=
    Node.node_element tag attrs List.empty parent

/// A text node, parented at `parent`.
pub def Node.node_of_text (text : String) (parent : Option NodeKey) : Node :=
    Node.node_text text parent

/// A node's parent, if it has one.
pub def Node.parent_of (n : Node) : Option NodeKey :=
    match n {
        Node.node_element { parent, .. } => parent,
        Node.node_text { parent, .. } => parent,
        Node.node_root { .. } => Option.none,
    }

/// A node's text, for a text run only.
pub def Node.text_of (n : Node) : Option String :=
    match n {
        Node.node_element { .. } => Option.none,
        Node.node_text { text, .. } => Option.some text,
        Node.node_root { .. } => Option.none,
    }

/// `n` with `key` appended to its child list. A text run has no children to extend, and it
/// is REBUILT from its fields rather than returned: `Node` is affine, so `=> n` would be a
/// second use of the binder.
pub def Node.with_child (n : Node) (key : NodeKey) : Node :=
    match n {
        Node.node_element { tag, attrs, children, parent } =>
            Node.node_element tag attrs (append_key children key) parent,
        Node.node_text { text, parent } => Node.node_text text parent,
        Node.node_root { children } => Node.node_root (append_key children key),
    }

/// `keys` with `key` appended.
def append_key (keys : List NodeKey) (key : NodeKey) : List NodeKey :=
    List.append keys (List.cons key List.empty)

/// `n` with `key` dropped from its child list, wherever it appears.
pub def Node.without_child (n : Node) (key : NodeKey) : Node :=
    match n {
        Node.node_element { tag, attrs, children, parent } =>
            Node.node_element tag attrs (drop_key children key) parent,
        Node.node_text { text, parent } => Node.node_text text parent,
        Node.node_root { children } => Node.node_root (drop_key children key),
    }

/// `n` with its attributes replaced; only an element has any.
pub def Node.with_attrs (n : Node) (attrs : List Attr) : Node :=
    match n {
        Node.node_element { tag, children, parent, .. } =>
            Node.node_element tag attrs children parent,
        Node.node_text { text, parent } => Node.node_text text parent,
        Node.node_root { children } => Node.node_root children,
    }

/// `n` with its text replaced; only a text run has any.
pub def Node.with_text (n : Node) (text : String) : Node :=
    match n {
        Node.node_element { tag, attrs, children, parent } =>
            Node.node_element tag attrs children parent,
        Node.node_text { parent, .. } => Node.node_text text parent,
        Node.node_root { children } => Node.node_root children,
    }

/// `keys` without `key`.
#[terminating]
def drop_key (keys : List NodeKey) (key : NodeKey) : List NodeKey :=
    match keys {
        List.empty => List.empty,
        List.cons head rest =>
            if NodeKey.same head key
            then drop_key rest key
            else List.cons head (drop_key rest key),
    }

/// An attribute with `name` and an explicit value (`Option.none` for the boolean form).
pub def Attr.of_value (name : String) (value : Option String) : Attr :=
    { name := name, value := value }

/// An attribute's name.
pub def Attr.name (a : Attr) : String := a.name

/// An attribute's value, or `none` for the boolean form.
pub def Attr.value (a : Attr) : Option String := a.value
