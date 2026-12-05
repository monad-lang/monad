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

/// One display-list command. A rasteriser executes these in order and knows
/// nothing about documents.
///
/// `cmd_push_clip`/`cmd_pop_clip` NEST (P8: every push has exactly one matching
/// pop). Order is semantic -- later commands paint over earlier ones -- which is
/// why paint is single-threaded in S3.1.
#[derive BEq]
pub type Command {
    cmd_fill (rect : Rect) (color : I64),
    cmd_text (x : F64) (y : F64) (run : String),
    cmd_push_clip (rect : Rect),
    cmd_pop_clip,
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
