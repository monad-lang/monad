// Understory's library root -- bare `use understory` resolves here.
//
// Explicit re-exports, no globs, the convention every mote's `lib.mo` follows.
//
// The layered story a caller sees, in the plan's own pipeline order:
//
//   `Stage.parse` -> `Document` -> `Stage.style` -> `Stage.layout` -> `List Box`
//                 -> `Stage.paint` -> `List Command`, wrapped as a `EngineFrame`
//
// and `Stage.frame` runs the whole thing. The value types live in `types.mo`, the
// seam in `stage.mo`, and `reference.mo` holds the deliberately trivial stages the
// differential tests compare a real stage against (S4.3).
//
// `Rect`/`Size` are re-exported because they are `canopy_layout`'s and a caller that
// receives a `List Box` needs to name a box's geometry without also importing that
// mote.

pub use lib::types {
    NodeKey, NodeKey.same, NodeKey.arena, NodeKey.index, NodeKey.of,
    Node, Attr,
    Document, Document.empty, Document.of, Document.of_roots,
    Document.nodes, Document.roots, Document.generation,
    Stylesheet, Stylesheet.author, Stylesheet.text,
    Viewport, Viewport.of, Viewport.of_dpr,
    Viewport.width, Viewport.height, Viewport.dpr, Viewport.size,
    Box, Box.of, Box.rect, Box.key, Box.depth,
    Command,
    EngineFrame, EngineFrame.empty, EngineFrame.of,
    EngineFrame.layout, EngineFrame.display_list, EngineFrame.box_count, EngineFrame.command_count,
}

pub use lib::stage {
    Stage, Stage.identity, Stage.of, Stage.frame, sheets_of,
    Stage.with_parse, Stage.with_style, Stage.with_layout, Stage.with_paint,
    Stage.parse, Stage.style, Stage.layout, Stage.paint,
    frame_identity,
}

pub use lib::style {
    StyledNode, StyledNode.decls, StyledNode.index,
    StyledTree, StyledTree.of, StyledTree.nodes, StyledTree.node_count,
    style_reference, style_cascade,
}

pub use lib::reference {
    Reference.parse, Reference.style, Reference.layout, Reference.paint,
    Reference.stage,
    Attr.flag, Attr.of, Attr.name, Attr.value, Attr.is_flag,
    node_leaf, node_literal, node_container,
}

// The geometry vocabulary a `List Box` is made of, re-exported so an embedder does
// not have to depend on `canopy_layout` directly to read `Box.rect`.
pub use canopy_layout {Rect, Size}
