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
    TextRun, TextRun.of,
    Command, Command.fill, Command.text, Command.push_clip, Command.pop_clip,
    Command.is_push, Command.is_pop,
    EngineFrame, EngineFrame.empty, EngineFrame.of,
    EngineFrame.layout, EngineFrame.display_list, EngineFrame.box_count, EngineFrame.command_count,
}

pub use lib::stage {
    real_parse,
    Stage, Stage.identity, Stage.of, Stage.frame, sheets_of,
    Stage.with_parse, Stage.with_style, Stage.with_layout, Stage.with_paint,
    Stage.parse, Stage.style, Stage.layout, Stage.paint,
    Stage.real,
    frame_identity, frame_real, frame_source, frame_placed,
    frame_scripted, script_error,
}

pub use lib::style {
    StyledNode, StyledNode.decls, StyledNode.index, StyledNode.children, StyledNode.parent,
    StyledNode.text, StyledNode.is_blank_run, styled_from_node,
    StyledTree, StyledTree.of, StyledTree.nodes, StyledTree.node_count, StyledTree.roots,
    roots_of,
    style_reference, style_cascade, style_document,
    style_slot_style, style_parallel,
    StyleBatch, StyleBatch.first, StyleBatch.count, StylePlan, style_batches_of,
    style_batch_nodes,
    RankedSheet, RankedSheet.origin, RankedSheet.parsed,
}

/// The user-agent stylesheet: what a browser gives a page no author styled.
///
/// Its rules rank at `Origin.origin_user_agent`, which is what makes an author's
/// `span { display: block }` beat the UA sheet's `span { display: inline }` and an author's
/// silence leave the UA rule in place. `style_document` is the entry point that composes it;
/// `ua_sheet` is here so an embedder can inspect or reuse it.
pub use lib::ua_sheet {ua_sheet, ua_sheets}

/// Custom properties and `var()`: the palette layer a real sheet is written in.
///
/// `style.mo` walks each node's ancestor chain for `--name` bindings and substitutes every `var()`
/// before the declarations reach the computed layer, so `:root { --bg: #0d1117 }` plus `background:
/// var(--bg)` yields a real colour instead of `color_none`. The pieces are here for a caller that
/// wants the substitution without a document (`sheet_bindings` + `substitute`) and for the tests.
pub use lib::custom_props {
    Binding, Binding.of, is_custom_name, bindings_of, lookup, has_custom, has_custom_list,
    any_custom, any_var_use, value_has_var, component_has_var,
    substitute, substitute_value, substitute_component, resolve_var, fallback_of,
    sheet_bindings,
}

/// The computed-value layer: declarations resolved to the numbers a solver reads.
pub use lib::computed {
    CssLength, CssLength.is_auto, CssLength.px_or, CssLength.of_component,
    CssDisplay, CssDisplay.of_name, CssDisplay.is_none,
    CssOverflow, CssOverflow.of_name, CssOverflow.clips,
    color_none, color_is_set, color_of_rgb, color_of_name, color_of_hex, color_of_component,
    color_red, color_green, color_blue, hex_digit_at,
    ComputedStyle, ComputedStyle.initial, ComputedStyle.of_decls,
    ComputedStyle.of_decls_inheriting,
    ComputedStyle.display, ComputedStyle.width, ComputedStyle.height,
    ComputedStyle.margin, ComputedStyle.padding, ComputedStyle.border, ComputedStyle.font_size,
    ComputedStyle.overflow, ComputedStyle.background, ComputedStyle.color,
    ComputedStyle.line_height, line_height_css, max_width_decl, capped_width,
    CssLength.length_pct,
    default_font_size, numeric_part, unit_part,
    Side, Side.side_top, Side.side_right, Side.side_bottom, Side.side_left,
    edges_with, slot_px_value,
}

/// The block/inline solver: M3, plus M4's fiber fan-out.
pub use lib::layout {
    layout_block, paint_nothing,
    LayoutMetrics, LayoutMetrics.monospace, LayoutMetrics.default,
    LayoutMetrics.width_of, LayoutMetrics.height_at,
    LayoutEnv, generates_no_box,
    f_add, f_sub, f_mul, f_max, f_lt, f_gt, f_at_least_zero,
    ContentBox,
    Placed, Placed.empty, layout_placed, baseline_of, default_text_color, own_font_size,
    layout_parallel, Run, Run.advance, Run.keys, partitions,
    fan_out, fan_out_own, batches_of, clamp_workers, RunPlan, Arranged,
    words_of, plan_lines, WordPiece, WordPiece.text_of, WordPiece.gap_of,
    LinePlan, LinePlan.text_of, LinePlan.width_of,
}

/// The DOM-op seam and the script stage: what a script may declare, and how it is applied.
pub use lib::dom_ops {
    DomOp, ScriptEffect, ScriptEffect.of, ScriptEffect.none, ScriptEffect.ops,
    DomOpError, DomOpError.render, apply_effect, render_key,
}

/// Running a page's script through canebrake and reading its ops.
pub use lib::script {
    ScriptError, ScriptError.render, run_script, parse_effect,
}

/// The real parse stage (M1): HTML source to this engine's arena document.
///
/// `Markup.parse` is the only stage that knows the source format; everything after it walks a
/// `Document`. The HTML grammar lives in `motes/xml_html` (`Html.parse`) and this module converts
/// its tree -- see `src/markup.mo` for the numbering rule and for what is deliberately not in the
/// arena (comments, doctypes, script bodies).
pub use lib::markup {
    Markup.ParseError, Markup.ParseError.inner, Markup.ParseError.offset,
    Markup.ParseError.message, Markup.ParseError.is_unsupported,
    Markup.ParseError.position, Markup.ParseError.render,
    Markup.parse,
    Build, Build.empty, Build.nodes, Build.next_key, Build.count, Build.push, Build.replace,
}

/// The M5 paint stage: placed boxes and runs to a display list.
///
/// `paint_placed` reads only what layout decided (`Placed`) plus the cascaded declarations in the
/// `StyledTree`, which is S4.2's rule made structural: paint cannot invent geometry because it is
/// never given the document or a length to resolve.
pub use lib::paint {paint_placed, default_border_color}

pub use lib::reference {
    Reference.parse, Reference.style, Reference.layout, Reference.paint,
    Reference.stage,
    Attr.flag, Attr.of, Attr.name, Attr.value, Attr.is_flag,
    node_leaf, node_literal, node_container,
}

// The geometry vocabulary a `List Box` is made of, re-exported so an embedder does
// not have to depend on `canopy_layout` directly to read `Box.rect`.
pub use canopy_layout {Rect, Size}
