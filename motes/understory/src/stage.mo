/// The stage seam: the pipeline as four pure functions, so a stage is a value.
///
/// `plans/products/understory-architecture.md` S4 (composition) and S4.3 (why the
/// plugin structure is not speculative). Each stage is a record of function
/// fields rather than a class with a dictionary parameter, and that is the same
/// choice `canopy_layout`'s `TextMetrics` makes for the same reason: the question
/// the rest of the engine actually asks is "measure this", and a class would force
/// every caller -- including a test that wants one trivial stage -- to import a
/// dictionary for it.
///
/// WHAT THIS DOES NOT BUILD YET, and why. S4.1 sketches a `StageDescriptor` with
/// `provides`/`requires` capability lists, checked by the Loom loader BEFORE a
/// stage runs, so a missing capability is a `Result` error at mount time. That is
/// M6's job, and it needs Loom's `Loader` (`motes/loom/src/loader.mo`) which lands
/// with S9 gap 6. Building the descriptor now would mean writing a capability
/// checker with nothing to check it against -- exactly the speculation S3.3
/// argues against. What lands here is the part M0's gate needs: a stage as a
/// VALUE, so the reference stage and the real one are interchangeable today and
/// the differential tests in S4.3 work from the first milestone rather than after
/// the last one.
///
/// THE INVARIANT THIS FILE EXISTS TO MAKE CHECKABLE. Every field is a total
/// function with no `IO` in its type. A stage cannot read global state, cannot
/// perform an effect, and cannot consult how many fibers exist -- not by policy,
/// but because there is no place in the signature to put one. That is S0's
/// "a frame is a pure function of (Document, List Stylesheet, Viewport)" turned
/// into a type rather than a comment.
use lib::types {
    Box, Command, Document, EngineFrame, Stylesheet, Viewport,
}

/// The four stages, each a pure function of the previous stage's output.
///
/// `parse` goes from source bytes to a document; `style` resolves a computed style
/// per node (as a `Document`-shaped value: the resolved declarations, keyed by node,
/// are M2's concrete type and this seam does not fix it yet); `layout` produces the
/// box list; `paint` produces the display list.
///
/// `style`'s output type is `StyledTree`, which M0 does NOT define: it is the one
/// stage whose intermediate type M2 will design, and inventing a placeholder now
/// would give every later change a migration to pay for. A reference `style`
/// therefore returns the document it was handed, and the layout stage reads it
/// directly. When M2 lands, `StyledTree` becomes a real type and this record gains
/// one parameter -- a change confined to this file and to `reference.mo`.
///
/// `Copy`, like `TextMetrics`. A stage is a bundle of immutable closures, so
/// building a pipeline out of them (`with_paint` reads `s`'s three other fields while
/// producing a value that also contains them) is ordinary code, not a semantic
/// duplicate. Without the instance, `Stage.with_paint` is rejected as "`s` is used 3
/// times but is affine" -- the rule firing on plumbing rather than on design, which
/// is exactly the distinction the `Copy` decision in `types.mo` draws.
pub struct Stage {
    /// Source bytes plus the stylesheets, to a parsed document.
    parse : String -> Document,
    /// A document plus the stylesheets, to the styled tree (M0: the document).
    style : Document -> List Stylesheet -> Document,
    /// A styled tree plus the viewport, to the box list.
    layout : Document -> Viewport -> List Box,
    /// A styled tree plus the box list, to the display list.
    paint : Document -> List Box -> List Command,
}

pub instance Copy Stage {
    def copy (s : Stage) : Pair Stage Stage := Pair.pair s s
}

/// The identity pipeline: every stage is as trivial as it can be while still
/// being total. This is the "reference implementation" column of S6, which exists
/// so that differential testing works from M2 rather than after the real
/// implementation is finished (S4.3).
///
/// It is also the M0 gate: an all-reference engine must round-trip (S8's M0 row).
pub def Stage.identity : Stage :=
    { parse := fn (source : String) => Document.empty,
        style := fn (d : Document) (_sheets : List Stylesheet) => d,
        layout := fn (_d : Document) (_vp : Viewport) => List.empty,
        paint := fn (_d : Document) (_boxes : List Box) => List.empty }

/// Run one stage's `parse`.
pub def Stage.parse (s : Stage) (source : String) : Document :=
    s.parse source

/// Run one stage's `style`.
pub def Stage.style (s : Stage) (d : Document) (sheets : List Stylesheet) : Document :=
    s.style d sheets

/// Run one stage's `layout`.
pub def Stage.layout (s : Stage) (d : Document) (vp : Viewport) : List Box :=
    s.layout d vp

/// Run one stage's `paint`.
pub def Stage.paint (s : Stage) (d : Document) (boxes : List Box) : List Command :=
    s.paint d boxes

/// The driver: `parse -> style -> layout -> paint`, wired in that order.
///
/// S0's "five pure functions and one driver". The driver's whole content is the
/// composition order, which is why it is worth a named def: the order is the one
/// thing about it that can be wrong, and a test can replace a stage to observe it.
///
/// NAMED on the plan's own surface: `pub def frame (doc : Document)
/// (sheets : List Stylesheet) (vp : Viewport) : EngineFrame`. There is deliberately no
/// separate "run the pipeline from source" entry point yet -- S0's signature takes
/// an already-parsed `Document`, so an embedder parses once and frames many times.
pub def Stage.frame (s : Stage) (doc : Document) (sheets : List Stylesheet) (vp : Viewport) : EngineFrame :=
    let styled := s.style doc sheets in
    let boxes := s.layout styled vp in
    let cmds := s.paint styled boxes in
    EngineFrame.of boxes cmds

/// `frame` against the identity pipeline: the M0 gate's subject.
pub def frame_identity (doc : Document) (sheets : List Stylesheet) (vp : Viewport) : EngineFrame :=
    Stage.frame Stage.identity doc sheets vp

/// Assemble a `Stage` from its four fields.
///
/// Takes them explicitly rather than being derived from `Stage.identity` so that a
/// test can vary exactly one.
pub def Stage.of
    (parse : String -> Document)
    (style : Document -> List Stylesheet -> Document)
    (layout : Document -> Viewport -> List Box)
    (paint : Document -> List Box -> List Command) : Stage :=
    { parse := parse, style := style, layout := layout, paint := paint }

/// Replace only the `paint` stage. S7's composition gate: "replacing `paint` with
/// the identity stage type-checks and passes the layout tests".
pub def Stage.with_paint (s : Stage) (paint : Document -> List Box -> List Command) : Stage :=
    Stage.of s.parse s.style s.layout paint

/// Replace only the `layout` stage.
pub def Stage.with_layout (s : Stage) (layout : Document -> Viewport -> List Box) : Stage :=
    Stage.of s.parse s.style layout s.paint

/// Replace only the `style` stage.
pub def Stage.with_style (s : Stage) (style : Document -> List Stylesheet -> Document) : Stage :=
    Stage.of s.parse style s.layout s.paint

/// Replace only the `parse` stage.
pub def Stage.with_parse (s : Stage) (parse : String -> Document) : Stage :=
    Stage.of parse s.style s.layout s.paint
