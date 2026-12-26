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
    Box, Command, Document, EngineFrame, Stylesheet, Stylesheet.text, Viewport,
}
use css::lib {Sheet, Css.parse}
use lib::style {StyledTree, style_cascade, style_document}
use lib::layout {Placed, layout_block, layout_placed, paint_nothing}
use lib::paint {paint_placed}
use lib::script {ScriptError, run_script}
use lib::markup {Markup.ParseError, Markup.parse}

/// The four stages, each a pure function of the previous stage's output.
///
/// `parse` goes from source bytes to a document; `style` resolves a computed style
/// per node, as `style.mo`'s `StyledTree`; `layout` produces the box list; `paint`
/// produces the display list.
///
/// `style` takes `List Sheet` -- `motes/css`'s PARSED value model -- not the
/// `List Stylesheet` (bytes) S0's signature names. That is the one place this seam
/// departs from the plan's prose, and it is deliberate: a stage is a pure function of
/// its inputs, and parsing is not something a pure stage can do. `Stylesheet` carries
/// source TEXT; converting it to a `Sheet` is a caller's job (`sheets_of` below), which
/// keeps the `Result` of a parse failure where a caller can see it instead of hiding it
/// behind a stage that would have to invent an empty sheet.
///
/// `layout` and `paint` read the `StyledTree`, which is what S0's pipeline says: they
/// were `Document -> ...` in M0 only because there was nothing styled to read.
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
    /// A document plus the parsed sheets, to the styled tree.
    style : List Sheet -> Document -> StyledTree,
    /// A styled tree plus the viewport, to the placed boxes AND text runs.
    ///
    /// `Placed`, not `List Box`: M5 needs the glyph positions, and only the arrange fold knows
    /// where a line broke. `layout_block` is the boxes-only projection (`(layout_placed t vp).boxes`),
    /// so a caller that only wants geometry still names one thing.
    layout : StyledTree -> Viewport -> Placed,
    /// A styled tree plus the placed boxes/runs, to the display list.
    paint : StyledTree -> Placed -> List Command,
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
    { parse := fn (_source : String) => Document.empty,
        style := fn (_sheets : List Sheet) (_d : Document) => StyledTree.of List.empty,
        layout := fn (_t : StyledTree) (_vp : Viewport) => Placed.empty,
        paint := fn (_t : StyledTree) (_placed : Placed) => List.empty }

/// Run one stage's `parse`.
pub def Stage.parse (s : Stage) (source : String) : Document :=
    s.parse source

/// Run one stage's `style`.
pub def Stage.style (s : Stage) (sheets : List Sheet) (d : Document) : StyledTree :=
    s.style sheets d

/// Run one stage's `layout`.
pub def Stage.layout (s : Stage) (t : StyledTree) (vp : Viewport) : Placed :=
    s.layout t vp

/// Run one stage's `paint`.
pub def Stage.paint (s : Stage) (t : StyledTree) (placed : Placed) : List Command :=
    s.paint t placed

/// Parse each `Stylesheet`'s text into a `Sheet`, dropping any that fails.
///
/// The bridge between S0's `List Stylesheet` (bytes plus ordering metadata) and what a
/// pure stage can take (`List Sheet`). Dropping a bad sheet is the honest reference
/// behaviour where there is no caller to hand an error to; an embedder that cares calls
/// `Css.parse` itself first, which is why the `Result` stays visible at this seam rather
/// than being swallowed inside a stage.
///
/// `Css.parse` per sheet, in input order -- the order the cascade's cross-sheet tiebreak
/// reads.
#[terminating]
pub def sheets_of (sheets : List Stylesheet) : List Sheet :=
    match sheets {
        List.empty => List.empty,
        List.cons s rest => cons_if_parsed s (sheets_of rest),
    }

/// `sheet`'s parse, consed onto `rest` when it succeeded.
def cons_if_parsed (s : Stylesheet) (rest : List Sheet) : List Sheet :=
    match Css.parse (Stylesheet.text s) {
        Result.ok sheet => List.cons sheet rest,
        Result.err _ => rest,
    }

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
pub def Stage.frame (s : Stage) (doc : Document) (sheets : List Sheet) (vp : Viewport) : EngineFrame :=
    let styled := s.style sheets doc in
    let placed : Placed := s.layout styled vp in
    let cmds : List Command := s.paint styled placed in
    EngineFrame.of placed.boxes cmds

/// The real pipeline over a parsed document, keeping the text runs.
///
/// `Stage.frame` answers an `EngineFrame`, whose `layout` field is `List Box` -- the frame is
/// M0's declared shape and stays it. A caller that wants the runs (M5's demo, or an embedder
/// handing them to a rasteriser) uses this: same two stages, `Placed` intact.
pub def frame_placed (s : Stage) (doc : Document) (sheets : List Sheet) (vp : Viewport) : Placed :=
    s.layout (s.style sheets doc) vp

/// The real stage set: the cascade for style, block/inline flow for layout, and no paint
/// yet (M5).
///
/// `parse` is the IDENTITY stage, not `Reference.parse`, and that is a module-layering
/// requirement rather than a stylistic choice: `reference.mo` imports `lib::stage` (it
/// assembles `Reference.stage`), so `stage.mo` importing `lib::reference` is a CYCLE
/// (`understory.stage -> understory.reference`). The identity parse is two lines, so it is
/// duplicated here rather than inverted; the two must stay equal, which
/// `Stage.identity`'s and `Reference.parse`'s doc comments both state.
///
/// M1's HTML parser is not written, so this is "everything M2 and M3 built, wired" rather
/// than a finished engine. It exists so a caller has one value to name, and so the
/// difference between it and `Reference.stage` is measurable.
pub def Stage.real : Stage :=
    Stage.of identity_parse style_document layout_placed paint_placed

/// The real pipeline, run from HTML SOURCE: M1 through M5 in one call.
///
/// The one entry point that starts at bytes: `Markup.parse` (which can fail, so the answer is a
/// `Result`), then the real stages. `Stage.frame` still takes an already-parsed `Document` for
/// the embedder that parses once and frames many times; this is the convenience a demo and a
/// test want.
pub def frame_source (source : String) (sheets : List Sheet) (vp : Viewport)
    : Result Markup.ParseError EngineFrame :=
    match Markup.parse source 0i64 {
        Result.err e => Result.err e,
        Result.ok doc => Result.ok (Stage.frame Stage.real doc sheets vp),
    }

/// The identity parse: the empty document, for any source.
///
/// `Reference.parse`, and it stays the identity even now that M1 has landed: a caller that wants
/// real markup asks `Markup.parse` directly (which answers a `Result`, because a real parse can
/// fail) and hands the document to a frame. `Stage.parse` stays total so that the pipeline shape
/// `String -> Document -> ...` is unchanged, and `Document.empty` is the identity the layout walk
/// needs.
pub def identity_parse (_source : String) : Document :=
    Document.empty

/// The REAL parse, for a caller that wants one: HTML in, a document or a diagnostic out.
///
/// Deliberately not reachable through `Stage.parse`. A `Stage`'s parse field is `String -> Document`
/// -- total, because a frame is a pure function of a document and a stage should not be able to
/// fail silently inside the seam. A real parse CAN fail, and a failure the caller can report is the
/// honest shape, so it is its own entry point: `Markup.parse` and `frame_real`.
pub def real_parse (source : String) : Result Markup.ParseError Document :=
    Markup.parse source 0i64

/// Run the real pipeline over a parsed document.
pub def frame_real (doc : Document) (sheets : List Sheet) (vp : Viewport) : EngineFrame :=
    Stage.frame Stage.real doc sheets vp

/// `frame` against the identity pipeline: the M0 gate's subject.
///
/// The all-reference engine, which S7 requires to pass the same suite as a real one.
pub def frame_identity (doc : Document) (sheets : List Sheet) (vp : Viewport) : EngineFrame :=
    Stage.frame Stage.identity doc sheets vp

/// Assemble a `Stage` from its four fields.
///
/// Takes them explicitly rather than being derived from `Stage.identity` so that a
/// test can vary exactly one.
pub def Stage.of
    (parse : String -> Document)
    (style : List Sheet -> Document -> StyledTree)
    (layout : StyledTree -> Viewport -> Placed)
    (paint : StyledTree -> Placed -> List Command) : Stage :=
    { parse := parse, style := style, layout := layout, paint := paint }

/// Replace only the `paint` stage. S7's composition gate: "replacing `paint` with
/// the identity stage type-checks and passes the layout tests".
pub def Stage.with_paint (s : Stage) (paint : StyledTree -> Placed -> List Command) : Stage :=
    Stage.of s.parse s.style s.layout paint

/// Replace only the `layout` stage.
pub def Stage.with_layout (s : Stage) (layout : StyledTree -> Viewport -> Placed) : Stage :=
    Stage.of s.parse s.style layout s.paint

/// Replace only the `style` stage.
pub def Stage.with_style (s : Stage) (style : List Sheet -> Document -> StyledTree) : Stage :=
    Stage.of s.parse style s.layout s.paint

/// Replace only the `parse` stage.
pub def Stage.with_parse (s : Stage) (parse : String -> Document) : Stage :=
    Stage.of parse s.style s.layout s.paint

/// Run a page's script over `d`, then frame the result.
///
/// This is the WHOLE POINT of the DOM-op boundary (`plans/library-ideas/javascript-engine.md`
/// S7.1): script and frame are two pure functions composed in the ordinary way, so S0's "a
/// frame is a pure function of (Document, List Stylesheet, Viewport)" is still true with
/// scripting on. A script cannot reach the frame any other way -- it declares ops, and
/// `script.mo` applies them to the document BEFORE the pipeline sees it.
///
/// A script that fails yields the frame for the UNCHANGED document instead of a bare
/// failure: a browser renders the page even when its script is broken. `script_error` is the
/// separate question "did the script work", so a caller that wants the failure to be fatal
/// asks it and a caller that only wants pixels ignores it -- rather than every caller being
/// forced to destructure a `Result` to get a frame.
///
/// `fuel` is the script's step budget. A parameter rather than a constant because it is a
/// POLICY question (a trusted embedder may want more than a page gets), and because a caller
/// that wants "the page as it would render with scripting off" can pass `0i64`.
pub def frame_scripted (d : Document) (sheets : List Sheet) (vp : Viewport) (source : String)
    (fuel : I64) : EngineFrame :=
    frame_of_script (run_script source fuel d) sheets vp

/// The frame half of `frame_scripted`, given the script's answer.
def frame_of_script (ran : Result ScriptError Document) (sheets : List Sheet) (vp : Viewport)
    : EngineFrame :=
    match ran {
        Result.err e => Stage.frame Stage.real Document.empty sheets vp,
        Result.ok scripted => Stage.frame Stage.real scripted sheets vp,
    }

/// Did `source` run cleanly over `d`? The companion question to `frame_scripted`, which
/// deliberately answers only "what would I draw".
pub def script_error (d : Document) (source : String) (fuel : I64) : Option ScriptError :=
    error_of (run_script source fuel d)

def error_of (ran : Result ScriptError Document) : Option ScriptError :=
    match ran {
        Result.err e => Option.some e,
        Result.ok _document => Option.none,
    }
