// Ply's completion box: which rows the box lists, and which one the highlight
// names (code-editor.md's LSP completion phase).
//
// WHY THIS IS ITS OWN MODULE. The box is drawn by `view.mo` and dispatched by
// `commands.mo`, and `commands.mo` already imports `view.mo` (the pane hit
// tests). So a `view -> commands` edge for these three defs closed a CYCLE
// (`module cycle detected: ply.model` from the Rust host, 30 times over one
// `check motes/ply`). The accessors are the only thing the two modules need to
// SHARE, so they live here and both import this module instead of each other.
//
// They were in `commands.mo`, whose doc comment argued for that ("the walk lives
// beside the type it walks"). The cycle is why that argument does not decide it:
// `commands.mo` and `view.mo` both need these three, and only one direction
// between them is possible, so neither can host them.
//
// PURE, AND OVER THE SESSION. The list is `LspSession.completions` -- what the
// last answer put there -- read through `EditorState.lsp_session_of`. Nothing
// here sends, records or requests; `commands.mo` owns every side of that.

use init::shared {Shared, Shared.read_with}
use lib::model {EditorState}
use lib::lsp_client {LspSession, LspCompletion}
use lib::picker {Picker.clamp_selected}

/// The completions the session holds, or the empty list without a session.
pub def live_completions (st : EditorState) : List LspCompletion :=
    match EditorState.lsp_session_of st {
        Option.none => List.empty,
        Option.some session => LspSession.completions_of session
    }

/// The first row's index: always 0, named because "the top of the list" is the
/// decision an opening box makes and a bare literal would hide it.
pub def completion_home : I64 := 0

/// The row the highlight names, clamped into the live list.
pub def completion_selected (st : EditorState) (selected : I64) : Option LspCompletion :=
    // The row list is read twice: once for its length, once for the row. A BARE
    // ALIAS carries both reads (`view-migration-state.md` rule 3), so no
    // `Shared` handle and no `Copy (Option LspCompletion)` is needed.
    let rows := live_completions st in
    let len : I64 := List.length rows in
    completion_nth rows (Picker.clamp_selected selected len)

/// The row at `i`, or `none` past the end.
#[terminating]
pub def completion_nth (rows : List LspCompletion) (i : I64) : Option LspCompletion :=
    match rows {
        List.empty => Option.none,
        List.cons one rest =>
            if I64.beq i 0 then Option.some one else completion_nth rest (i - 1)
    }
