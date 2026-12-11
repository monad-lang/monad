// Terminal UI Library - Status bar (left status, right key hints)
//
// One row of chrome: what just happened on the left, what can be pressed on
// the right. `mon`'s "3 processes signalled" and its `q quit  /  k kill ...`
// hint line are both this widget.
//
// TWO MODULES, NOT ONE, and the split is the point. `StatusBar` is the *data*
// (text, hints, and the width they are laid out in) and `bar` in widget.mo is
// the *widget*. The data half is pure and testable without a terminal; the
// widget half is a composition of `label`/`spacer`/`row`, so it needs no new
// `LeafWidget` arm -- unlike `Table`, whose cells carry per-cell styles and so
// cannot be expressed by the existing leaves.
//
// The right-hand hints are DROPPED, left-aligned text TRUNCATED, when the row
// is too narrow. Priority is deliberate: a hint the user cannot see is
// recoverable (they can widen the window or press `?`), while a truncated
// error message is not, so the status half wins the space.

use lib::types {LayoutSize}
use lib::widget {Widget, label, spacer, sized}

/// One key hint: the key and what it does.
pub struct Hint {
    key : String,
    what : String
}

/// `Copy`, because `Hint.text` reads both fields of one binding. The affine
/// walk gives a `let`-bound struct an unresolved type only inside a `match`
/// pattern, so an annotated binder plus this instance is what licenses the
/// second read -- the same reasoning as `system::text`'s `Field`.
pub instance Copy Hint {
    def copy (h : Hint) : Pair Hint Hint := Pair.pair h h
}

/// `Copy`: the bar is an immutable record and both halves of `view` read it.
pub instance Copy StatusBar {
    def copy (b : StatusBar) : Pair StatusBar StatusBar := Pair.pair b b
}

/// The status bar's content.
///
/// `status` is `Option String` rather than `String` because "nothing to say"
/// and "say the empty string" render differently: the first falls back to idle
/// chrome (the hints alone), the second would leave a blank left half with no
/// indication that the app is alive.
pub struct StatusBar {
    status : Option String,
    hints : List Hint
}

/// A bar showing `status` on the left and `hints` on the right.
pub def status_bar (status : Option String) (hints : List Hint) : StatusBar :=
    let b : StatusBar := { status := status, hints := hints } in
    b

/// A bar with no status, only hints -- the idle state.
pub def status_bar_idle (hints : List Hint) : StatusBar :=
    let b : StatusBar := { status := Option.none, hints := hints } in
    b

/// Replace the status, keeping the hints.
pub def StatusBar.with_status (b : StatusBar) (s : Option String) : StatusBar :=
    { b with status := s }

/// Drop the status, keeping the hints: what a keypress does once it has been
/// acted on, so a stale message does not outlive the key that produced it.
pub def StatusBar.clear (b : StatusBar) : StatusBar :=
    { b with status := Option.none }

/// `k:what` for one hint. The colon form is what `htop`, `less` and `vim` all
/// use, and it needs no glyph, so it survives a non-UTF-8 locale.
pub def Hint.text (h : Hint) : String :=
    // Bound first: two field reads off one affine `let` binding need the
    // declared type in hand, which the annotation supplies.
    let hh : Hint := h in
    String.concat hh.key (String.concat ":" hh.what)

/// All the hints joined by two spaces, in the order given. Two spaces rather
/// than one because one reads as a single run-on word at 80 columns.
pub def StatusBar.hints_text (b : StatusBar) : String :=
    join_hints b.hints

#[terminating]
def join_hints (hs : List Hint) : String :=
    match hs {
        List.empty => "",
        List.cons h rest =>
            let head : String := Hint.text h in
            match rest {
                List.empty => head,
                List.cons _ _ => String.concat head (String.concat "  " (join_hints rest))
            }
    }

/// The left half's text: the status, or "" when idle.
pub def StatusBar.status_text (b : StatusBar) : String :=
    match b.status {
        Option.none => "",
        Option.some s => s
    }

/// The bar as one row: the status, a flexible gap, then the hints.
///
/// The gap is `LayoutSize.fill 1` so the hints are pushed to the right edge
/// however wide the terminal is. With an empty status the row is just the
/// spacer and the hints, which right-aligns them -- the same shape either way.
pub def StatusBar.view (b : StatusBar) : Widget :=
    // The two halves are read once each into locals: `status_text` and
    // `hints_text` both take the bar by value, and two calls would be two uses
    // of one affine binder.
    let left : String := StatusBar.status_text b in
    let right : String := StatusBar.hints_text b in
    Widget.row [
        sized (LayoutSize.min 0) (label left),
        sized (LayoutSize.fill 1) (spacer 0),
        sized (LayoutSize.min 0) (label right)
    ]

/// The bar for a caller that has no hints to offer yet: status only.
pub def StatusBar.view_status_only (b : StatusBar) : Widget :=
    Widget.row [
        sized (LayoutSize.min 0) (label (StatusBar.status_text b)),
        sized (LayoutSize.fill 1) (spacer 0)
    ]
