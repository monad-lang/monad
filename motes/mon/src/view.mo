/// `mon`'s render step: a pure `Model -> Widget`.
///
/// The screen is three rows of chrome and a table: a title, the process table,
/// and the status bar. Every piece is composed from widgets that live in
/// `motes/tui` -- the table and the status bar were Phase 1 deliverables
/// there, and writing either here would put a shared widget inside one app.
///
/// The view is pure and takes no `IO`, so a test can call it at a fixed size
/// and assert on the text.

use tui::types {LayoutSize, TextStyle}
use tui::core {style_default}
use tui::widget {
    Widget, SizedWidget, BorderStyle, border_titled, label, spacer, table,
}
use tui::widgets::table {ColumnSpec}
use tui::widgets::statusbar {Hint, StatusBar, status_bar}
use lib::model {Model, Panel, columns}

/// The columns come from the model, which builds the table state with them --
/// see `Model.columns` for why the definition lives there. Re-exported so a
/// caller of the view still has one name to reach for.
pub def view_columns : List ColumnSpec := columns

/// The key hints on the right of the status bar, shortest form that still
/// says what the key does. The plan's `KeyHints` widget is this list.
def hints : List Hint := [
    hint "q" "quit",
    hint "c/m/p/n/t" "sort",
    hint "I" "invert",
    hint "up/dn" "move"
]

def hint (k : String) (what : String) : Hint :=
    let h : Hint := { key := k, what := what } in
    h

/// The whole screen.
pub def Model.view (m : Model) : Widget :=
    Widget.column [
        sized (LayoutSize.fixed 1) (View.title m),
        sized (LayoutSize.fill 1) (View.body m),
        sized (LayoutSize.fixed 1) (View.status m)
    ]

def sized (s : LayoutSize) (w : Widget) : SizedWidget :=
    let sw : SizedWidget := { size := s, widget := w } in
    sw

def View.title (m : Model) : Widget :=
    label (String.concat "mon  " (String.concat (sample_count m) " samples"))

def sample_count (m : Model) : String :=
    I64.to_string m.samples

/// The process table, titled with what it is showing.
///
/// Before the first sample there are no rows, and a table with a header and no
/// body is a truthful picture of "nothing read yet" -- better than a
/// placeholder string, because it shows the user the columns they will get.
def View.body (m : Model) : Widget :=
    titled (panel_title m.focus) (table m.table)

/// The panel title, with the sort column spelled out so the user can see what
/// `<`/`>`/`I` are doing.
def panel_title (p : Panel) : String :=
    match p {
        Panel.cpu => "cpu",
        Panel.mem => "mem",
        Panel.net => "net",
        Panel.procs => "procs -- by pid"
    }

/// A label wrapped in a titled border. `border_titled` wants the style, the
/// border kind and the title, then the child -- all four explicit rather than
/// defaulted, because the ambient style is what the border inherits.
def titled (title : String) (body : Widget) : Widget :=
    let style : TextStyle := style_default in
    border_titled style BorderStyle.plain title body

/// The bottom row: the last sampler error, or the key hints when there is
/// none.
///
/// `StatusBar.view` puts the status on the left and the hints on the right, so
/// an error and the keys that might fix it never compete for the same cells.
def View.status (m : Model) : Widget :=
    StatusBar.view (status_bar m.status hints)
