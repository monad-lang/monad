/// `mon`'s render step: a pure `Model -> Widget`.
///
/// Phase 0 draws a placeholder composed ONLY of the widget leaves `tui`
/// already has. That is a constraint, not a shortcut: `widget.mo`'s
/// `LeafWidget` is a closed type (`label`/`spacer`/`text_input`/`list`/
/// `blank`/`spans`), so every panel the plan describes -- Table, Canvas,
/// LineChart, Gauge, Sparkline -- is a `motes/tui` deliverable first.
/// Writing them here would put the shared widget set inside one app.
///
/// The view is pure and takes no `IO`, so a test can call it at a fixed
/// size and assert on the text.

use tui::types {LayoutSize, TextStyle}
use tui::core {style_default}
use tui::widget {Widget, SizedWidget, BorderStyle, border_titled, label}
use lib::model {Model, Panel, Snapshot}

/// The panel title: what this view is about to become.
def panel_title (p : Panel) : String :=
    match p {
        Panel.cpu => "cpu",
        Panel.mem => "mem",
        Panel.net => "net",
        Panel.procs => "procs"
    }

/// A label wrapped in a titled border, so the placeholder looks like the
/// panel that will replace it. `border_titled` wants the style, the border
/// kind and the title, then the child -- all four explicit rather than
/// defaulted, because the ambient style is what the border inherits.
def titled (title : String) (body : Widget) : Widget :=
    let style : TextStyle := style_default in
    border_titled style BorderStyle.plain title body

/// The whole screen.
///
/// `Snapshot` is matched rather than projected because it is affine and
/// this reads its one field to prove a sample arrived; the real view will
/// read many, and will destructure them the same way.
pub def Model.view (m : Model) : Widget :=
    Widget.column [
        sized (LayoutSize.fill 1) (View.title m),
        sized (LayoutSize.fill 1) (View.body m),
        sized (LayoutSize.fill 1) (View.status m)
    ]

def sized (s : LayoutSize) (w : Widget) : SizedWidget :=
    let sw : SizedWidget := { size := s, widget := w } in
    sw

def View.title (m : Model) : Widget :=
    label (String.concat "mon -- " (String.concat (tick_count m) " ticks"))

def tick_count (m : Model) : String :=
    I64.to_string m.ticks

def View.body (m : Model) : Widget :=
    titled (panel_title m.focus) (label (snapshot_line m.snapshot))

/// What the focused panel says it has.
def snapshot_line (s : Option Snapshot) : String :=
    match s {
        Option.none => "(no sample yet -- motes/system is Phase 1)",
        Option.some snap =>
            match snap {
                { taken_ns, .. } => String.concat "sampled at " (I64.to_string taken_ns)
            }
    }

def View.status (m : Model) : Widget :=
    label (status_line m.status)

def status_line (s : Option String) : String :=
    match s {
        Option.none => "q quit",
        Option.some msg => msg
    }
