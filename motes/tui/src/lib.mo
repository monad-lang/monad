// The tui mote's library root -- bare `use tui` resolves here.
//
// Six modules, in the order a frame moves through them: `types` (the
// value types -- a `Rect`, a styled `Cell`, a `Screen` of cells, and the
// input events -- with their derived `BEq`/`Lens` instances), `core` (the
// functions over those types: style helpers, screen accessors, `Screen`'s
// hand-rolled `BEq`), `layout` (splitting a `Rect` by `LayoutSize`),
// `widget` (the widget tree and its smart constructors), `render`
// (tree -> `Screen` -> `CellDelta`s -> one ANSI string) and `terminal`
// (the one terminal-control native plus the ANSI escape builders).
//
// One type group per module, which is the rule `build/src/lib.mo` set. The
// functions are reached by naming the module (`use tui::render {render}`);
// this file's job is to make `use tui` resolve. No `{*}` globs: a glob here
// would pull six namespaces into every importer's scope.

pub use lib::core {Screen, style_default, empty_screen, mk_rect, mk_cell,
    mk_cell_with_style, screen_get_cell, screen_set_cell, screen_write_text, mk_text_segment}
pub use lib::types {Rect, TextStyle, TextSegment, Cell, LayoutSize, MouseButton, Key,
    MouseEvent, Event, CellDelta}
pub use lib::core {style_default, mk_text_segment}
pub use lib::layout {}
pub use lib::terminal {}
pub use lib::input {Input.decode, Input.pending_escape, Input.produce, InputReader, input_reader}
pub use lib::frp {EventStream, Signal}
pub use lib::tui {Cmd, App, run_app}
pub use lib::component {Subs}
pub use lib::tuit {Cooked, Raw, Closed, Term, TuiT}
pub use lib::widgets::input {InputState, input_state, handle_input_key}
pub use lib::widgets::list {ListState, list_state, handle_list_key}
pub use lib::widgets::table {
    ColumnAlign, ColumnSpec, TableRow, TableState, table_state, handle_table_key}
pub use lib::widgets::statusbar {Hint, StatusBar, status_bar, status_bar_idle}
pub use lib::widgets::picker {PickerModel, PickerStep}
pub use lib::widgets::dialog {DialogModel, DialogOption, DialogStep}
pub use lib::widget {BorderStyle, LeafWidget, SizedWidget, DecoratorKind, Widget, text_input, list, table}
pub use lib::render {BorderChars}
