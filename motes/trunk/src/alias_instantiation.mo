// Regression for Canopy Phase 0's third type parameter: a `trunk.Command` core
// instantiated at TWO different host payloads, each hidden behind the
// two-parameter `def` alias a consumer writes.
//
// This is a `monad check` fixture rather than a `#[test]` file on purpose. The
// construct is type-level, and the Rust bootstrap host's IR lowering does not
// resolve an applied `def` alias used as a *type* (`lower ...:
// UnknownInductive("BrowserCommand")` at `test` time) even though its checker
// accepts it — the aliasing gap is `core_unify`'s, fixed for conversion; the
// lowering half is a separate, still-open item. `monad check motes/trunk` and
// the self-hosted `monad test motes/trunk` are the gates here.
//
// What must hold:
//
//   1. one core, two `X`s, no cross-mote type-name collision;
//   2. construction through the alias;
//   3. `match` through the alias, with an unannotated binder;
//   4. a constrained `[Monad N]` fold whose parameter is the aliased type;
//   5. the alias reduces in BOTH directions (`Command.none` is NOT an
//      extension), so the match is dispatching on the shared constructor set
//      rather than falling through to a wildcard.

use lib::command {Command}

// The two payload vocabularies. Oak's is `focus`/`ws_send`/`sound`/`media`;
// Canopy's is window-shaped. Only two constructors each stand in here.
type BrowserCmd {
    focus_selector (selector : String),
    send_socket (url : String)
}

type WindowCmd {
    request_frame,
    set_cursor_text (shape : String)
}

// What `motes/oak/src/command.mo` declares.
pub def BrowserCommand (E : Type) (Msg : Type) : Type := Command E Msg BrowserCmd

// What `motes/canopy/src/command.mo` declares.
pub def WindowCommand (E : Type) (Msg : Type) : Type := Command E Msg WindowCmd

pub def browser_focus : BrowserCommand Unit Unit :=
    Command.extension (BrowserCmd.focus_selector "#dialog")

pub def window_frame : WindowCommand Unit Unit :=
    Command.extension WindowCmd.request_frame

pub def browser_is_extension (c : BrowserCommand Unit Unit) : Bool :=
    match c { Command.extension _ => true, _ => false }

pub def window_is_extension (c : WindowCommand Unit Unit) : Bool :=
    match c { Command.extension _ => true, _ => false }

/// A fold constrained over an aliased command, the way a compiled runtime
/// writes one.
pub def fold_over [Monad N] {Msg : Type}
    (c : BrowserCommand Unit Msg) (done : N Bool) : N Bool :=
    match c {
        Command.extension _ => done,
        _ => done,
    }
