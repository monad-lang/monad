// Matching through a consumer's `def` TYPE ALIAS, including a `match` nested
// on a payload the alias's `extension` constructor carries.
//
// This is the shape every consumer of trunk writes: one two-parameter alias
// over the shared core, so each of its own signatures keeps reading `Command
// E Msg` while the host vocabulary rides in the third parameter.
//
//     pub def BrowserCommand (E : Type) (Msg : Type) : Type :=
//         Command E Msg BrowserCmd
//
// The nested form (`Command.extension p => match p { ... }`) is the one that
// needs the alias unfolded before a pattern binder can be typed: without it
// the inner match resolves no inductive, is captured with no match
// resolution, is skipped at lowering and fails at eval with
// `unresolved global`. Both hosts must run these.

use lib::command {Command}

/// One host's own command vocabulary, as a consumer declares it.
type ProbeCmd {
    focus (selector : String),
    send (url : String)
}

/// What `motes/oak/src/command.mo` declares for Oak's browser commands.
pub def ProbeCommand (E : Type) (Msg : Type) : Type := Command E Msg ProbeCmd

/// A command spelled through the alias rather than the underlying type.
pub def probe_focus : ProbeCommand Unit Unit :=
    Command.extension (ProbeCmd.focus "#dialog")

/// A CORE constructor reached through the alias: proves the alias reduces in
/// both directions, so the match below dispatches on the shared constructor
/// set rather than falling through to a wildcard.
pub def probe_nothing : ProbeCommand Unit Unit := Command.none

/// `match` through the alias, with an unannotated binder.
pub def probe_is_extension (c : ProbeCommand Unit Unit) : Bool :=
    match c { Command.extension _ => true, _ => false }

/// The nested form: a second `match` on the payload the outer case bound.
pub def probe_selector (c : ProbeCommand Unit Unit) : String :=
    match c {
        Command.extension p =>
            match p {
                ProbeCmd.focus selector => selector,
                ProbeCmd.send url => url,
            },
        _ => "",
    }

/// A fold constrained over the aliased command, the way a compiled runtime
/// writes one.
#[test]
def test_extension_is_reachable_through_the_alias : Bool :=
    probe_is_extension probe_focus
    && Bool.not (probe_is_extension probe_nothing)

#[test]
def test_nested_match_on_an_aliased_payload : Bool :=
    String.beq (probe_selector probe_focus) "#dialog"
    && String.beq (probe_selector (Command.extension (ProbeCmd.send "/ws"))) "/ws"
    && String.beq (probe_selector probe_nothing) ""

#[test]
def test_alias_reduces_for_a_core_constructor : Bool :=
    let c : Command Unit Unit ProbeCmd := probe_nothing in
    match c { Command.none => true, _ => false }
