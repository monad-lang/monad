// The abstract model/update/view layer: pure data plus a fold, with no
// runtime attached. A server or wasm host supplies a `Host N E Msg` that
// interprets effects and decides how to render `Program.view`; this module
// never assumes either.
//
// The core itself lives in `motes/trunk`: `Command`, `Host`, `Program` and
// the whole batch fold were moved there verbatim so Canopy (and later tui)
// can instantiate one Elm loop. What stays here is Oak's own typing of it:
// the view is `Oak.Node Msg`, the subscription is `oak::events.Subscription`,
// and the host-owned command payload is `OakCmd`. Every def below is a
// one-line wrapper that pins those, so Oak call sites keep reading
// `Program.app`, `Program.with_subs`, `Program.run_batch` and friends with
// no `View`/`Sub`/`X` argument in sight.
//
// `OakCommand E Msg` is the command type Oak's signatures name; `OakCmd` is
// the browser vocabulary riding in its `extension` payload. See
// `src/command.mo` for both, including why the alias is not called
// `Command`.

use trunk::command {Command}
use trunk::host {Host}
use trunk::program {Program, Program.program}
use lib::command {OakCmd, OakCommand}
use lib::events {Subscription}
use lib::typed {Oak.Node}

/// Oak's `Host` is the core's, re-exported under the name Oak call sites
/// already use (`use oak::app {Host}`): the host type has no view, no
/// subscription and no payload, so there is nothing for this module to pin.
pub use trunk::command {Command}
pub use trunk::host {Host}

/// Oak's `Program`: the shared core with the view, subscription and
/// host-owned payload all fixed. Named `OakProgram` because the core's own
/// `Program` (six parameters) has to stay nameable in this file.
///
/// Use it for ANNOTATIONS, not as a `match` scrutinee. The self-hosted
/// checker reduces an alias application far enough to find the inductive
/// and its constructor, but does not substitute the solved parameters into
/// that constructor's FIELD types: matching on an `OakProgram`-typed value
/// leaves `view : View` and `update : S -> Msg -> Command E Msg X`
/// abstract, and the projection fails with
/// `type mismatch: expected View, found (Oak.Node Msg)`. Spelling the six
/// parameters out (the four accessors below) substitutes correctly, and
/// unifying the alias against the spelled-out form works in both
/// directions, so a caller may still annotate with `OakProgram`.
pub def OakProgram (S : Type) (Msg : Type) (E : Type) : Type :=
    Program S Msg E (Oak.Node Msg) (Subscription Msg) OakCmd

def no_subscriptions {S : Type} {Msg : Type} (_s : S) : List (Subscription Msg) := List.empty

with Program {
    /// A program with no subscriptions (the common case).
    pub def app {S : Type} {Msg : Type} {E : Type}
        (init : S)
        (update : S -> Msg -> Pair S (Command E Msg OakCmd))
        (view : S -> Oak.Node Msg) : OakProgram S Msg E :=
        Program.program init update view no_subscriptions

    /// A program that declares global subscriptions as a function of the
    /// model (Elm's `Subscription msg`).
    pub def with_subs {S : Type} {Msg : Type} {E : Type}
        (init : S)
        (update : S -> Msg -> Pair S (Command E Msg OakCmd))
        (view : S -> Oak.Node Msg)
        (subscriptions : S -> List (Subscription Msg)) : OakProgram S Msg E :=
        Program.program init update view subscriptions

    pub def init {S : Type} {Msg : Type} {E : Type}
        (a : Program S Msg E (Oak.Node Msg) (Subscription Msg) OakCmd) : S :=
        match a { Program.program s _ _ _ => s }

    pub def view {S : Type} {Msg : Type} {E : Type}
        (a : Program S Msg E (Oak.Node Msg) (Subscription Msg) OakCmd) (s : S) : Oak.Node Msg :=
        match a { Program.program _ _ v _ => v s }

    /// The pure `update` projection.
    pub def step {S : Type} {Msg : Type} {E : Type}
        (a : Program S Msg E (Oak.Node Msg) (Subscription Msg) OakCmd) (s : S) (msg : Msg)
        : Pair S (Command E Msg OakCmd) :=
        match a { Program.program _ update _ _ => update s msg }

    /// The pure subscription request for a model.
    pub def subscriptions {S : Type} {Msg : Type} {E : Type}
        (a : Program S Msg E (Oak.Node Msg) (Subscription Msg) OakCmd)
        : S -> List (Subscription Msg) :=
        match a { Program.program _ _ _ subs => subs }
}

/// Fold a batch to quiescence: run it, then drain the messages its
/// `dispatch` commands queued as subsequent batches. Returns the final
/// model and whether `quit` was requested. An update that always
/// dispatches does not terminate; the host owns progress.
///
/// Unprefixed on purpose. The shared fold is `trunk`'s
/// `Program.run_batch`, and a local def carrying that same dotted name
/// would shadow it -- the body would then be a recursive call, which the
/// termination checker rejects (and which `def Command ... : Type`-style
/// shadowing turns into an unbounded loop elsewhere in the checker). A
/// name of its own forwards cleanly, and `lib.mo` decides how it is
/// spelled at the call site.
pub def run_batch [Monad N] {S : Type} {Msg : Type} {E : Type}
    (a : Program S Msg E (Oak.Node Msg) (Subscription Msg) OakCmd)
    (h : Host N E Msg) (s : S) (msgs : List Msg) : N (Pair S Bool) :=
    Program.run_batch a h s msgs
