/// The Elm program: a model, a pure `update`, a pure `view`, and a pure
/// subscription request. Everything here is data plus a fold; a runtime
/// supplies the `Host` that interprets effects and the shell that renders.
///
/// Moved from `motes/oak/src/app.mo` (`:64-313` there) during Canopy Phase 0.
/// The semantics are unchanged and were ported there from tui's
/// `step_batch`/`step_cmd`: `dispatch` queues a message for the next batch,
/// `perform` runs the host effect immediately and folds its optional message
/// back into the CURRENT batch, and `quit` stops the batch.
///
/// ## The two extra parameters
///
/// `V` (the view type) and `Sub` are what make this shared: Oak instantiates
/// them with `Oak.Node Msg` and `Subscription Msg`, Canopy with `Element Msg`
/// and its own. `X` is the host-owned command payload (`Command`'s third
/// parameter), carried through so an `update` can return one.
///
/// The view parameter is `V`, not `View`: the use-completeness gate judges a
/// signature's bound parameter references against the loaded world, and
/// `init::view::View` sits in every closure since `init::shared` began
/// importing `init::view`, so a `{View : Type}` parameter is reported
/// "`View` is not imported". Rename back once the gate skips bound names.
use lib::command {Command}
use lib::host {Host, Host.run_effect}

/// A program, as data. Single-constructor `type`s rather than `struct`s
/// throughout this mote: parameterized structs do not parse.
pub type Program (S : Type) (Msg : Type) (E : Type) (V : Type) (Sub : Type) (X : Type) {
    program (init : S)
        (update : S -> Msg -> Pair S (Command E Msg X))
        (view : S -> V)
        (subscriptions : S -> List Sub)
}

// ═══ Accessors ═══
//
// Unconstrained defs so a caller can project one field without carrying a
// `Monad` constraint. This is what a compiled runtime uses instead of
// instantiating the generic `run_batch` (see the note on `run_batch`).

/// A program with no subscriptions (the common case).
pub def Program.app {S : Type} {Msg : Type} {E : Type} {V : Type} {X : Type}
    (init : S)
    (update : S -> Msg -> Pair S (Command E Msg X))
    (view : S -> V) : Program S Msg E V Sub X :=
    Program.program init update view (fn (_s : S) => List.empty)

/// A program that declares subscriptions as a function of the model.
pub def Program.with_subs {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (init : S)
    (update : S -> Msg -> Pair S (Command E Msg X))
    (view : S -> V)
    (subscriptions : S -> List Sub) : Program S Msg E V Sub X :=
    Program.program init update view subscriptions

// The accessors live in a `with` block (the idiom `oak/src/app.mo` uses for
// the same four projections): it keeps `Program.` off every signature, and a
// four-binder positional match with three wildcards is exactly the shape the
// style ratchet counts.
with Program {
    pub def init {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
        (a : Program S Msg E V Sub X) : S :=
        match a { Program.program s _ _ _ => s }

    pub def view {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
        (a : Program S Msg E V Sub X) (s : S) : V :=
        match a { Program.program _ _ v _ => v s }

    /// The pure `update` projection.
    pub def step {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
        (a : Program S Msg E V Sub X) (s : S) (msg : Msg) : Pair S (Command E Msg X) :=
        match a { Program.program _ update _ _ => update s msg }

    /// The pure subscription request for a model.
    pub def subscriptions
        {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
        (a : Program S Msg E V Sub X) : S -> List Sub :=
        match a { Program.program _ _ _ subs => subs }
}

// ═══ The fold ═══
//
// A compiled dictionary call is the open Phase 0 miscompile class
// (`implementations/2026-10-18-compiled-constrained-generic-dict-call-miscompiles`),
// so a compiled runtime writes its own monomorphic loop over `Program.init`/
// `step`/`view` and `Host.run_effect` and leaves `run_batch` to interpreted
// tests. That is what `oak_wasm` does today.

/// Fold a batch to quiescence: run it, then drain the messages its `dispatch`
/// commands queued as subsequent batches. Returns the final model and whether
/// `quit` was requested. An update that always dispatches does not terminate;
/// the host owns progress.
pub def Program.run_batch [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (s : S) (msgs : List Msg) : N (Pair S Bool) :=
    run_pending a h s msgs

// A single batch returns `Pair (Pair S Bool) (List Msg)`: (final model,
// quit?) and the messages dispatched for the next batch. Each def matches
// exactly one constructor; the mutually recursive group is marked
// `#[terminating]` because the recursion is not structural on a subterm.

def queue_dispatched {S : Type} {Msg : Type} {X : Type}
    (d : Msg) (stepped : Pair (Pair S Bool) (List Msg)) : Pair (Pair S Bool) (List Msg) :=
    match stepped {
        Pair.pair inner pending => Pair.pair inner (List.cons d pending)
    }

#[terminating]
def step_msg [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (model : S) (rest : List Msg)
    (p : Pair S (Command E Msg X)) : N (Pair (Pair S Bool) (List Msg)) :=
    match p { Pair.pair model2 cmd => step_cmd a h model2 rest cmd }

#[terminating]
def step_batch [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (model : S) (msgs : List Msg)
    : N (Pair (Pair S Bool) (List Msg)) :=
    match msgs {
        List.empty => Monad.pure (Pair.pair (Pair.pair model false) List.empty),
        List.cons m rest => step_msg a h model rest (Program.step a model m)
    }

#[terminating]
def perform_step [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (model : S) (rest : List Msg)
    (mo : Option Msg) : N (Pair (Pair S Bool) (List Msg)) :=
    match mo {
        Option.some m2 => step_batch a h model (List.cons m2 rest),
        Option.none => step_batch a h model rest
    }

#[terminating]
def step_cmd [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (model : S) (rest : List Msg)
    (cmd : Command E Msg X) : N (Pair (Pair S Bool) (List Msg)) :=
    match cmd {
        Command.none => step_batch a h model rest,
        Command.quit => Monad.pure (Pair.pair (Pair.pair model true) List.empty),
        Command.dispatch d =>
            Monad.bind (step_batch a h model rest)
                (fn (stepped : Pair (Pair S Bool) (List Msg)) =>
                    Monad.pure (queue_dispatched d stepped)),
        Command.perform effect =>
            Monad.bind (Host.run_effect h effect) (perform_step a h model rest),
        // The pure fold has no scheduler and no shell: `after` and
        // `after_render` are runtime commands, inert here.
        Command.after _ms _msg => step_batch a h model rest,
        Command.after_render _effect => step_batch a h model rest,
        Command.batch cmds => step_cmds a h model rest cmds,
        // A host-owned command: only the shell can interpret it.
        Command.extension _payload => step_batch a h model rest
    }

/// Several commands, left-to-right. `perform` effects run immediately in
/// order and their optional messages fold into this batch; `dispatch`
/// messages queue for the NEXT batch; `quit` stops later commands. `after`,
/// `after_render` and `extension` are inert here (the shell implements them).
#[terminating]
def step_cmds [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (model : S) (rest : List Msg)
    (cmds : List (Command E Msg X)) : N (Pair (Pair S Bool) (List Msg)) :=
    Monad.bind (collect_cmds h cmds List.empty List.empty false)
        (fn (collected : Pair (Pair (List Msg) (List Msg)) Bool) =>
            finish_cmds a h model rest collected)

/// Runs a batch's collected effects through the model fold. The list it folds
/// is not a structural subterm of the command batch, so the termination
/// checker cannot see the measure; the recursion is bounded by the model's own
/// `quit`/settling behaviour, like the rest of the fold.
#[partial]
def finish_cmds [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (model : S) (rest : List Msg)
    (collected : Pair (Pair (List Msg) (List Msg)) Bool) : N (Pair (Pair S Bool) (List Msg)) :=
    match collected {
        Pair.pair pair quit =>
            match pair {
                Pair.pair perf disp =>
                    if quit
                    then Monad.pure (Pair.pair (Pair.pair model true) List.empty)
                    else Monad.bind (step_batch a h model (List.append (List.reverse perf) rest))
                        (fn (stepped : Pair (Pair S Bool) (List Msg)) =>
                            Monad.pure (append_dispatch disp stepped)),
            },
    }

def append_dispatch {S : Type} {Msg : Type} (disp : List Msg)
    (stepped : Pair (Pair S Bool) (List Msg)) : Pair (Pair S Bool) (List Msg) :=
    match stepped {
        Pair.pair inner pending => Pair.pair inner (List.append pending (List.reverse disp)),
    }

/// Collect a batch's effects and dispatches without running the model fold.
/// `perf`/`disp` are reverse accumulators.
#[terminating]
def collect_cmds [Monad N] {E : Type} {Msg : Type} {X : Type} (h : Host N E Msg)
    (cmds : List (Command E Msg X)) (perf : List Msg) (disp : List Msg) (quit : Bool)
    : N (Pair (Pair (List Msg) (List Msg)) Bool) :=
    match cmds {
        List.empty => Monad.pure (Pair.pair (Pair.pair perf disp) quit),
        List.cons cmd more =>
            match cmd {
                Command.none => collect_cmds h more perf disp quit,
                Command.quit => Monad.pure (Pair.pair (Pair.pair perf disp) true),
                Command.dispatch d => collect_cmds h more perf (List.cons d disp) quit,
                Command.perform effect =>
                    Monad.bind (Host.run_effect h effect)
                        (fn (mo : Option Msg) =>
                            match mo {
                                Option.some m => collect_cmds h more (List.cons m perf) disp quit,
                                Option.none => collect_cmds h more perf disp quit,
                            }),
                Command.after _ms _msg => collect_cmds h more perf disp quit,
                Command.after_render _effect => collect_cmds h more perf disp quit,
                Command.batch inner => collect_cmds h (List.append inner more) perf disp quit,
                Command.extension _payload => collect_cmds h more perf disp quit,
            },
    }

// ═══ Draining deferred dispatches ═══

#[terminating]
def run_result [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (inner : Pair S Bool) (pending : List Msg)
    : N (Pair S Bool) :=
    match inner {
        Pair.pair model quit =>
            if quit
            then Monad.pure (Pair.pair model true)
            else if List.is_empty pending
            then Monad.pure (Pair.pair model false)
            else run_pending a h model pending
    }

#[terminating]
def run_stepped [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg)
    (stepped : Pair (Pair S Bool) (List Msg)) : N (Pair S Bool) :=
    match stepped {
        Pair.pair inner pending => run_result a h inner pending
    }

#[terminating]
def run_pending [Monad N] {S : Type} {Msg : Type} {E : Type} {V : Type} {Sub : Type} {X : Type}
    (a : Program S Msg E V Sub X) (h : Host N E Msg) (model : S) (pending : List Msg)
    : N (Pair S Bool) :=
    Monad.bind (step_batch a h model pending)
        (fn (stepped : Pair (Pair S Bool) (List Msg)) => run_stepped a h stepped)
