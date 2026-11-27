/// The command set every host understands, plus one constructor carrying a
/// HOST-OWNED payload.
///
/// This is the half of the Elm core that `motes/oak/src/app.mo` used to own.
/// It has no view type, no monad and no platform dependency: a `Command` is
/// plain data an `update` returns and a runtime interprets.
///
/// ## `X`, the host-owned payload
///
/// `X` is what lets ONE core serve several hosts. Everything every host must
/// honour is a constructor here (`none`, `quit`, `dispatch`, `perform`,
/// `after`, `after_render`, `batch`); anything that only makes sense on one
/// host rides in `extension`. Oak instantiates `X := OakCmd` for its browser
/// commands (`focus`, `ws_send`, `sound`, `media`); Canopy instantiates it
/// with its own (`request_frame`, `set_cursor`, ...).
///
/// The pure fold treats `extension` as INERT and leaves the payload to the
/// shell, exactly as it already treats `after` and `after_render`. The
/// trade-off is deliberate: a command the host does not implement is
/// silently dropped rather than a type error, which is what keeps `View`,
/// `Sub` and `X` independent of each other and of the monad.
///
/// ## Why a consumer never spells `X`
///
/// `def ... : Type := ...` is Monad's type-alias form (there is no
/// `type Alias :=`), so each consumer declares one two-parameter alias over
/// this type and every one of its signatures keeps reading `Command E Msg`:
///
///     // motes/oak/src/command.mo
///     pub def Command (E : Type) (Msg : Type) : Type := trunk::Command E Msg OakCmd
///
/// That is what lets Oak re-instantiate this mote without touching a single
/// `oak_wasm` or application signature.

/// What an `update` asks the runtime to do. `E` is the host's effect type,
/// `Msg` the program's message type, `X` the host's own command vocabulary.
pub type Command (E : Type) (Msg : Type) (X : Type) {
    /// Nothing to do.
    none,
    /// Stop the program. The runtime tears the shell down.
    quit,
    /// Queue `msg` for the NEXT batch. Order is preserved; a batch that
    /// always dispatches does not terminate, so the host owns progress.
    dispatch (msg : Msg),
    /// Run `effect` NOW, through the host, and fold its optional message back
    /// into the CURRENT batch.
    perform (effect : E),
    /// A one-shot delayed message, resolved by the runtime's timer. The pure
    /// fold has no scheduler and treats it as inert.
    after (ms : I64) (msg : Msg),
    /// Run `effect` after the next render, when this batch's view exists (a
    /// canvas that was just mounted). This is how a program draws without
    /// giving up purity: the update returns the drawing as an effect. Inert
    /// in the pure fold.
    after_render (effect : E),
    /// Several commands, run left-to-right (see `Program.step_cmds`).
    batch (cmds : List (Command E Msg X)),
    /// A command only this host understands. Inert in the pure fold; the
    /// shell pattern-matches `payload` itself.
    extension (payload : X)
}
