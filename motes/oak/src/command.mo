/// Oak's browser-command vocabulary, layered on `trunk`'s host-agnostic core.
///
/// `trunk::Command E Msg X` carries the constructors every host must honour
/// (`none`, `quit`, `dispatch`, `perform`, `after`, `after_render`, `batch`)
/// plus one inert `extension` whose payload is the HOST's own vocabulary.
/// Oak's is `OakCmd`: the four commands that need a browser -- `focus`,
/// `ws_send`, `sound`, `media`. They were `Command` constructors before the
/// extraction, so `OakCmd`'s payloads are unchanged; what moved is the layer
/// around them.
///
/// ## Why the alias is spelled `OakCommand`, not `Command`
///
/// Every Oak signature should keep reading `Command E Msg`, so the obvious
/// move is to re-declare the two-parameter alias under that name here:
///
///     pub def Command (E : Type) (Msg : Type) : Type := Command E Msg OakCmd
///
/// It cannot be done, and the reason is worth recording because it is not
/// obvious from any error message. Two independent obstacles, both measured
/// on the self-hosted checker (2026-11-27):
///
///   1. The alias's own BODY cannot name the core `Command`. A local
///      declaration shadows the imported one, so `Command E Msg OakCmd`
///      self-references ("Termination check failed for 'Command' ... not
///      structural subterms"), and the two escape hatches both fail:
///      `trunk::Command E Msg OakCmd` is an unresolved qualified TERM
///      reference (`unknown variable`), and a brace-item rename
///      (`use trunk::command {Command as Core}`) does not register `Core`
///      as a declaration at all (`unknown variable 'Core'`).
///
///   2. Even when the body is reached through a differently-named second
///      module, a local `def Command : Type` alias in the CONSUMING module
///      makes the checker loop without bound as soon as a BARE polymorphic
///      constructor is checked against it -- `is_ext Command.none` where
///      `is_ext : Command Unit Unit -> Bool` exhausts memory (or segfaults)
///      instead of type checking. Binding the value to a local first
///      (`def c : Command Unit Unit := Command.none`) is fine, but that is
///      not a rule 87 existing call sites can be asked to follow.
///
/// So the alias keeps a DISTINCT name. Where each spelling applies:
///
///   * An ANNOTATION (`def f (c : OakCommand E Msg)`, a `let` binder, a
///     `def`'s declared return) may use `OakCommand`: unifying the alias
///     against the spelled-out type works in both directions, and a binder
///     typed through it carries `OakCmd` for a nested
///     `match c { Command.extension p => match p { ... } }` to dispatch on
///     (see `trunk/src/tests/alias_match_tests.mo`, which exercises exactly
///     this shape on both hosts).
///
///   * A BODY that CONSTRUCTS one spells the type out (`Command E Msg
///     OakCmd`). The self-hosted checker's elaboration stage does not reduce
///     the alias on a returned value -- `type mismatch: expected (OakCommand
///     E Msg), found (Command E Msg OakCmd)` -- so the helpers below declare
///     the three-parameter form even though a caller may annotate with
///     either.
///
///   * A `match` on a value whose type is `OakCommand` needs the field types
///     spelled out too (see `app.mo`'s accessors): the checker finds the
///     inductive through the alias but leaves its field types abstract.
use trunk::command {Command, Command.extension}
use web_event::rtc {RtcSdp, RtcIce, RtcData}
use web_event::sound {MediaCmd, SoundFx, Wave}
use web_event::websocket {WsData}

/// What only a browser can do. Each of these was a `Command` constructor
/// before `trunk` existed; they are pure data, so an `update` returning one
/// stays pure and testable without a DOM.
pub type OakCmd {
    /// Move focus after the next patch.
    focus (selector : String),
    /// Send a message on the WebSocket a `Subscription.websocket` opened for
    /// `url`. The runtime drops it when no subscription owns that url.
    ws_send (url : String) (data : WsData),
    /// Play one short sound. The browser runtime plays it, and resumes a
    /// suspended `AudioContext` on the first user gesture.
    sound (fx : SoundFx),
    /// Drive an `<audio>`/`<video>` element the view mounted: play, pause,
    /// seek, volume, mute, loop. Addressed by selector, so a re-render cannot
    /// leave a stale handle behind.
    media (cmd : MediaCmd),
    /// Hand the browser a description the OTHER peer sent, on the peer a
    /// `Subscription.rtc` opened under `key`. This is the answering half of
    /// signalling: the offer arrives as `RtcEvent.local_description` and
    /// goes out over some transport, and the reply comes back through here.
    ///
    /// The field is `desc`, not `sdp`: `RtcSdp`'s own constructor is named
    /// `sdp`, and a field of that name shadows it in every match over this
    /// type (the checker then reports a confusing "ambiguous constructor
    /// `none`" at the match head).
    rtc_set_remote (key : String) (desc : RtcSdp),
    /// Add one ICE candidate learned from the other peer.
    rtc_add_ice (key : String) (ice : RtcIce),
    /// Open a data channel called `label` on the peer `key` owns. The
    /// channel is usable once `RtcEvent.channel_state` reports it ready.
    /// It is ordered; `max_retransmits` is -1 for reliable, `>= 0` for a
    /// partially reliable channel.
    rtc_open_channel (key : String) (label : String) (max_retransmits : I64),
    /// Send `data` on the channel called `label` on the peer `key` owns.
    /// (Adding a local camera or screen stream is NOT a command: a
    /// `MediaStream` is a web_wasm handle and this layer must not depend on
    /// web_wasm. Call `Rtc.add_stream` from an `after_render`/`perform`
    /// effect, before the offer.)
    rtc_send (key : String) (label : String) (data : RtcData)
}

/// Oak's `Command`: the shared core with the payload fixed to `OakCmd`.
///
/// This is the type every Oak signature should name, and the one that makes
/// a nested `match` on an `extension` payload resolve. See this module's
/// header for why it is not called `Command`.
pub def OakCommand (E : Type) (Msg : Type) : Type := Command E Msg OakCmd

// ═══ Browser command helpers ═══
//
// `Command.focus "#dialog"` is the call site an app writes; the general form
// is `Command.extension (OakCmd.focus "#dialog")`. These are pure
// constructors, so an `update` that returns one stays pure and testable on
// any target.

/// Ask the runtime to move focus after the next patch.
pub def Command.focus {E : Type} {Msg : Type} (selector : String) : Command E Msg OakCmd :=
    Command.extension (OakCmd.focus selector)

/// Send `data` on the socket `Subscription.websocket` opened for `url`.
pub def Command.ws_send {E : Type} {Msg : Type} (url : String) (data : WsData) : Command E Msg OakCmd :=
    Command.extension (OakCmd.ws_send url data)

/// A note: `Command.beep Wave.sine 880.0 0.3 120i64`.
pub def Command.beep {E : Type} {Msg : Type} (wave : Wave) (freq : F64) (gain : F64)
    (duration_ms : I64) : Command E Msg OakCmd :=
    Command.extension (OakCmd.sound (SoundFx.beep wave freq gain duration_ms))

/// A percussive hit: a noise burst, optionally lowpassed.
pub def Command.hit {E : Type} {Msg : Type} (gain : F64) (duration_ms : I64)
    (lowpass_hz : F64) : Command E Msg OakCmd :=
    Command.extension (OakCmd.sound (SoundFx.hit gain duration_ms lowpass_hz))

/// A sound decoded from `url` and played once ready.
pub def Command.play_file {E : Type} {Msg : Type} (url : String) (gain : F64)
    : Command E Msg OakCmd :=
    Command.extension (OakCmd.sound (SoundFx.file url gain))

/// Stop every sound this app started.
pub def Command.silence {E : Type} {Msg : Type} : Command E Msg OakCmd :=
    Command.extension (OakCmd.sound SoundFx.silence)

/// One `<audio>`/`<video>` transport action, by selector.
pub def Command.media_cmd {E : Type} {Msg : Type} (cmd : MediaCmd) : Command E Msg OakCmd :=
    Command.extension (OakCmd.media cmd)

// ═══ WebRTC command helpers ═══
//
// Signalling is the app's job, so these are the four writes an `update`
// performs on a peer the runtime owns. Same shape as the browser commands
// above: pure data, so an `update` returning one stays pure.

/// Hand back a description the other peer sent, on peer `key`.
pub def Command.rtc_set_remote {E : Type} {Msg : Type} (key : String) (desc : RtcSdp)
    : Command E Msg OakCmd :=
    Command.extension (OakCmd.rtc_set_remote key desc)

/// Add one ICE candidate learned from the other peer.
pub def Command.rtc_add_ice {E : Type} {Msg : Type} (key : String) (ice : RtcIce)
    : Command E Msg OakCmd :=
    Command.extension (OakCmd.rtc_add_ice key ice)

/// Open a data channel `label` on peer `key` (-1 = reliable).
pub def Command.rtc_open_channel {E : Type} {Msg : Type} (key : String) (label : String)
    (max_retransmits : I64) : Command E Msg OakCmd :=
    Command.extension (OakCmd.rtc_open_channel key label max_retransmits)

/// Send `data` on the channel `label` of peer `key`.
pub def Command.rtc_send {E : Type} {Msg : Type} (key : String) (label : String)
    (data : RtcData) : Command E Msg OakCmd :=
    Command.extension (OakCmd.rtc_send key label data)
