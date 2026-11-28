// `canopy_web`'s pure half: the event translation, the timer queue and the
// command interpreter.
//
// None of this needs a browser. The DOM calls (`putImageData`, the fit, the
// default-action suppression) are the platform boundary and are covered by the
// wasm smoke gate; everything that can be WRONG in a way a compiler cannot catch
// -- a key that maps to the wrong event, a modifier bit in the wrong slot, a
// timer fired out of order, a command dropped -- is a pure function here, so it is
// tested here.
//
// That split is the reason `shell.mo` is mostly translation: the interesting
// decisions are in values, and the `IO` wrappers only move them.
use canopy::types {Element, Modifiers, MouseButton}
use canopy_paint {Color}
use canopy::widget {WidgetStates, WidgetStates.count}
use canopy::types {Event}
use canopy_layout {Point, Size}
use canopy_raster {ImageStore.empty}
use trunk::command {Command}
use web_event::event {WebEvent}
use lib::shell {at, button_of, modifiers_of, size_of, to_canopy}
use lib::web_loop {
    WebProgram, WebSession, WebSession.focused, WebSession.model, WebSession.pointer,
    WebSession.timers, WebSession.widgets, WebTimer, WebTimer.due_at, WebTimer.msg,
    WebTimer.seq, WebTurn, WebTurn.session, WebTurn.stop, WebTurn.fired,
    web_apply_msg, web_drop_timer, web_earliest, web_program_of, web_queue_timer,
    web_run_command, web_session_start, web_time_is_up, web_wait_ms, tick_web,
}

// ═══ Fixtures ═══

/// A browser event of `kind` with everything else at rest.
def ev (kind : String) : WebEvent :=
    let e : WebEvent := {
        kind := kind, key := "", button := 0i64, client_x := 0.0, client_y := 0.0,
        delta_x := 0.0, delta_y := 0.0, modifiers := 0i64,
        repeat := false, data := "", valid := true,
    } in e

/// The same, with a key name.
def key_ev (kind : String) (key : String) : WebEvent :=
    let e : WebEvent := {
        kind := kind, key := key, button := 0i64, client_x := 0.0, client_y := 0.0,
        delta_x := 0.0, delta_y := 0.0, modifiers := 0i64,
        repeat := false, data := "", valid := true,
    } in e

/// A `WebEvent` with explicit coordinates.
def at_ev (kind : String) (x : F64) (y : F64) (button : I64) : WebEvent :=
    let e : WebEvent := {
        kind := kind, key := "", button := button, client_x := x, client_y := y,
        delta_x := 0.0, delta_y := 0.0, modifiers := 0i64,
        repeat := false, data := "", valid := true,
    } in e

/// A `keydown` with the meta (primary) modifier held -- Cmd on a Mac, Super
/// elsewhere, and the bit `Modifiers.primary` reads.
def meta_key_ev (key : String) : WebEvent :=
    let e : WebEvent := {
        kind := "keydown", key := key, button := 0i64, client_x := 0.0, client_y := 0.0,
        delta_x := 0.0, delta_y := 0.0, modifiers := 8i64,
        repeat := false, data := "", valid := true,
    } in e

/// A `paste` carrying `text`.
def paste_ev (text : String) : WebEvent :=
    let e : WebEvent := {
        kind := "paste", key := "", button := 0i64, client_x := 0.0, client_y := 0.0,
        delta_x := 0.0, delta_y := 0.0, modifiers := 0i64,
        repeat := false, data := text, valid := true,
    } in e

/// The message type every test program uses: a count, so a `update` is trivial and
/// a test can tell "no message" from "one message".
pub type Msg {
    bump,
    tick,
}

/// A model: just the count.
def m0 : I64 := 0i64

/// `update` that counts `bump` and `tick`.
def upd (n : I64) (m : Msg) : Pair I64 (Command Unit Msg Unit) :=
    match m {
        Msg.bump => Pair.pair (I64.add n 1i64) Command.none,
        Msg.tick => Pair.pair n (Command.after 10i64 Msg.tick),
    }

/// A view with one button; contents do not matter to any test here.
def view (n : I64) : Element Msg :=
    // `Element.text`, not `canopy::Element.text`: a qualified `module::name`
    // TERM reference does not resolve on the bootstrap host.
    Element.text "x" 12.0 Color.black

/// A program with no startup command.
def prog : WebProgram I64 Msg :=
    web_program_of m0 upd view

/// The session a fresh program starts in.
def s0 : WebSession I64 Msg :=
    web_session_start m0

// ═══ The event translation ═══

#[test]
def test_a_pointer_press_becomes_a_mouse_down : Bool :=
    // A browser reports a mouse as a POINTER event, so `pointerdown` is what a
    // desktop click arrives as here; `mousedown` is accepted too because a page can
    // still be listening for the legacy name.
    match to_canopy (at_ev "pointerdown" 12.0 34.0 0i64) {
        Option.none => false,
        Option.some e =>
            match e {
                Event.mouse_down b p =>
                    match b { MouseButton.left => F64.beq p.x 12.0 && F64.beq p.y 34.0,
                        _ => false },
                _ => false,
            },
    }

#[test]
def test_the_button_number_maps_to_the_right_button : Bool :=
    // `MouseEvent.button` is 0/1/2 for left/middle/right, and getting this wrong
    // makes a right-click open the primary action.
    match button_of 1i64 { MouseButton.middle => true, _ => false }
        && (match button_of 2i64 { MouseButton.right => true, _ => false })
        && (match button_of 0i64 { MouseButton.left => true, _ => false })

#[test]
def test_a_move_becomes_a_cursor_move : Bool :=
    match to_canopy (at_ev "pointermove" 5.0 6.0 0i64) {
        Option.none => false,
        Option.some e =>
            match e {
                Event.cursor_moved p => F64.beq p.x 5.0 && F64.beq p.y 6.0,
                _ => false,
            },
    }

#[test]
def test_a_keystroke_keeps_the_browser_key_name : Bool :=
    // The whole "no translation table" claim: `KeyboardEvent.key` is already the
    // spelling `canopy::keys` uses, so the name crosses unchanged. A table that
    // lowercased or remapped it would break every `ArrowLeft`.
    match to_canopy (key_ev "keydown" "ArrowLeft") {
        Option.none => false,
        Option.some e =>
            match e {
                Event.key_down k mods rep => String.beq k "ArrowLeft" && Bool.not rep,
                _ => false,
            },
    }

#[test]
def test_the_meta_bit_becomes_the_primary_modifier : Bool :=
    // Browser "meta" is Cmd/Super, which is `Modifiers.primary` -- so a Cmd-C
    // arrives as a primary-modified c with no platform branch anywhere.
    let e : WebEvent := meta_key_ev "c" in
    let mods : Modifiers := modifiers_of e in
    Modifiers.primary mods && Bool.not mods.shift

#[test]
def test_ctrl_is_not_the_primary_modifier : Bool :=
    // A deliberate consequence: on this platform the primary modifier is meta, so a
    // Ctrl-C is NOT a copy chord. A browser on Linux sends meta for Super, and the
    // page is what decides; the framework must not silently equate the two, because
    // an app that binds Ctrl-C to something else would lose it.
    let e : WebEvent := {
        kind := "keydown", key := "c", button := 0i64, client_x := 0.0, client_y := 0.0,
        delta_x := 0.0, delta_y := 0.0, modifiers := 2i64,
        repeat := false, data := "", valid := true,
    } in
    Bool.not (Modifiers.primary (modifiers_of e))

#[test]
def test_a_copy_event_is_the_copy_event : Bool :=
    // A browser fires `copy`, so no chord table is needed: the event IS the
    // operation. This is the difference from the SDL half, which only sees a key.
    match to_canopy (ev "copy") {
        Option.none => false,
        Option.some e => match e { Event.copy => true, _ => false },
    }

#[test]
def test_a_paste_carries_the_clipboard_text : Bool :=
    match to_canopy (paste_ev "hello") {
        Option.none => false,
        Option.some e => match e { Event.paste t => String.beq t "hello", _ => false },
    }

#[test]
def test_a_wheel_carries_its_deltas : Bool :=
    let e : WebEvent := {
        kind := "wheel", key := "", button := 0i64, client_x := 0.0, client_y := 0.0,
        delta_x := 1.5, delta_y := -20.0, modifiers := 0i64,
        repeat := false, data := "", valid := true,
    } in
    match to_canopy e {
        Option.none => false,
        Option.some x =>
            match x { Event.wheel dx dy => F64.beq dx 1.5 && F64.beq dy (-20.0), _ => false },
    }

#[test]
def test_a_composition_end_is_committed_text : Bool :=
    // The browser's IME story: `compositionend` carries the final string, which is
    // exactly `text_input`'s contract.
    let e : WebEvent := {
        kind := "compositionend", key := "", button := 0i64, client_x := 0.0, client_y := 0.0,
        delta_x := 0.0, delta_y := 0.0, modifiers := 0i64,
        repeat := false, data := "日本", valid := true,
    } in
    match to_canopy e {
        Option.none => false,
        Option.some x => match x { Event.text_input t => String.beq t "日本", _ => false },
    }

#[test]
def test_an_invalid_event_translates_to_nothing : Bool :=
    // `WebEvent.valid` is false for an event the loader could not decode, and a
    // shell must drop it rather than route a zeroed struct into the widget tree.
    let e : WebEvent := {
        kind := "pointerdown", key := "", button := 0i64, client_x := 0.0, client_y := 0.0,
        delta_x := 0.0, delta_y := 0.0, modifiers := 0i64,
        repeat := false, data := "", valid := false,
    } in
    match to_canopy e {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_an_unknown_kind_translates_to_nothing : Bool :=
    match to_canopy (ev "blur") {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_a_coordinate_pair_is_a_point : Bool :=
    let p : Point := at 3.0 4.0 in F64.beq p.x 3.0 && F64.beq p.y 4.0

#[test]
def test_a_size_pair_is_a_size : Bool :=
    let s : Size := size_of 800.0 600.0 in
    F64.beq s.width 800.0 && F64.beq s.height 600.0

// ═══ The timer queue ═══

#[test]
def test_a_timer_fires_when_it_is_due : Bool :=
    let s : WebSession I64 Msg := web_queue_timer s0 100i64 10i64 Msg.bump in
    match web_earliest (WebSession.timers s) {
        Option.none => false,
        Option.some t => I64.beq (WebTimer.due_at t) 110i64,
    }

#[test]
def test_the_earliest_timer_wins : Bool :=
    // Two timers, queued late-then-early: the earlier deadline is the one that
    // fires first, which is what makes `Command.after` mean "after", not "next".
    let a : WebSession I64 Msg := web_queue_timer s0 0i64 50i64 Msg.bump in
    let b : WebSession I64 Msg := web_queue_timer a 0i64 10i64 Msg.tick in
    match web_earliest (WebSession.timers b) {
        Option.none => false,
        Option.some t => I64.beq (WebTimer.due_at t) 10i64,
    }

#[test]
def test_two_timers_with_the_same_deadline_fire_in_queue_order : Bool :=
    // A sequence number breaks the tie, so a batch of timers queued for the same
    // millisecond runs in the order the program asked for them. Without it the
    // order would be whatever the list scan happened to produce.
    let a : WebSession I64 Msg := web_queue_timer s0 0i64 10i64 Msg.bump in
    let b : WebSession I64 Msg := web_queue_timer a 0i64 10i64 Msg.tick in
    match web_earliest (WebSession.timers b) {
        Option.none => false,
        Option.some t => I64.lt (WebTimer.seq t) 1i64,
    }

#[test]
def test_firing_a_timer_removes_it_from_the_queue : Bool :=
    let s : WebSession I64 Msg := web_queue_timer s0 0i64 10i64 Msg.bump in
    let tm : WebTimer Msg := match web_earliest (WebSession.timers s) {
        Option.some t => t,
        Option.none => WebTimer.web_timer 0i64 0i64 Msg.bump,
    } in
    let left : List (WebTimer Msg) := web_drop_timer (WebSession.timers s) (WebTimer.seq tm) in
    List.is_empty left

#[test]
def test_a_tick_before_anything_is_due_does_nothing : Bool :=
    let s : WebSession I64 Msg := web_queue_timer s0 0i64 100i64 Msg.bump in
    let turn : WebTurn I64 Msg := tick_web prog s 50i64 in
    I64.beq (WebSession.model (WebTurn.session turn)) 0i64 && Bool.not (WebTurn.fired turn)

#[test]
def test_a_due_timer_is_applied_and_reschedules_itself : Bool :=
    // `Msg.tick`'s update asks for another tick 10 ms out, which is the
    // self-rescheduling shape the desktop loop's repaint bug was about: a queue
    // whose length is unchanged after firing.
    let s : WebSession I64 Msg := web_queue_timer s0 0i64 0i64 Msg.tick in
    let turn : WebTurn I64 Msg := tick_web prog s 0i64 in
    let after : WebSession I64 Msg := WebTurn.session turn in
    I64.beq (List.length (WebSession.timers after)) 1i64
        && web_wait_ms 0i64 (WebSession.timers after) == 10i64

#[test]
def test_the_wait_caps_at_a_poll_interval_with_no_timers : Bool :=
    // Nothing pending: the page should still be asked back each frame, because a
    // hover change needs a repaint and there is no other wakeup.
    I64.beq (web_wait_ms 0i64 (WebSession.timers s0)) 16i64

#[test]
def test_a_past_due_timer_asks_for_no_wait : Bool :=
    let s : WebSession I64 Msg := web_queue_timer s0 0i64 10i64 Msg.bump in
    I64.beq (web_wait_ms 100i64 (WebSession.timers s)) 0i64

// ═══ Commands ═══

#[test]
def test_quit_stops_the_loop : Bool :=
    let turn : WebTurn I64 Msg := web_run_command s0 0i64 Command.quit in
    WebTurn.stop turn

#[test]
def test_a_dispatch_is_queued_as_a_zero_delay_timer : Bool :=
    // `dispatch` is "run this message now", which the loop expresses as a timer due
    // immediately: one mechanism, so ordering between a dispatch and an `after` is
    // the same ordering.
    let turn : WebTurn I64 Msg := web_run_command s0 0i64 (Command.dispatch Msg.bump) in
    I64.beq (List.length (WebSession.timers (WebTurn.session turn))) 1i64

#[test]
def test_an_after_waits_its_delay : Bool :=
    let turn : WebTurn I64 Msg := web_run_command s0 100i64 (Command.after 25i64 Msg.bump) in
    match web_earliest (WebSession.timers (WebTurn.session turn)) {
        Option.none => false,
        Option.some t => I64.beq (WebTimer.due_at t) 125i64,
    }

#[test]
def test_a_batch_runs_left_to_right_without_swallowing_a_quit : Bool :=
    // `batch [dispatch bump; quit]`: the message applies, then the quit stops the
    // loop. A batch that returned early on the first command would drop the quit.
    let cmds : List (Command Unit Msg Unit) :=
        List.cons (Command.dispatch Msg.bump) (List.cons Command.quit List.empty) in
    let turn : WebTurn I64 Msg := web_run_command s0 0i64 (Command.batch cmds) in
    WebTurn.stop turn

#[test]
def test_an_update_sees_the_model_it_was_given : Bool :=
    let turn : WebTurn I64 Msg := web_apply_msg prog s0 0i64 Msg.bump in
    I64.beq (WebSession.model (WebTurn.session turn)) 1i64

#[test]
def test_a_session_starts_with_nothing_focused : Bool :=
    // -1, not 0: index 0 is a real widget, and a fresh session that claimed to
    // focus it would route the first keystroke into a field the user never clicked.
    I64.beq (WebSession.focused s0) (-1i64)

#[test]
def test_a_session_starts_with_its_pointer_at_the_origin : Bool :=
    let p : Point := WebSession.pointer s0 in
    F64.beq p.x 0.0 && F64.beq p.y 0.0

#[test]
def test_a_session_start_has_no_widget_state : Bool :=
    I64.beq (WidgetStates.count (WebSession.widgets s0)) 0i64

#[test]
def test_the_deadline_is_only_a_deadline_when_it_is_nonzero : Bool :=
    // `0` is the "never quit" sentinel, which is what a real page passes; a gate
    // passes a real budget so the page exits.
    Bool.not (web_time_is_up 0i64 0i64 1000000i64)
        && web_time_is_up 100i64 0i64 101i64
        && Bool.not (web_time_is_up 100i64 0i64 50i64)

#[test]
def test_a_program_starts_in_the_state_it_was_given : Bool :=
    I64.beq (WebProgram.start prog) 0i64
