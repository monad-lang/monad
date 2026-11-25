// Ply's keymap: bindings as data, commands by name (code-editor.md Design
// §3 first block and §4 table, Decision 4).
//
// A BINDING MAPS A KEY SEQUENCE TO A COMMAND *NAME*, never to a function:
// that is what makes rebinding a config edit rather than a code change
// (the plan's Decision 4, and how Helix's own config works). The registry
// that pairs names with functions lives in `commands.mo`; this module
// knows nothing about it.
//
// RESOLUTION ANSWERS A VALUE, NOT AN ERROR (the same reason
// `toolkit::framing` returns `need_more`): a partial chord is the normal
// state of the input. `matched` names a command, `prefix` says some
// binding starts with the sequence (wait for more keys), `unbound` says
// nothing does (the caller clears the pending prefix).
//
// NO DERIVES HERE: this file holds function bodies, and a derive-bearing
// file must hold none (`motes/tui/src/types.mo`'s rule). `KeyResult`'s
// answers are compared through the constructor matches in the tests,
// not through a derived `==`.

use init::shared {Shared}
use lib::types {Mode}
use tui::types {Key}

/// Where a key sequence lands in a mode's table.
pub type KeyResult {
    /// The sequence names a command.
    matched (command : String),
    /// The sequence is a strict prefix of at least one binding: wait
    /// for more keys.
    prefix,
    /// Nothing starts with this sequence.
    unbound
}

/// One binding: in `mode`, the key sequence `keys` runs the command named
/// `command`. `mode` is the mode TABLE's name (`"normal"`, `"insert"`),
/// not a `Mode` value -- config files address tables by name (the plan's
/// §3 note).
pub struct Binding {
    mode : String,
    keys : List Key,
    command : String
}

/// A key sequence's byte equality: element-wise over the two lists, with
/// `Key`'s own derived `==` per element. Hand-rolled rather than a generic
/// `BEq (List A)` dispatch, whose runtime instance resolution is a
/// recorded hazard (`std/src/map.mo`'s TODO; the same reasoning as
/// `List.contains_by`'s explicit comparator).
#[terminating]
pub def Keymap.seq_eq (a : List Key) (b : List Key) : Bool :=
    match a {
        List.empty => List.is_empty b,
        List.cons x arest =>
            match b {
                List.empty => false,
                List.cons y brest => if x == y then Keymap.seq_eq arest brest else false
            }
    }

/// Whether `xs` starts with `prefix` and is strictly longer -- the test
/// behind the `prefix` answer. Strictly longer, so a COMPLETE sequence
/// never answers `prefix` (a binding that exists is `matched`, even if
/// a longer binding also starts with it).
#[terminating]
pub def Keymap.has_prefix (xs : List Key) (prefix : List Key) : Bool :=
    match prefix {
        List.empty => Bool.not (List.is_empty xs),
        List.cons p prest =>
            match xs {
                List.empty => false,
                List.cons x xrest => if x == p then Keymap.has_prefix xrest prest else false
            }
    }

/// Resolve a key sequence against a binding table, in one mode.
///
/// The answer rules, in order:
///   1. a binding whose keys EQUAL the sequence, in this mode ->
///      `matched` (the LAST such binding wins, so a later row overrides
///      an earlier one -- the merge order `ply.toml` relies on);
///   2. no equality, but some binding's keys START WITH the sequence ->
///      `prefix`;
///   3. otherwise -> `unbound`.
///
/// The LAST-match rule makes override-by-append work with no deletion
/// pass: a config layer appends its rows and they win over the defaults
/// below them, the same way `list_append`'s head-first scans already
/// behave elsewhere in this repo.
pub def Keymap.resolve (bindings : List Binding) (mode : String) (keys : List Key) : KeyResult :=
    Keymap.resolve_go bindings mode keys KeyResult.unbound false

/// The one-pass scan, carrying the best `matched` seen (so a later row
/// overrides an earlier one) and whether any row makes the sequence a
/// strict prefix. `unbound` is the starting answer because it is also the
/// empty table's answer -- a `List.empty` table needs no case of its own.
#[terminating]
def Keymap.resolve_go (bindings : List Binding) (mode : String) (keys : List Key)
    (best : KeyResult) (saw_prefix : Bool) : KeyResult :=
    // The sequence is compared up to three times per row, so it is shared
    // -- `Shared A` is the affine rule's own remedy for a multi-read
    // value, and a `List` is deliberately not `Copy` (`init/src/copy.mo`'s
    // absent list), so the share is explicit here rather than an
    // instance away.
    let shared : Shared (List Key) := Shared.of keys in
    Keymap.resolve_rows bindings mode shared best saw_prefix

/// The row scan, with the sequence pre-shared. Split out so `resolve_go`
/// reads as one shape and the share happens once per call, not per row.
#[terminating]
def Keymap.resolve_rows (bindings : List Binding) (mode : String) (keys : Shared (List Key))
    (best : KeyResult) (saw_prefix : Bool) : KeyResult :=
    match bindings {
        List.empty =>
            if saw_prefix then KeyResult.prefix else best,
        List.cons b rest =>
            if String.beq b.mode mode
            then
                if Keymap.seq_eq b.keys (Shared.get keys)
                then Keymap.resolve_rows rest mode keys (KeyResult.matched b.command) saw_prefix
                else
                    if Keymap.has_prefix b.keys (Shared.get keys)
                    then Keymap.resolve_rows rest mode keys best true
                    else Keymap.resolve_rows rest mode keys best saw_prefix
            else Keymap.resolve_rows rest mode keys best saw_prefix
    }

/// The mode TABLE's name for a `Mode` value -- the one place the mapping
/// lives, so a new mode is one def's edit. `command`/`search`/`picker`
/// carry their in-progress text, which the table name ignores.
///
/// THE PATTERNS' ARITY IS THE TYPE'S: `search` carries the query alone and
/// `picker` carries the query plus the highlighted row (`types.mo`). Getting
/// the two the wrong way round still TYPE-CHECKS -- `search`'s payload and
/// `picker`'s first payload are both a `String` -- and only fails at CODEGEN,
/// where the arm is an `elim` that never desugared to a match. So this def is
/// where a stray arity is visible, rather than in a silently wrong table name.
pub def Keymap.mode_table (m : Mode) : Option String :=
    match m {
        Mode.normal => Option.some "normal",
        Mode.insert => Option.some "insert",
        Mode.select => Option.some "select",
        Mode.command _ => Option.some "command",
        Mode.search _ => Option.some "search",
        Mode.picker _ _ => Option.some "picker",
        // AN EXPLICIT TWO-FIELD PATTERN, not `Mode.hover _`: a wildcard over a
        // multi-field constructor is what the elim desugar in this position does
        // not cover, and codegen refuses the term rather than miscompiling it.
        Mode.hover _ _ => Option.some "hover",
        Mode.confirm _ _ => Option.some "confirm"
    }

// ── The default table (the plan's §4) ─────────────────────────────────────
//
// Data, not dispatch: this list IS the Phase 2 deliverable's key half.
// Commands that need a later phase (`gd`/`gr`/`K` need the LSP client,
// Phase 6) are bound NOW and stubbed in the registry, so the bindings are
// stable data from day one. `write`/`quit`/`quit!` became real in Phase 4;
// `file_picker` and the `/` search followed in Phase 5.

/// One binding, built from a one-key sequence.
def km_bind (mode : String) (k : Key) (command : String) : Binding :=
    { mode := mode, keys := List.cons k List.empty, command := command }

/// One binding over a chord (two or more keys; `km_keys2`/`km_keys3`
/// spell the lengths, since a list literal of `Key`s in argument position
/// is the nested-literal shape the Rust host mis-infers).
def km_bind2 (mode : String) (k1 : Key) (k2 : Key) (command : String) : Binding :=
    { mode := mode, keys := List.cons k1 (List.cons k2 List.empty), command := command }

def km_bind3 (mode : String) (k1 : Key) (k2 : Key) (k3 : Key) (command : String) : Binding :=
    { mode := mode, keys := List.cons k1 (List.cons k2 (List.cons k3 List.empty)), command := command }

/// The default table: the plan's §4, one row per line, in the plan's
/// order. Later rows override earlier ones on a full match (see
/// `resolve`'s LAST-match rule).
pub def Keymap.default_bindings : List Binding :=
    List.append (km_normal_bindings) (km_other_mode_bindings)

/// The normal table's rows, in the plan's §4 order. Each row is a
/// `km_bind*` call -- a function call, not a struct literal, so the
/// Rust host's argument-position inference never sees a `{ .. }` here.
def km_normal_bindings : List Binding :=
    [km_bind "normal" (Key.char "h") "move_char_left",
        km_bind "normal" (Key.char "j") "move_char_down",
        km_bind "normal" (Key.char "k") "move_char_up",
        km_bind "normal" (Key.char "l") "move_char_right",
        km_bind "normal" Key.left "move_char_left",
        km_bind "normal" Key.down "move_char_down",
        km_bind "normal" Key.up "move_char_up",
        km_bind "normal" Key.right "move_char_right",
        km_bind "normal" (Key.char "w") "select_next_word",
        km_bind "normal" (Key.char "b") "select_prev_word",
        km_bind "normal" (Key.char "e") "select_word_end",
        km_bind "normal" (Key.char "x") "extend_line",
        km_bind "normal" (Key.char "%") "select_all",
        km_bind "normal" (Key.char "s") "select_regex",
        km_bind "normal" (Key.char ";") "collapse_selection",
        km_bind "normal" (Key.char ",") "keep_primary_selection",
        km_bind "normal" (Key.char "d") "delete",
        km_bind "normal" (Key.char "c") "change",
        km_bind "normal" (Key.char "y") "yank",
        km_bind "normal" (Key.char "p") "paste",
        km_bind "normal" (Key.char "i") "insert_before",
        km_bind "normal" (Key.char "a") "insert_after",
        km_bind "normal" (Key.char "o") "open_below",
        km_bind "normal" (Key.char "O") "open_above",
        // Horizontal scrolling is on the Alt layer: bare `h`/`l` are the
        // char motions, and a wrapped line does not exist yet, so looking
        // left/right past the caret needs keys of its own. `Key.alt` is
        // decoded from ESC + char (`input.mo`'s `escape_next`), which is
        // why the e2e fixtures never carry a bare ESC.
        km_bind "normal" (Key.alt "h") "scroll_left",
        km_bind "normal" (Key.alt "l") "scroll_right",
        // Vertical scrolling is on the Ctrl layer, where every pager puts it:
        // `Ctrl-d`/`Ctrl-u` are half a screen and `Ctrl-f`/`Ctrl-b` a whole one,
        // which is Vim's and less's own split. Bare `j`/`k` move the CARET, so the
        // view layer needs its own keys and cannot reuse them.
        km_bind "normal" (Key.ctrl "d") "scroll_down",
        km_bind "normal" (Key.ctrl "u") "scroll_up",
        km_bind "normal" (Key.ctrl "f") "scroll_page_down",
        km_bind "normal" (Key.ctrl "b") "scroll_page_up",
        km_bind "normal" (Key.char "u") "undo",
        km_bind "normal" (Key.char "U") "redo",
        km_bind3 "normal" (Key.char "m") (Key.char "i") (Key.char "(") "match_inside",
        km_bind3 "normal" (Key.char "m") (Key.char "a") (Key.char "(") "match_around",
        km_bind2 "normal" (Key.char "g") (Key.char "g") "goto_start",
        km_bind2 "normal" (Key.char "g") (Key.char "e") "goto_end",
        km_bind2 "normal" (Key.char "g") (Key.char "d") "goto_definition",
        km_bind2 "normal" (Key.char "g") (Key.char "r") "goto_references",
        km_bind "normal" (Key.char "K") "hover",
        // `/` search: `/` types a query and Enter runs it; `n` repeats the
        // direction it ran in and `N` goes the other way (the §4 pair).
        km_bind "normal" (Key.char "n") "search_next",
        km_bind "normal" (Key.char "N") "search_prev",
        km_bind2 "normal" (Key.char " ") (Key.char "f") "file_picker",
        km_bind2 "normal" (Key.char " ") (Key.char "w") "write",
        km_bind2 "normal" (Key.char " ") (Key.char "q") "quit",
        // The discard: `q` refuses while changes are unsaved, `Q` quits
        // anyway. `:q!` is the plan's spelling and it now works too (Phase
        // 5's command line); this chord predates it and stays, because a
        // key that has always worked must keep working.
        km_bind2 "normal" (Key.char " ") (Key.char "Q") "quit!",
        km_bind "normal" (Key.char ":") "command_mode",
        km_bind "normal" (Key.char "/") "search_mode"]

/// The other modes' rows: `escape` returns to normal from every one of
/// them (the §4 table's last row). Insert mode's printable keys never
/// reach the table -- `update` treats a character key in insert mode as
/// `insert_char` before consulting `resolve`, so typing is the default
/// case rather than a row per character (see `commands.mo`). The command
/// line, the search line and the picker's filter follow the same rule: a
/// typed character is part of the command's meaning, so it never travels
/// through the registry by name.
def km_other_mode_bindings : List Binding :=
    [km_bind "insert" Key.escape "normal_mode",
        km_bind "select" Key.escape "normal_mode",
        km_bind "command" Key.escape "normal_mode",
        km_bind "search" Key.escape "normal_mode",
        km_bind "picker" Key.escape "normal_mode",
        // The picker's own keys are real bindings, not a fast path in the
        // update: they mean the same thing whether they arrive from a
        // keystroke or from a config row, and `ply.toml` can rebind them.
        km_bind "picker" Key.up "picker_prev",
        km_bind "picker" Key.down "picker_next",
        km_bind "picker" Key.page_up "picker_page_up",
        km_bind "picker" Key.page_down "picker_page_down",
        km_bind "picker" Key.tab "picker_next",
        km_bind "picker" Key.enter "picker_accept",
        // A HOVER IS READ-ONLY: `escape` and Enter both dismiss it. Nothing
        // else is bound, so a stray motion key cannot move a caret the answer
        // was about while the answer is still on screen -- and `q` is
        // deliberately NOT bound, because a reader reaching for `q` on a box
        // they did not expect should not lose unsaved context to it.
        km_bind "hover" Key.escape "normal_mode",
        km_bind "hover" Key.enter "normal_mode",
        // THE CONFIRM TABLE CARRIES ONLY THE FALLBACK. `confirm_default` hands
        // every key to `Dialog.step` first (arrows, Enter, Escape, an option's
        // own shortcut), so these rows are what a key the component does not
        // claim resolves to -- and Escape is deliberately here as well, so a
        // cancelled dialog has a resolution even if the component changes its
        // mind about what Escape answers.
        km_bind "confirm" Key.escape "normal_mode",
        // ── panes (Phase 8) ─────────────────────────────────────────────
        //
        // `Ctrl-w` IS A PREFIX, NOT A MODE. `Keymap.resolve` already handles a
        // multi-key chord (`pending` on the state, `KeyResult.prefix` while it
        // waits), so the pane keys need no new machinery -- and putting them in
        // the `normal` table means a user rebinding `Ctrl-w h` in `ply.toml`
        // lands in the same table the defaults do.
        //
        // THE ROWS ARE SPELLED ONCE, in `Ctrl-w`'s table; the two-key forms are
        // what a Vim user's hand already knows, and the commands behind them are
        // the same ones `:vsp`/`:sp`/`:only` call.
        km_bind2 "normal" (Key.ctrl "w") (Key.char "v") "split_vertical",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "s") "split_horizontal",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "w") "pane_next",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "W") "pane_prev",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "p") "pane_prev",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "h") "pane_left",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "j") "pane_down",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "k") "pane_up",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "l") "pane_right",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "c") "pane_close",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "q") "pane_close",
        km_bind2 "normal" (Key.ctrl "w") (Key.char "o") "pane_only",
        // A BUFFER CLOSE HAS ITS OWN CHORD because `:q`/Ctrl-w q are the PANE's.
        // Vim's `Ctrl-w d` is the same split: close the buffer the focused pane
        // shows, which is `:bd` and not a window command.
        km_bind2 "normal" (Key.ctrl "w") (Key.char "d") "buffer_close"]

/// The answer as `(command, is_prefix)`: `some name` with `false` for a
/// match, `none` with `true` for a waiting chord, `none`/`false` for
/// unbound. ONE match, in the one place `KeyResult`'s constructors are
/// in scope, so no consumer of the keymap needs them.
pub def KeyResult.as_pair (r : KeyResult) : Pair (Option String) Bool :=
    match r {
        KeyResult.matched cmd => Pair.pair (Option.some cmd) false,
        KeyResult.prefix => Pair.pair Option.none true,
        KeyResult.unbound => Pair.pair Option.none false
    }
