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
    Keymap.resolve_rows bindings mode keys best saw_prefix

/// The row scan. Split out so `resolve_go` reads as one shape.
#[terminating]
def Keymap.resolve_rows (bindings : List Binding) (mode : String) (keys : List Key)
    (best : KeyResult) (saw_prefix : Bool) : KeyResult :=
    let keys2 := keys in
    match bindings {
        List.empty =>
            if saw_prefix then KeyResult.prefix else best,
        List.cons b rest =>
            if String.beq b.mode mode
            then
                if Keymap.seq_eq b.keys keys2
                then Keymap.resolve_rows rest mode keys2 (KeyResult.matched b.command) saw_prefix
                else
                    if Keymap.has_prefix b.keys keys2
                    then Keymap.resolve_rows rest mode keys2 best true
                    else Keymap.resolve_rows rest mode keys2 best saw_prefix
            else Keymap.resolve_rows rest mode keys2 best saw_prefix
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
        Mode.confirm _ _ => Option.some "confirm",
        Mode.browser _ _ => Option.some "browser",
        // ITS OWN TABLE, like the browser's: Tab/Enter accept, Escape dismisses and
        // the arrows move the highlight, none of which are normal-mode meanings.
        Mode.complete _ _ => Option.some "complete",

        // THE GUIDE USES THE NORMAL TABLE, DELIBERATELY. The box is a PICTURE of
        // what follows a prefix, not a mode of key dispatch: a key pressed while
        // it is up must still run the binding it would have run a frame earlier
        // (`commands.mo`'s `help_key`), and answering `"normal"` is what makes
        // that true for every path that resolves by mode -- including a
        // `config.toml` rebinding. There is therefore no `help` key table, and a
        // spelling of one here would be a table nothing ever consults.
        Mode.help _ _ _ => Option.some "normal"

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
        // THE GUIDE IS `Space ?` AND `?`, not `Space` alone: `Space` is a prefix
        // and binding it outright would shadow every chord below (see
        // `types.mo`'s `Mode.help`). The idle timeout opens the same box with no
        // key at all, which is the common way in; these two are for a user who
        // wants it NOW rather than after a frame.
        km_bind2 "normal" (Key.char " ") (Key.char "?") "key_guide",
        km_bind "normal" (Key.char "?") "key_guide",
        km_bind2 "normal" (Key.char " ") (Key.char "b") "buffer_browser",
        km_bind2 "normal" (Key.char " ") (Key.char "f") "file_picker",
        // ── HELIX'S SPELLINGS FOR WHAT THIS EDITOR ALREADY DOES ──────────
        //
        // `K` came first and stays: a key that has always worked must keep working. These
        // are the chords a Helix user reaches for, bound to the SAME commands, so someone
        // who learned Helix does not have to discover that this editor spells hover `K`.
        km_bind2 "normal" (Key.char " ") (Key.char "h") "hover",
        km_bind2 "normal" (Key.char " ") (Key.char "c") "completion",
        // SPACE `d` IS DIAGNOSTICS IN HELIX AND HAS NO COMMAND HERE YET. The row is
        // deliberately ABSENT rather than pointed at a near-miss: binding it to something
        // adjacent would make the key do a surprising thing instead of nothing, and a user
        // pressing it would rather learn it is unimplemented than silently get the wrong
        // buffer. `key_guide` lists the bindings that exist, so the absence is discoverable.
        //
        // The same holds for `Space s`/`Space S` (symbol pickers), `Space r` (rename),
        // `Space a` (code actions) and `Space k` (hover is `Space h` in Helix, and `Space k`
        // is not bound here either).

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
        // ── the buffer browser (Phase 2) ────────────────────────────────
        //
        // THE BROWSER'S OWN TABLE, unlike the guide's. The guide is a picture of the
        // normal table and must keep dispatch there, but the browser is a FILTER:
        // its arrows move a highlight and its Enter focuses a buffer, which are not
        // normal-mode meanings at all. Spelled out here so `config.toml` can rebind
        // them like any other row.
        km_bind "browser" Key.escape "browser_dismiss",
        km_bind "browser" Key.up "browser_prev",
        km_bind "browser" Key.down "browser_next",
        km_bind "browser" Key.page_up "browser_page_up",
        km_bind "browser" Key.page_down "browser_page_down",
        km_bind "browser" Key.tab "browser_next",
        km_bind "browser" Key.enter "browser_accept",
        // ── the completion box ──────────────────────────────────────────
        //
        // TAB AND ENTER BOTH ACCEPT, which is what every editor binds: Tab is the
        // reflex while typing (it is what a shell completes with) and Enter is what a
        // user reaches for on a list. Escape dismisses and leaves the typed prefix
        // alone -- the word is not wrong because nothing was offered.
        km_bind "complete" Key.escape "completion_cancel",
        km_bind "complete" Key.up "completion_prev",
        km_bind "complete" Key.down "completion_next",
        km_bind "complete" Key.tab "completion_accept",
        km_bind "complete" Key.enter "completion_accept",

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

// ── The key guide's data (Phase 1's which-key) ────────────────────────────
//
// THE ROWS ARE DERIVED FROM THE BINDING TABLE, not written out a second time.
// A guide that restated the keymap in prose would be wrong the first time a
// user rebound a key in `config.toml` -- and stale is worse than absent,
// because the user would trust it. `Keymap.continuations` reads the same rows
// `Keymap.resolve` does, so the guide and the dispatch cannot disagree.

/// One guide row: the keys that follow the prefix, spelled for the eye, and
/// the command they run.
pub struct Continuation {
    keys : String,
    command : String
}

/// `keys` read once.
pub def Continuation.keys_of (c : Continuation) : String :=
    match c { { keys, .. } => keys }

/// `command` read once.
pub def Continuation.command_of (c : Continuation) : String :=
    match c { { command, .. } => command }

/// A row for `c`'s two fields -- the record literal kept out of argument
/// position (the two-host inference gotcha).
def mk_continuation (keys : String) (command : String) : Continuation :=
    { keys := keys, command := command }

/// Every binding in `mode` that IS `prefix` followed by at least one more key,
/// as `(remainder, command)` spelled for display, in table order.
///
/// THE REMAINDER, NOT THE WHOLE SEQUENCE: the box is titled with the prefix
/// ("Space"), so a row saying `Space w` under a "Space" title reads as if the
/// user must type Space twice. The remainder is what the next keystroke adds.
///
/// A LATER ROW OVERRIDES AN EARLIER ONE, the keymap's LAST-match rule, so a
/// `config.toml` rebinding of `Space w` must not appear twice. `guide_dedupe`
/// keeps the LAST row for each spelled remainder, which is exactly the row
/// `resolve` would fire.
///
/// THE PREFIX IS PRE-SHARED, the shape `resolve_go` uses: it is compared
/// against every row, and a `List` is deliberately not `Copy`.
pub def Keymap.continuations (bindings : List Binding) (mode : String) (prefix : List Key)
    : List Continuation :=
    guide_dedupe (guide_collect bindings mode prefix List.empty)

/// The collect pass: every row whose keys extend `prefix`, in table order,
/// with later rows already winning (that is `guide_dedupe`'s job).
#[terminating]
def guide_collect (bindings : List Binding) (mode : String) (prefix : List Key)
    (acc : List Continuation) : List Continuation :=
    let prefix2 := prefix in
    match bindings {
        List.empty => List.reverse acc,
        List.cons b rest =>
            if String.beq b.mode mode
            then guide_row b rest mode prefix2 acc
            else guide_collect rest mode prefix2 acc
    }

/// One candidate row: it contributes when its keys strictly extend `prefix`.
///
/// `Keymap.has_prefix` IS THE TEST AND IT IS ALREADY STRICT -- it answers true
/// only for a sequence STRICTLY longer than the prefix, which is what the guide
/// wants: the row that IS the prefix (`Space` itself, were one ever bound) is
/// not a continuation of it.
///
/// `mode` THREADS THROUGH UNCHANGED rather than being rebuilt from `b`: it is
/// the caller's table name, and restating it from the row would be a second
/// derivation of the thing being selected on.
///
/// THE ROW IS READ THROUGH ONE `Shared` HANDLE and its key list through a
/// second. A `Binding` holds a `List Key`, and a list is deliberately not
/// `Copy` (`init/src/copy.mo`), so reading `keys` for the prefix test and again
/// for the remainder is exactly the two-uses shape the affine rule refuses.
/// `Binding` cannot simply be given a `Copy` instance either: it would have to
/// duplicate `Key`, which is RECURSIVE (`Key.shift`), and a recursive instance
/// is the shape that made the checker diverge here.
///
/// `#[terminating]` FOR THE MUTUAL RECURSION with `guide_collect`: the call is
/// not a structural subterm because it climbs BACK UP to the sibling walk. The
/// measure is `bindings`, which `guide_collect` consumes one row at a time and
/// this def only ever passes along.
#[terminating]
def guide_row (b : Binding) (rest : List Binding) (mode : String)
    (prefix : List Key) (acc : List Continuation) : List Continuation :=
    let b2 := b in
    let keys := binding_keys b2 in
    let keys2 := keys in
    let prefix2 := prefix in
    if Keymap.has_prefix keys2 prefix2
    then
        let tail : I64 := List.length prefix2 in
        let row : Continuation :=
            mk_continuation (ply_keys_name (ply_drop_keys keys2 tail))
                (binding_command b2) in
        guide_collect rest mode prefix2 (List.cons row acc)
    else guide_collect rest mode prefix2 acc

/// A binding's key sequence, read once.
def binding_keys (b : Binding) : List Key :=
    match b { { keys, .. } => keys }

/// A binding's command name, read once.
def binding_command (b : Binding) : String :=
    match b { { command, .. } => command }

/// `xs` after its first `n` keys are removed -- the remainder a guide row shows.
///
/// A COUNT, not the prefix sequence: the prefix has already been consulted once
/// (`has_prefix`) and is behind a `Shared` handle, and re-walking it to count
/// what to drop would be the second traversal the share exists to avoid.
#[terminating]
def ply_drop_keys (xs : List Key) (n : I64) : List Key :=
    if Bool.not (n > 0)
    then xs
    else
        match xs {
            List.empty => List.empty,
            List.cons _ xrest => ply_drop_keys xrest (n - 1)
        }

/// A key sequence spelled for a human: the keys joined, with a space between
/// two single characters so `g g` does not read as the two-letter key `gg`.
///
/// THE SPELLING IS THIS MODULE'S, not `view.mo`'s `ply_key_name`: that one
/// names ONE key for the status line's pending-chord display, and this one
/// joins a sequence. A guide row is read at a glance, which is why the
/// separator exists at all.
pub def ply_keys_name (ks : List Key) : String :=
    match ks {
        List.empty => "",
        List.cons one rest => String.concat (ply_key_display one) (ply_keys_tail rest)
    }

/// The tail of a spelled sequence: each further key preceded by a space.
#[terminating]
def ply_keys_tail (ks : List Key) : String :=
    match ks {
        List.empty => "",
        List.cons one rest =>
            String.concat " " (String.concat (ply_key_display one) (ply_keys_tail rest))
    }

/// One key's display spelling.
def ply_key_display (k : Key) : String :=
    match k {
        // A SPACE IS SPELLED `space`, not a blank: a guide row is read at a
        // glance, and a bare space between two words reads as a typo rather
        // than as a key. The comparison is `String.beq` rather than a literal
        // pattern -- a string literal is not a pattern this checker accepts.
        Key.char c => if String.beq c " " then "space" else c,
        Key.escape => "esc",
        Key.enter => "enter",
        Key.tab => "tab",
        Key.backspace => "backspace",
        Key.up => "up",
        Key.down => "down",
        Key.left => "left",
        Key.right => "right",
        Key.home => "home",
        Key.end => "end",
        Key.page_up => "pgup",
        Key.page_down => "pgdn",
        Key.delete => "del",
        Key.insert => "ins",
        Key.function_key n => "F" ++ I64.to_string n,
        Key.ctrl c => "ctrl-" ++ c,
        Key.alt c => "alt-" ++ c,
        Key.shift inner => "shift-" ++ ply_key_display inner
    }

/// The LAST row for each spelled remainder, in FIRST-appearance order.
///
/// WHY THE LAST: `resolve` keeps the last matching row, so the last row is what
/// the key actually does. Keeping the first would make the guide describe a
/// binding the editor no longer has -- and because `config.toml` layers append,
/// the shadowed row is always the default.
///
/// ORDER IS FIRST APPEARANCE of each remainder, which keeps a rebind in the
/// position the default occupied rather than moving it to the end of the box.
#[terminating]
def guide_dedupe (rows : List Continuation) : List Continuation :=
    guide_dedupe_go rows List.empty

/// The dedupe pass. A later row for a met remainder REPLACES the accumulated
/// one in place, so the box's order never depends on layering.
/// `guide_put` APPENDS, so `acc` is already in first-appearance order and the base
/// case returns it as it stands -- a `List.reverse` here would turn the table's own
/// order into its reverse, which is what `test_space_continuations_are_the_chords`
/// caught (it listed `Q,q,w,f,?` for a table spelled `?,f,w,q,Q`).
#[terminating]
def guide_dedupe_go (rows : List Continuation) (acc : List Continuation) : List Continuation :=
    match rows {
        List.empty => acc,

        List.cons one rest =>
            let key : String := Continuation.keys_of one in
            guide_dedupe_go rest (guide_put acc key one)
    }

/// `acc` with `row` placed at the position `key` already occupies, or appended
/// when it does not.
#[terminating]
def guide_put (acc : List Continuation) (key : String) (row : Continuation) : List Continuation :=
    match acc {
        List.empty => List.cons row List.empty,
        List.cons one rest =>
            if String.beq (Continuation.keys_of one) key
            then List.cons row rest
            else List.cons one (guide_put rest key row)
    }
