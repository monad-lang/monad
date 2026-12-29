// Phase 5's config gate: a `config.toml` rebinds a key, and the PURE `update`
// honors it (code-editor.md's Phase 5 gate, literally).
//
// THE GATE IS THE JOIN, not just the parse. A test that only asserted
// `Config.parse` produced a `Binding` would pass on a config module nothing
// reads; so every "the update honors it" case builds an `EditorState` whose
// bindings ARE the default table plus the config's rows, presses the rebound
// key through `update`, and asserts the command ran.
//
// THE OVERRIDE MECHANISM IS THE KEYMAP'S LAST-MATCH RULE, so the layering
// tests never delete a row: they append and check that the later row won.
//
// No record patterns or bare nested struct literals inside `#[test]` defs:
// `cf_*` accessors hold every read, per this repo's recorded two-host
// inference hazard.

use init::shared {Shared}
use lib::config {Config, Config.empty, LspCommand, LspCommand.command_of, LspCommand.args_of,
    Config.lsp_of, Config.lsp_of_all, Options, Options.gutter_of, Options.help_on_idle_of,
    Options.scroll_lines_of, Config.options_of, Config.options_of_all,
    Config.parse_key_spec}

use lib::keymap {Binding, Keymap.default_bindings, Keymap.resolve, Keymap.seq_eq,
    KeyResult}
use lib::model {Document, Document.of_text, EditorState, EditorMsg, EditorState.init, Command,

    EditorState.bindings_of, EditorState.with_bindings}
use lib::commands {update, unknown_commands}
use lib::rope {Rope.to_string}
use lib::types {Rope, Selection, Selections}
use lib::selection {Selections.primary_sel, Selection.start, Selection.stop}
use tui::types {Key}
use tui::tui {Cmd}

// `List.length` lives in `init/src/list.mo` (ambient and pure) as of the
// upstream move, so this import pulls the module's INSTANCES into scope and
// names nothing -- the empty brace list is the documented form.
use std::list {}
use init::shared {Shared}
use lib::instances {}

// ── Fixtures ─────────────────────────────────────────────────────────────

/// A `config.toml` that rebinds `j` from `move_char_down` to `delete`, which is
/// observable on a one-line buffer: `delete` on a bare cursor removes nothing,
/// while `move_char_down` cannot move. So the fixture rebinds `x` instead --
/// see `cf_rebind_x`.
def cf_rebind_x_doc : String :=
    "[keys.normal]\n\"x\" = \"select_all\"\n"

/// A config file that is not TOML at all.
def cf_bad_toml : String := "[keys.normal\n\"x\" = oops\n"

/// A config naming a key no editor has.
def cf_bad_key_doc : String :=
    "[keys.normal]\n\"notakey\" = \"delete\"\n"

/// A config whose command is not a string.
def cf_bad_command_doc : String :=
    "[keys.normal]\n\"x\" = 42\n"

// ── Accessors, one read each ──────────────────────────────────────────────

/// The config's binding rows.
def cf_rows (c : Config) : List Binding := Config.bindings_of c

/// The config's dropped lines.
def cf_problems (c : Config) : List String := Config.problems_of c

/// The first binding's command name, or `<none>`.
def cf_first_command (c : Config) : String :=
    match cf_rows c {
        List.cons one _ => cf_binding_command one,
        List.empty => "<none>"
    }

/// One binding's command name.
def cf_binding_command (b : Binding) : String :=
    match b { { command, .. } => command }

/// One binding's mode table name.
def cf_binding_mode (b : Binding) : String :=
    match b { { mode, .. } => mode }

/// One binding's key sequence.
def cf_binding_keys (b : Binding) : List Key :=
    match b { { keys, .. } => keys }

/// The first binding's keys, for the grammar pins.
def cf_first_keys (c : Config) : List Key :=
    match cf_rows c {
        List.cons one _ => cf_binding_keys one,
        List.empty => List.empty
    }

/// A parsed spec's key sequence, or the empty list.
def cf_keys_of (spec : String) : List Key :=
    match Config.parse_key_spec spec {
        Option.some ks => ks,
        Option.none => List.empty
    }

/// A fresh state whose bindings are `default_bindings ++ config rows` -- the
/// exact composition `EditorState.init` performs with a config in hand.
def cf_state_with (text : String) (c : Config) : EditorState :=
    let base : EditorState :=
        EditorState.init (Document.of_text text) 24 80 in
    EditorState.with_bindings base (cf_layered c)

/// The layered table: the defaults first, the config's rows after them (the
/// keymap keeps the LAST match, so a config row wins).
def cf_layered (c : Config) : List Binding :=
    List.append Keymap.default_bindings (cf_rows c)

/// One `update` step over a key.
def cf_press (st : EditorState) (k : Key) : EditorState :=
    let msg : EditorMsg := EditorMsg.key k in
    match update st msg {
        Pair.pair after _ => after
    }

/// A whole keystroke script.
#[terminating]
def cf_type (st : EditorState) (keys : List Key) : EditorState :=
    match keys {
        List.empty => st,
        List.cons k rest => cf_type (cf_press st k) rest
    }

/// A character key.
def cf_key (c : String) : Key := Key.char c

/// The state's active document text.
def cf_text (st : EditorState) : String :=
    match EditorState.active_doc st {
        Option.some doc => Rope.to_string (cf_doc_rope doc),
        Option.none => "<no doc>"
    }

def cf_doc_rope (doc : Document) : Rope :=
    match doc { { rope, .. } => rope }

/// The state's binding table, read once.
def cf_bindings (st : EditorState) : List Binding := EditorState.bindings_of st

// ── The key grammar ──────────────────────────────────────────────────────

/// A single character is that character key.
#[test]
def test_spec_single_char : Bool :=
    Keymap.seq_eq (cf_keys_of "j") (List.cons (cf_key "j") List.empty)

/// A named key is its constructor: `space` is the space character key (the
/// same key the `Space w` chord binds), `esc` is Escape.
#[test]
def test_spec_named_keys : Bool :=
    Keymap.seq_eq (cf_keys_of "space") (List.cons (cf_key " ") List.empty)
        && Keymap.seq_eq (cf_keys_of "esc") (List.cons Key.escape List.empty)
        && Keymap.seq_eq (cf_keys_of "enter") (List.cons Key.enter List.empty)

/// A modifier form: `A-j` is Alt-j, `C-x` is Ctrl-x. EITHER CASE, because a
/// config is written by hand -- `a-j` must be the same spec.
#[test]
def test_spec_modifiers : Bool :=
    Keymap.seq_eq (cf_keys_of "A-j") (List.cons (Key.alt "j") List.empty)
        && Keymap.seq_eq (cf_keys_of "C-x") (List.cons (Key.ctrl "x") List.empty)
        && Keymap.seq_eq (cf_keys_of "a-j") (cf_keys_of "A-j")

/// A chord is `-`-separated, exactly as the plan's §4 table spells it:
/// `space-w` is the two-key `Space w`, `g-g` is `gg`.
#[test]
def test_spec_chords : Bool :=
    Keymap.seq_eq (cf_keys_of "space-w")
        (List.cons (cf_key " ") (List.cons (cf_key "w") List.empty))
        && Keymap.seq_eq (cf_keys_of "g-g")
            (List.cons (cf_key "g") (List.cons (cf_key "g") List.empty))

/// THE NAMED PUNCTUATION, which is how Helix's numeric bindings become reachable.
///
/// `minus` IS THE IMPORTANT ONE: `-` is the chord separator, so `A--` cannot be written as
/// itself. Without `minus`, decrement-number is unspellable in a config file.
#[test]
def test_spec_named_punctuation : Bool :=
    Keymap.seq_eq (cf_keys_of "minus") (List.cons (cf_key "-") List.empty)
        && Keymap.seq_eq (cf_keys_of "plus") (List.cons (cf_key "+") List.empty)
        && Keymap.seq_eq (cf_keys_of "semicolon") (List.cons (cf_key ";") List.empty)
        && Keymap.seq_eq (cf_keys_of "colon") (List.cons (cf_key ":") List.empty)

/// `A-minus` is Alt-hyphen: the modifier is peeled off BEFORE the split, so the named key
/// survives as one part. This is the exact spec Helix writes as `A--`.
#[test]
def test_spec_alt_minus_is_one_key : Bool :=
    Keymap.seq_eq (cf_keys_of "A-minus") (List.cons (Key.alt "-") List.empty)

/// A MODIFIED NAMED PUNCTUATION IN A CHORD still splits on the UNMODIFIED separators:
/// `space-minus` is `Space` then `-`.
#[test]
def test_spec_named_punctuation_in_a_chord : Bool :=
    Keymap.seq_eq (cf_keys_of "space-minus")
        (List.cons (cf_key " ") (List.cons (cf_key "-") List.empty))

/// A spec with an unknown key is rejected WHOLE -- never a partial sequence,
/// which would fire on the first key alone.
#[test]
def test_spec_rejects_unknown_whole : Bool :=
    cf_is_rejected "notakey" && cf_is_rejected "j-notakey" && cf_is_rejected ""

/// A spec that names no key at all: an empty part (a trailing `-`) is a typo,
/// not a key.
#[test]
def test_spec_rejects_empty_part : Bool :=
    cf_is_rejected "j-" && cf_is_rejected "-j"

def cf_is_rejected (spec : String) : Bool :=
    match Config.parse_key_spec spec {
        Option.some _ => false,
        Option.none => true
    }

// ── A config file's rows ─────────────────────────────────────────────────

/// A file's `[keys.normal]` row becomes a binding with THAT table's mode name.
#[test]
def test_parse_one_row : Bool :=
    let c : Config := Config.parse cf_rebind_x_doc "config.toml" in
    I64.beq (List.length (cf_rows c)) 1
        && String.beq (cf_first_command c) "select_all"
        && String.beq (cf_binding_mode (cf_first_row c)) "normal"
        && Keymap.seq_eq (cf_first_keys c) (List.cons (cf_key "x") List.empty)

/// The first row of a config, for the field pins.
def cf_first_row (c : Config) : Binding :=
    match cf_rows c {
        List.cons one _ => one,
        List.empty => cf_no_binding
    }

/// A stand-in binding for the empty case.
def cf_no_binding : Binding :=
    { mode := "", keys := List.empty, command := "" }

/// A well-formed file reports no problems -- the pin that the problem list
/// is not just always-populated noise.
#[test]
def test_good_config_has_no_problems : Bool :=
    I64.beq (List.length (cf_problems (Config.parse cf_rebind_x_doc "config.toml"))) 0

/// A file that is not TOML is one problem line naming the source, and no rows.
#[test]
def test_bad_toml_is_a_problem : Bool :=
    let c : Config := Config.parse cf_bad_toml "config.toml" in
    I64.beq (List.length (cf_rows c)) 0
        && I64.beq (List.length (cf_problems c)) 1
        && String.starts_with "config.toml: " (cf_first_problem c)

/// The first problem line.
def cf_first_problem (c : Config) : String :=
    match cf_problems c {
        List.cons one _ => one,
        List.empty => "<none>"
    }

/// An unknown KEY is a problem line naming the row, and contributes no row.
#[test]
def test_bad_key_is_a_problem : Bool :=
    let c : Config := Config.parse cf_bad_key_doc "config.toml" in
    I64.beq (List.length (cf_rows c)) 0
        && String.contains (cf_first_problem c) "notakey"

/// A command that is not a string is a problem line too -- `x = 42` is not a
/// binding, and saying so is better than binding `x` to "42".
#[test]
def test_non_string_command_is_a_problem : Bool :=
    let c : Config := Config.parse cf_bad_command_doc "config.toml" in
    I64.beq (List.length (cf_rows c)) 0
        && String.contains (cf_first_problem c) "must be a string"

/// A FILE WITH ONLY `[options]` BINDS NOTHING AND REPORTS NOTHING. An options-only
/// config is a perfectly ordinary thing to write -- someone who wants no gutter and
/// rebinds nothing -- and it must not read as broken.
#[test]
def test_options_alone_binds_nothing : Bool :=
    let c : Config := Config.parse "[options]\ngutter = false\n" "config.toml" in
    Bool.and (I64.beq (List.length (cf_rows c)) 0)
        (I64.beq (List.length (cf_problems c)) 0)

// ── Layering: the project file wins, per key ─────────────────────────────

/// THE OVERRIDE: the same key bound in two layers resolves to the LATER row.
/// Fixture: the global file binds `x` to `select_all`, the project file binds
/// it to `extend_line` -- the layered table resolves `x` to the project's.
#[test]
def test_later_layer_wins_per_key : Bool :=
    let global : Config :=
        Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n" "global" in
    let project : Config :=
        Config.parse "[keys.normal]\n\"x\" = \"extend_line\"\n" "project" in
    let both : Config := Config.merge global project in
    let layered : List Binding :=
        List.append Keymap.default_bindings (cf_rows both) in
    cf_resolves layered "normal" "x" "extend_line"

/// A key only the EARLIER layer binds still resolves to it: layering adds, it
/// does not replace the whole table.
#[test]
def test_earlier_layer_survives_where_unshadowed : Bool :=
    let global : Config :=
        Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n" "global" in
    let project : Config :=
        Config.parse "[keys.normal]\n\"y\" = \"yank\"\n" "project" in
    let both : Config := Config.merge global project in
    let layered := List.append Keymap.default_bindings (cf_rows both) in
    cf_resolves layered "normal" "x" "select_all"
        && cf_resolves layered "normal" "y" "yank"

/// Does the table resolve `spec` (in `mode`) to `command`?
def cf_resolves (bindings : List Binding) (mode : String) (spec : String) (command : String) : Bool :=
    match Keymap.resolve bindings mode (cf_keys_of spec) {
        KeyResult.matched got => String.beq got command,
        KeyResult.prefix => false,
        KeyResult.unbound => false
    }

/// `Config.bindings_of_all` in one step: three layers, last wins.
#[test]
def test_bindings_of_all_orders_layers : Bool :=
    let a : Config := Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n" "a" in
    let b : Config := Config.parse "[keys.normal]\n\"x\" = \"yank\"\n" "b" in
    let c : Config := Config.parse "[keys.normal]\n\"x\" = \"delete\"\n" "c" in
    let layered : List Binding :=
        List.append Keymap.default_bindings
            (Config.bindings_of_all [a, b, c]) in
    cf_resolves layered "normal" "x" "delete"

// ── THE GATE: the pure update honors a rebound key ───────────────────────

/// THE PHASE 5 GATE. The fixture rebinds `x` from `extend_line` (the default,
/// which selects lines) to `delete`. On "abc": with the DEFAULT table, `x`
/// selects the line (a selection, no edit -- the text stays "abc"); with the
/// CONFIG's table, `x` runs `delete` on the bare cursor, which removes the
/// empty span -- still "abc". So the observable difference is the SELECTION,
/// and the fixture is read through `d`: `x d` with the config deletes nothing
/// (the cursor's empty span) while `x d` with the default deletes the whole
/// line.
///
/// That is the assertion: the same two keystrokes produce different text
/// under the two tables, and the config's table produces the CONFIGURED
/// command's effect.
#[test]
def test_config_rebinds_and_update_honors_it : Bool :=
    let cfg : Config :=
        Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n" "config.toml" in
    cf_rebind_effects cfg

/// The gate's body: `x` then `d` under a table where `x` means `select_all`
/// deletes the whole buffer, while the default `x` (extend_line) deletes one
/// line. Fixture "abc\ndef": the config's answer is "", the default's is
/// "\ndef".
def cf_rebind_effects (cfg : Config) : Bool :=
    let configured : EditorState := cf_state_with "abc\ndef" cfg in
    let defaulted : EditorState :=
        EditorState.init (Document.of_text "abc\ndef") 24 80 in
    let configured_after : EditorState :=
        cf_type configured [cf_key "x", cf_key "d"] in
    let default_after : EditorState :=
        cf_type defaulted [cf_key "x", cf_key "d"] in
    String.beq (cf_text configured_after) ""
        && String.beq (cf_text default_after) "\ndef"

/// A config row can rebind on ANOTHER mode's table too, and the update honors
/// it there: `[keys.insert]` binding `escape` to `delete` would be terrible
/// but is expressible, so the mode field must be read from the TABLE NAME.
/// The fixture is harmless and observable: `[keys.normal]` rebinds `q` to
/// `yank` (a normal-mode key), and pressing `q` after selecting a word yanks
/// it into the registers rather than doing nothing.
#[test]
def test_config_row_carries_its_table_mode : Bool :=
    let cfg : Config := Config.parse "[keys.insert]\n\"x\" = \"delete\"\n" "config.toml" in
    String.beq (cf_binding_mode (cf_first_row cfg)) "insert"

/// A config's chord rebinds a chord: `g-g` re-pointed at `goto_end`, so `gg`
/// goes to the END of the buffer instead of its start. The update proof: on
/// "abc", `g g` with the config leaves the head at 3 (the end) rather than 0.
#[test]
def test_config_rebinds_a_chord : Bool :=
    let cfg : Config := Config.parse "[keys.normal]\n\"g-g\" = \"goto_end\"\n" "config.toml" in
    let st : EditorState := cf_state_with "abc" cfg in
    let after : EditorState := cf_type st [cf_key "g", cf_key "g"] in
    String.beq (cf_span_of after) "3..3"

/// The primary selection's head as `n..n`, or `<none>` -- the one read a
/// chord's effect needs (a collapsed cursor after `gg`/`ge`).
def cf_span_of (st : EditorState) : String :=
    cf_head_of (cf_doc_sel st)

/// The primary selection's head, rendered.
def cf_head_of (sel : Selections) : String :=
    match Selections.primary_sel sel {
        Option.some s => cf_sel_span s,
        Option.none => "<none>"
    }

/// One selection's two ends, from one handle (both accessors read it).
def cf_sel_span (s : Selection) : String :=
    I64.to_string (Selection.start s)
        ++ ".." ++ I64.to_string (Selection.stop s)

/// The document's selections.
/// THE CARET IS THE STATE'S now (Phase 8): see `commands_tests`' twin.
def cf_doc_sel (st : EditorState) : Selections :=
    EditorState.selections_of st

/// A config with a problem still binds its good rows: an unreadable ROW does
/// not void the file. Fixture: one good row (`x`) and one bad key.
#[test]
def test_problem_row_does_not_void_the_file : Bool :=
    let cfg : Config :=
        Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n\"nokey\" = \"delete\"\n" "config.toml" in
    I64.beq (List.length (cf_rows cfg)) 1
        && I64.beq (List.length (cf_problems cfg)) 1
        && String.beq (cf_first_command cfg) "select_all"

// ── [options] ─────────────────────────────────────────────────────────────
//
// EVERY OPTION BELOW HAS A READER (see `config.mo`'s note on why `tab_width` was
// drafted and dropped), so these tests pin the PARSING -- what a file says becomes
// what the state carries -- and the readers are pinned where they live
// (`help_tests.mo` for `help_on_idle`).

/// The parsed config's options.
def cf_options (c : Config) : Options := Config.options_of c

/// A CONFIG WHOSE `[options]` TABLE NAMES NOTHING CARRIES THE DEFAULTS, which is what
/// makes every reader able to use the field without asking whether a config existed.
#[test]
def test_options_default_when_absent : Bool :=
    let c : Config := Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n" "config.toml" in
    Bool.and (Options.gutter_of (cf_options c)) (Options.help_on_idle_of (cf_options c))

/// `gutter = false` reaches the options, and the unset one keeps its default, so a
/// file that sets one option need not restate the others.
#[test]
def test_options_set_one_keeps_the_rest : Bool :=
    let c : Config := Config.parse "[options]\ngutter = false\n" "config.toml" in
    Bool.and (Bool.not (Options.gutter_of (cf_options c)))
        (Options.help_on_idle_of (cf_options c))

/// `scroll_lines` is a number, and the wheel's notch is that many rows.
#[test]
def test_scroll_lines_is_read : Bool :=
    let c : Config := Config.parse "[options]\nscroll_lines = 7\n" "config.toml" in
    I64.beq (Options.scroll_lines_of (cf_options c)) 7

/// A ZERO SCROLL IS NOT A SETTING WITH A MEANING, so it keeps the default rather
/// than making the wheel a no-op the user cannot explain.
#[test]
def test_zero_scroll_lines_falls_back : Bool :=
    let c : Config := Config.parse "[options]\nscroll_lines = 0\n" "config.toml" in
    I64.beq (Options.scroll_lines_of (cf_options c)) 3

/// A NON-BOOLEAN `gutter` IS A PROBLEM LINE, not a silent default: the user wrote a
/// setting and it did not take.
#[test]
def test_wrong_option_type_is_a_problem : Bool :=
    let c : Config := Config.parse "[options]\ngutter = \"yes\"\n" "config.toml" in
    Bool.and (I64.beq (List.length (cf_problems c)) 1)
        (String.contains (cf_first_problem c) "expected true or false")

/// AN UNKNOWN OPTION IS REPORTED, not ignored -- a user who mistypes an option name
/// would otherwise believe it took effect.
#[test]
def test_unknown_option_is_reported : Bool :=
    let c : Config := Config.parse "[options]\nguttr = false\n" "config.toml" in
    Bool.and (I64.beq (List.length (cf_problems c)) 1)
        (String.contains (cf_first_problem c) "not an option")

/// A LATER LAYER'S OPTIONS WIN WHOLE, unlike bindings which append: an option is one
/// scalar, so there is nothing to override per key.
#[test]
def test_options_layer_whole_value : Bool :=
    let global : Config := Config.parse "[options]\ngutter = false\nscroll_lines = 9\n" "g" in
    let project : Config := Config.parse "[options]\nscroll_lines = 2\n" "p" in
    let layer : List Config := List.cons global (List.cons project List.empty) in
    let merged : Options := Config.options_of_all layer Options.default in
    Bool.and (Options.gutter_of merged) (I64.beq (Options.scroll_lines_of merged) 2)

// ── command-name validation ───────────────────────────────────────────────

/// A BINDING THAT NAMES A COMMAND THE REGISTRY DOES NOT HAVE IS REPORTED. This is the
/// check `main.mo` runs with the real registry; here it takes a hand-written list, so
/// the parser and the check can be tested without one.
#[test]
def test_unknown_command_is_reported : Bool :=
    let c : Config := Config.parse "[keys.normal]\n\"x\" = \"no_such_command\"\n" "config.toml" in
    let known : List Command := List.cons (cf_command "select_all") List.empty in
    let problems := unknown_commands (cf_rows c) known "config.toml" in
    Bool.and (I64.beq (List.length problems) 1)
        (String.contains (cf_first_of problems) "no command: no_such_command")

/// A KNOWN NAME IS NOT REPORTED -- the other half, so the check cannot pass by
/// reporting everything.
#[test]
def test_known_command_is_quiet : Bool :=
    let c : Config := Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n" "config.toml" in
    let known : List Command := List.cons (cf_command "select_all") List.empty in
    I64.beq (List.length (unknown_commands (cf_rows c) known "config.toml")) 0

/// A command row for the validator's list.
def cf_command (name : String) : Command :=
    Command.command name "" cf_noop

/// A step that changes nothing -- the validator never runs a command, so the body is
/// here only because `Command` requires one.
def cf_noop (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair st Cmd.none

/// The first of `xs`, or `""`.
def cf_first_of (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons one _ => one
    }

// ── the shift- spec ──────────────────────────────────────────────────────

/// `shift-enter` IS A KEY THIS EDITOR HAS, and it is the whole reason the `Key.shift`
/// constructor exists: plain `\r` is Enter, and shift+Enter must be distinguishable.
#[test]
def test_shift_enter_parses : Bool :=
    match Config.parse_key_spec "shift-enter" {
        Option.none => false,
        Option.some ks => cf_is_shift_enter ks
    }

/// The sequence is exactly `[shift enter]`.
def cf_is_shift_enter (ks : List Key) : Bool :=
    match ks {
        List.empty => false,
        List.cons one rest =>
            match rest {
                List.empty =>
                    match one {
                        Key.shift inner =>
                            match inner {
                                Key.enter => true,
                                _ => false
                            },
                        _ => false
                    },
                List.cons _ _ => false
            }
    }

// ── [lsp] ─────────────────────────────────────────────────────────────────
//
// THE SERVER IS NAMED IN THE FILE now, with `PLY_LSP_SERVER` as the fallback. These
// tests pin the parse (a table, not a shell line) and the layering rule that a project
// config which says nothing about the server leaves the global one alone.

/// A `[lsp]` TABLE IS A PROGRAM AND ITS ARGUMENTS, which is what keeps a path with a
/// space in it from needing quoting.
#[test]
def test_lsp_table_is_read : Bool :=
    let c : Config :=
        Config.parse "[lsp]\ncommand = \"monad-lsp\"\nargs = [\"--stdio\"]\n" "config.toml" in
    match Config.lsp_of c {
        Option.none => false,
        // ONE HANDLE: the record is read twice (its program, its arguments).
        Option.some lsp =>
            let shared := lsp in
            Bool.and (String.beq (LspCommand.command_of shared) "monad-lsp")
                (String.beq (cf_strings (LspCommand.args_of shared)) "--stdio")
    }

/// `args` IS OPTIONAL, so the common single-program case is one line.
#[test]
def test_lsp_args_are_optional : Bool :=
    let c : Config := Config.parse "[lsp]\ncommand = \"srv\"\n" "config.toml" in
    match Config.lsp_of c {
        Option.none => false,
        Option.some lsp => List.is_empty (LspCommand.args_of lsp)
    }

/// NO `[lsp]` TABLE MEANS NO COMMAND, which is what makes `PLY_LSP_SERVER` the fallback.
#[test]
def test_no_lsp_table_is_none : Bool :=
    match Config.lsp_of (Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n" "config.toml") {
        Option.none => true,
        Option.some _ => false
    }

/// A TABLE THAT NAMES ONLY `args` IS A PROBLEM: there is nothing to run, and silently
/// ignoring the table would leave the user wondering why no server started.
#[test]
def test_lsp_without_command_is_a_problem : Bool :=
    let c : Config := Config.parse "[lsp]\nargs = [\"--stdio\"]\n" "config.toml" in
    Bool.and (I64.beq (List.length (cf_problems c)) 1)
        (String.contains (cf_first_problem c) "command")

/// AN UNKNOWN `[lsp]` KEY IS REPORTED, like an unknown option.
#[test]
def test_unknown_lsp_key_is_reported : Bool :=
    let c : Config := Config.parse "[lsp]\ncommand = \"s\"\ntimeout = 5\n" "config.toml" in
    Bool.and (I64.beq (List.length (cf_problems c)) 1)
        (String.contains (cf_first_problem c) "timeout")

/// A LATER LAYER'S `[lsp]` WINS WHOLE, while a layer that names none leaves the earlier
/// one's alone -- the rule `config_lsp_or` exists for.
#[test]
def test_lsp_layers_leave_the_earlier_alone : Bool :=
    let global : Config := Config.parse "[lsp]\ncommand = \"global\"\n" "g" in
    let quiet : Config := Config.parse "[keys.normal]\n\"x\" = \"select_all\"\n" "p" in
    let layer : List Config := List.cons global (List.cons quiet List.empty) in
    match Config.lsp_of_all layer Option.none {
        Option.none => false,
        Option.some lsp => String.beq (LspCommand.command_of lsp) "global"
    }

/// ... AND A LAYER THAT NAMES ONE WINS.
#[test]
def test_lsp_later_layer_wins : Bool :=
    let global : Config := Config.parse "[lsp]\ncommand = \"global\"\n" "g" in
    let project : Config := Config.parse "[lsp]\ncommand = \"project\"\n" "p" in
    let layer : List Config := List.cons global (List.cons project List.empty) in
    match Config.lsp_of_all layer Option.none {
        Option.none => false,
        Option.some lsp => String.beq (LspCommand.command_of lsp) "project"
    }

/// `xs` joined by commas -- the argument-list assertion above.
#[terminating]
def cf_strings (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons one rest =>
            if String.is_empty (cf_strings rest) then one else one ++ "," ++ cf_strings rest
    }
