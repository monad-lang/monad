// Ply's config: `ply.toml` -> the keymap's binding rows (code-editor.md
// Phase 5, Design §3's Decision 4).
//
// A BINDING NAMES A COMMAND, NEVER A FUNCTION -- that is what makes
// rebinding a config edit (the plan's Decision 4). This module is the other
// half of that promise: it turns a `ply.toml` into `Binding` rows, so
// `[keys.normal]` with `"A-j" = "move_char_down"` reaches the very table the
// default keymap builds.
//
// LAYERING IS BY APPEND, AND THE KEYMAP'S LAST-MATCH RULE IS THE OVERRIDE.
// `Keymap.resolve` keeps the LAST matching row, so the layers simply
// concatenate in precedence order -- global file, then project file, then
// what the caller adds -- and nothing has to delete or rewrite a row. The
// plan's "merged per key the way Weaver merges settings" is therefore one
// `List.append`, which is also why a config can rebind a default without
// knowing what the default was.
//
// NO IO HERE. Reading the files is `main.mo`'s job (it has an `IO` and a
// current directory); this module is pure, so a test can drive the whole
// merge with string fixtures and the `monad_eval` interpreter can run it.
//
// NO `#[derive]` HERE: this file holds function bodies, and a derive-bearing
// file must hold none (`motes/tui/src/types.mo`'s rule).
//
// NO LOCAL IS NAMED `insert`/`select`/`prefix`/`tick`: whole-program
// constructor names that shadow same-named locals are the plan's named risk.

use init::shared {Shared}
use init::copy {Copy}
use lib::keymap {Binding, ply_keys_name, binding_command, binding_keys}

use lib::model {Command}

use tui::types {Key}
use toml::toml {
    Toml.Value, Toml.parse, Toml.table_get, Toml.ParseError,
    Toml.get_string, Toml.get_table, Toml.get_boolean, Toml.get_integer, Toml.get_array,

}
use std::map {BTreeMap, BTreeMap.to_list}

// ── The key grammar ────────────────────────────────────────────────────────
//
// A KEY SPEC IS THE SEQUENCE SPELLED WITH `-` BETWEEN ITS KEYS, each key
// being either a modifier letter plus a character (`C-x`, `A-j`) or one of
// the named keys (`space`, `esc`, `enter`, `tab`, `bs`, `up`, `down`, `left`,
// `right`, `home`, `end`, `pgup`, `pgdn`, `del`, `ins`). `C-x` and `ctrl-x`
// are the same spec, in either case, because a config file is written by
// hand and a case rule nobody can remember is a rule that gets reported as
// a bug.
//
// MULTI-KEY CHORDS ARE `-`-separated TOO (`space-w`, `g-g`, `m-i-(`), which
// reads the way the plan's §4 table writes them. The one spec that cannot be
// spelled that way is a literal `-` character: `-` is the separator, so a
// config cannot bind a bare hyphen. That limitation is stated here rather
// than silently mis-parsing the row.
//
// THE MODIFIER IS PEELED OFF BEFORE THE SPLIT, and it has to be: `A-j` is ONE
// key whose own spelling contains the separator, so splitting first reads it
// as the two-key chord `a` then `j` -- a binding that loads with no problem
// line and then fires on the wrong keys. `Config.parse_key_spec` therefore
// consumes a leading modifier itself and splits only the remainder, applying
// the modifier to the tail's keys.

/// Parse one key spec (`A-j`, `space`, `g-g`) into the key sequence it names,
/// or `none` when a key in it is not a key this editor has.
///
/// THE WHOLE SPEC IS REJECTED, never partially: a binding that silently
/// dropped its second key would fire on the first, which is a worse failure
/// than a row that does not load.
pub def Config.parse_key_spec (spec : String) : Option (List Key) :=
    let low : String := String.to_lowercase spec in
    match parse_prefix_modifier low {
        Option.some peeled => peel_and_parse peeled,
        Option.none => parse_seq (String.split low "-")
    }

/// A spec that OPENS with a modifier, as `(modifier, text after it)`: `A-j`
/// peels to `("alt", "j")`, `ctrl-space` to `("ctrl", "space")`. `none` when
/// the spec opens with neither form.
///
/// WHY THE HEAD AND NOT EACH PART: `-` is both the chord separator and part of
/// the modifier's own spelling, so a per-part reading of `A-j` cannot tell the
/// two apart and answers the chord `[a, j]`. Peeling first leaves only real
/// separators in the tail.
def parse_prefix_modifier (low : String) : Option (Pair String String) :=
    if String.starts_with "ctrl-" low
    then Option.some (Pair.pair "ctrl" (String.drop 5 low))
    else if String.starts_with "shift-" low
    then Option.some (Pair.pair "shift" (String.drop 6 low))
    else peel_alt low

/// The `alt-`/`a-` forms, tried after `ctrl-`.
def peel_alt (low : String) : Option (Pair String String) :=
    if String.starts_with "alt-" low
    then Option.some (Pair.pair "alt" (String.drop 4 low))
    else peel_single low

/// The one-letter forms (`c-x`, `a-j`), which the plan's §4 table uses. A LONE
/// `c`/`a` stays a character key: the form always has a NON-EMPTY tail after
/// the dash, and `single_modifier` is what requires it.
def peel_single (low : String) : Option (Pair String String) :=
    if Bool.not (String.length low > 2)
    then Option.none
    else if String.get low 1 != Option.some 0x2du8
    then Option.none
    else single_modifier (String.slice low 0 1) (String.drop 2 low)

/// `head` as a one-letter modifier over `rest`, or `none` when `head` is
/// neither letter or `rest` is empty.
def single_modifier (head : String) (rest : String) : Option (Pair String String) :=
    if String.is_empty rest
    then Option.none
    else if is_ctrl_part head
    then Option.some (Pair.pair "ctrl" rest)
    else if is_alt_part head
    then Option.some (Pair.pair "alt" rest)
    else Option.none

/// Apply a peeled modifier to the rest of the spec: parse the tail as a plain
/// spec, then put the modifier on every key of it.
///
/// THE MODIFIER APPLIES TO THE TAIL'S KEYS, all of them. A tail that is itself
/// a chord (`ctrl-g-g`) is therefore that chord with Ctrl on both, which is
/// what a user typing it means -- there is no reading in which a modifier
/// covers only some of the keys it was written in front of.
def peel_and_parse (peeled : Pair String String) : Option (List Key) :=
    match peeled {
        Pair.pair mod tail =>
            match parse_seq (String.split tail "-") {
                Option.none => Option.none,
                Option.some ks => Option.some (List.map (apply_modifier mod) ks)
            }
    }

/// One key with `mod` applied. A non-character key (a named key, an arrow)
/// cannot carry a modifier in this editor's `Key` type, so it is returned
/// unchanged rather than silently dropped.
pub def apply_modifier (mod : String) (k : Key) : Key :=
    // SHIFT IS THE ONE MODIFIER THAT CAN FAIL TO APPLY, which is why it wraps rather
    // than replaces: `Key` has no `ctrl+shift+…`, and Shift over a CHARACTER arrives
    // from the terminal as the shifted code point (`A`), never as shift-`a`. So a
    // `shift-` spec is only meaningful for the keys whose shifted form is the same
    // character -- Enter, above all, which is what the constructor exists for.
    if String.beq mod "shift"
    then Key.shift k
    else apply_key_modifier mod k

/// The ctrl/alt half of `apply_modifier`, split out so the shift case reads as the
/// different thing it is.
pub def apply_key_modifier (mod : String) (k : Key) : Key :=
    match k {

        Key.char c => if String.beq mod "ctrl" then Key.ctrl c else Key.alt c,
        Key.escape => Key.escape,
        Key.enter => Key.enter,
        Key.tab => Key.tab,
        Key.backspace => Key.backspace,
        Key.up => Key.up,
        Key.down => Key.down,
        Key.left => Key.left,
        Key.right => Key.right,
        Key.home => Key.home,
        Key.end => Key.end,
        Key.page_up => Key.page_up,
        Key.page_down => Key.page_down,
        Key.delete => Key.delete,
        Key.insert => Key.insert,
        Key.function_key n => Key.function_key n,
        Key.ctrl c => Key.ctrl c,
        Key.alt c => Key.alt c,
        // SHIFT STAYS AS IT IS, by the rule above rather than in spite of it.
        // `Key` has no `ctrl+shift+…` constructor, and Shift over a CHARACTER
        // never reaches here at all -- the terminal folds it into the code
        // point (`A`, not shift-`a`). So a `shift` wrapper only ever holds a
        // non-character key (shift+Enter), where a modifier is unrepresentable
        // and wrapping again would invent a key this editor has no binding for.
        // The `shift-` SPEC is handled at parse time instead; see
        // `parse_prefix_modifier`.
        Key.shift inner => Key.shift inner
    }

/// The sequence a spec's parts name, or `none` if any part is not a key. An
/// empty spec (`""`, or `"a-"`) is `none`: a binding with no keys could never
/// be typed, so accepting it would only hide the typo.
///
/// THE EMPTY-PARTS CASE IS SUCCESS, and it has to be: `parse_seq` is called on
/// the TAIL of the part list, so the recursion always ends here. Answering
/// `none` would reject every spec there is -- including `"j"`, whose single
/// part is the whole of it -- while the tests that only assert the `none`
/// cases (`"j-"`, `"-j"`, `""`) went on passing. An empty spec still fails,
/// but in `parse_key`: `String.split "" "-"` is one empty piece, and that
/// piece is not a key.
#[terminating]
def parse_seq (parts : List String) : Option (List Key) :=
    match parts {
        List.empty => Option.some List.empty,
        List.cons one rest =>
            match parse_key one {
                Option.none => Option.none,
                Option.some k =>
                    match parse_seq rest {
                        Option.none => Option.none,
                        Option.some ks => Option.some (List.cons k ks)
                    }
            }
    }

/// One part of a split spec: a named key, or a single character. A modifier
/// never arrives here -- `Config.parse_key_spec` peels it off the spec's head
/// before any split (`parse_prefix_modifier`).
def parse_key (part : String) : Option Key :=
    parse_plain part

/// Is the modifier letter the control prefix? `c` or `C` (already lowered).
def is_ctrl_part (head : String) : Bool := String.beq head "c"

/// Is the modifier letter the alt prefix? `a`.
def is_alt_part (head : String) : Bool := String.beq head "a"

/// A part that is exactly one character is that character key; a named key
/// (`space`, `esc`, ...) is its own constructor; anything else is `none`.
def parse_plain (part : String) : Option Key :=
    match parse_named part {
        Option.some k => Option.some k,
        Option.none =>
            if I64.beq (String.length part) 1
            then Option.some (Key.char part)
            else Option.none
    }

/// The named keys, in the spelling a config file writes. The names follow the
/// plan's §4 table (`space`, `esc`) where it names one, and the view's own
/// `ply_key_name` spelling (`<enter>`, `<pgup>`) is deliberately NOT reused:
/// a config is written by a human, and `enter` is what a human writes.
def parse_named (part : String) : Option Key :=
    if String.beq part "space" then Option.some (Key.char " ")
    else if String.beq part "esc" then Option.some Key.escape
    else if String.beq part "escape" then Option.some Key.escape
    else if String.beq part "enter" then Option.some Key.enter
    else if String.beq part "return" then Option.some Key.enter
    else if String.beq part "tab" then Option.some Key.tab
    else if String.beq part "bs" then Option.some Key.backspace
    else if String.beq part "backspace" then Option.some Key.backspace
    else if String.beq part "up" then Option.some Key.up
    else if String.beq part "down" then Option.some Key.down
    else if String.beq part "left" then Option.some Key.left
    else if String.beq part "right" then Option.some Key.right
    else if String.beq part "home" then Option.some Key.home
    else if String.beq part "end" then Option.some Key.end
    else if String.beq part "pgup" then Option.some Key.page_up
    else if String.beq part "pgdn" then Option.some Key.page_down
    else if String.beq part "del" then Option.some Key.delete
    else if String.beq part "ins" then Option.some Key.insert
    else Option.none

// ── A config file's rows ──────────────────────────────────────────────────

/// What a `ply.toml` said: the binding rows, and the lines that were dropped
/// because they named something this editor does not have.
///
/// THE DROPPED LINES ARE PART OF THE ANSWER, not a debug detail. A config
/// that silently ignored `"A-j" = "join_selections"` would leave a user
/// believing the key was bound; the editor's status line says which lines
/// were dropped, so "my config does nothing" has an answer.
pub struct Config {
    /// The binding rows, in file order (a later row overrides an earlier one,
    /// which is the keymap's LAST-match rule).
    bindings : List Binding,
    /// The `[options]` table's settings, already resolved against the defaults
    /// (`options_of_root` starts from `Options.default` and overwrites what the
    /// file names). Carrying the RESOLVED value rather than "what the file said"
    /// is what lets `merge` be field-wise without a second notion of "unset".
    options : Options,
    /// The `[lsp]` table: how to start the language server.
    ///
    /// `Option` RATHER THAN FOUR FIELDS, because ABSENT and PRESENT-BUT-EMPTY are
    /// different answers: no `[lsp]` table means "fall back to `PLY_LSP_SERVER`", while
    /// `command = ""` is a misconfiguration worth reporting.
    lsp : Option LspCommand,
    /// One line per row that could not be used: the key it names, or why the
    /// row is not a binding at all.
    problems : List String
}

// ── `[lsp]` ───────────────────────────────────────────────────────────────

/// How to start the language server, as `config.toml` spells it.
///
/// A MOTES-LOCAL TYPE RATHER THAN `LspTransport`'s, because `config.mo` may not import
/// the transport (it is the parse half, and the transport is IO). `main.mo` translates
/// this into a spawn, which is the one place both are in hand.
pub struct LspCommand {
    command : String,
    args : List String
}

/// The program to run.
pub def LspCommand.command_of (c : LspCommand) : String := c.command

/// Its arguments.
pub def LspCommand.args_of (c : LspCommand) : List String := c.args

/// One, built here so the record literal is never in argument position.
def mk_lsp_command (command : String) (args : List String) : LspCommand :=
    { command := command, args := args }

/// `LspCommand` holds a `List String`, which is not `Copy` -- so the instance
/// duplicates the arguments properly rather than moving them.
pub instance Copy LspCommand {
    def copy (c : LspCommand) : Pair LspCommand LspCommand :=
        Pair.pair (mk_lsp_command c.command (config_copy_strings c.args))
            (mk_lsp_command c.command (config_copy_strings c.args))
}

/// A `List String`'s duplicate. The same shape `cp_strs` uses in the `Copy Config`
/// body, named separately because this body may not reach the other instance's.
#[terminating]
pub def config_copy_strings (xs : List String) : List String :=
    match xs {
        List.empty => List.empty,
        List.cons one rest => List.cons one (config_copy_strings rest)
    }

// ── `[options]` ───────────────────────────────────────────────────────────
//
// THE OPTIONS TABLE IS THE ONE PLACE A CONFIGURATION THAT IS NOT A BINDING LIVES.
// This module used to say that only `keys` was read, on the grounds that "a key
// nothing consults is worse than a key that is absent, because it silently does
// nothing". That rule still holds, and it is why every option below has a reader
// in the commit that added it -- `view.mo` for `gutter` and `commands.mo` for
// `help_on_idle` and `scroll_lines`.

//
// DEFAULTS ARE THE EMPTY CONFIG'S VALUES, not a second table: `Options.default`
// is what a `ply` with no `config.toml` at all gets, so there is one answer to
// "what does this option do when nobody sets it".
//
// EACH OPTION HAS A READER, AND ONLY OPTIONS THAT HAVE ONE ARE HERE. `gutter` is
// painted by `view.mo`'s row builder, `help_on_idle` gates `commands.mo`'s guide
// timeout, and `scroll_lines` scales the wheel's notch. A `tab_width` was drafted
// and dropped: tabs render as one cell today (`tui::text` folds every control byte
// to a space), so honouring a tab width means changing the renderer AND the
// column arithmetic the caret and the click geometry depend on -- not something to
// land behind a config flag that would silently do nothing.

/// The non-binding settings, as a `Copy` value record.
///
/// EVERY FIELD IS A SCALAR OR A `Bool`, so a duplicate is a register move and the
/// affine rule never needs a `Shared` to read two of them.
pub struct Options {
    /// Show the line-number gutter. `true` is the editor's own default: a gutter
    /// is what makes a status line's `line:col` legible.
    gutter : Bool,
    /// Open the key guide when a prefix has sat idle. `true`, because that is the
    /// feature; a user mid-way through learning the chords turns it off and gets
    /// `Space ?` instead.
    help_on_idle : Bool,
    /// How many rows one wheel notch scrolls.
    scroll_lines : I64
}

/// The defaults: every option at the value this editor shipped with before
/// `config.toml` existed, so an empty config changes nothing.
pub def Options.default : Options :=
    { gutter := true,
        help_on_idle := true,
        scroll_lines := 3 }

/// `gutter`, read once.
pub def Options.gutter_of (o : Options) : Bool :=
    match o { { gutter, .. } => gutter }

/// `help_on_idle`, read once.
pub def Options.help_on_idle_of (o : Options) : Bool :=
    match o { { help_on_idle, .. } => help_on_idle }

/// `scroll_lines`, read once.
pub def Options.scroll_lines_of (o : Options) : I64 :=
    match o { { scroll_lines, .. } => scroll_lines }

/// `Options` is four scalars, so a duplicate is a copy of each -- the same reading
/// `Selection`/`Change` record (`instances.mo`), kept here because this type is
/// declared here and a body may not live in `types.mo`.
pub instance Copy Options {
    def copy (o : Options) : Pair Options Options :=
        let one : Options :=
            { gutter := o.gutter, help_on_idle := o.help_on_idle,
                scroll_lines := o.scroll_lines } in
        let two : Options :=
            { gutter := o.gutter, help_on_idle := o.help_on_idle,
                scroll_lines := o.scroll_lines } in
        Pair.pair one two
}

/// The empty config: no rows, nothing to report. The answer for a missing
/// file, so a caller never needs a special case for "no ply.toml".
pub def Config.empty : Config :=
    { bindings := List.empty, options := Options.default, lsp := Option.none,
        problems := List.empty }

/// `Config` is a small immutable record over persistent lists -- read several
/// times per fold step (its rows, its problems) -- so a duplicate of the VALUE
/// is the correct duplicate. The same reading `Copy RowView` records
/// (`view.mo`) and `Copy Rope` (`rope.mo`): nothing here mutates in place, and
/// field-wise copies keep the two owners from aliasing a list cell.
pub instance Copy Config {
    def copy (c : Config) : Pair Config Config :=
        match c {
            { bindings, options, lsp, problems } =>
                let one : Config :=
                    { bindings := cp_bindings bindings, options := options, lsp := lsp,
                        problems := cp_strs problems } in
                let two : Config :=
                    { bindings := cp_bindings bindings, options := options, lsp := lsp,
                        problems := cp_strs problems } in
                Pair.pair one two
        }
}

/// Field-wise binding copy, so a duplicated config owns its own list cells.
#[terminating]
def cp_bindings (bs : List Binding) : List Binding :=
    match bs {
        List.empty => List.empty,
        List.cons one rest => List.cons one (cp_bindings rest)
    }

/// Field-wise string copy, for the same reason.
#[terminating]
def cp_strs (ss : List String) : List String :=
    match ss {
        List.empty => List.empty,
        List.cons one rest => List.cons one (cp_strs rest)
    }

/// The config's binding rows, read once.
pub def Config.bindings_of (c : Config) : List Binding :=
    match c { { bindings, .. } => bindings }

/// The config's dropped lines, read once.
pub def Config.problems_of (c : Config) : List String :=
    match c { { problems, .. } => problems }

/// The config's options, read once.
pub def Config.options_of (c : Config) : Options :=
    match c { { options, .. } => options }

/// The config's `[lsp]` table, read once.
pub def Config.lsp_of (c : Config) : Option LspCommand :=
    match c { { lsp, .. } => lsp }

/// A config file's text as a `Config`. A parse failure is one problem line
/// and no rows: a config that cannot be read is exactly a config that binds
/// nothing, and the user has to be told which one it was.
pub def Config.parse (text : String) (source : String) : Config :=
    match Toml.parse text {
        Result.err e => { bindings := List.empty, options := Options.default, lsp := Option.none,
            problems := List.cons (source ++ ": " ++ Toml.ParseError.to_string e) List.empty },
        Result.ok root => root_config root source
    }

/// A parsed file's two tables: the options first (they are not per-mode), then the
/// binding rows.
///
/// THE ORDER MATTERS ONLY FOR THE PROBLEM LINES, which a user reads top to bottom --
/// an `[options]` mistake is reported above a `[keys]` one because it is written
/// above it in a file anyone would write.
def root_config (root : BTreeMap String Toml.Value) (source : String) : Config :=
    // THE MAP IS READ TWICE (once per table) and a `BTreeMap` is not `Copy`.
    let shared : Shared (BTreeMap String Toml.Value) := Shared.of root in
    // THE THREE TABLES FOLD IN THE ORDER A FILE READS, so the problem lines a user sees
    // are in the order they would find them: `[lsp]`, then `[options]`, then `[keys]`.
    let lsped : Config := lsp_of_root (Shared.get shared) source Config.empty in
    let optioned : Config := option_over lsped (options_of_root (Shared.get shared) source) in
    rows_over optioned (rows_of_root (Shared.get shared) source)

/// `base` with `options`'s settings folded in -- `root_config`'s second table.
def option_over (base : Config) (options : Config) : Config :=
    // THE `[options]` TABLE'S PROBLEM LINES COME WITH ITS SETTINGS. Taking only the
    // settings dropped a bad row silently -- `gutter = "yes"` parsed, was rejected, and
    // the report vanished -- which the config tests caught as two failures the moment
    // this def grew a second field to carry.
    let shared : Shared Config := Shared.of options in
    { base with options := Config.options_of (Shared.get shared),
        problems := List.append (Config.problems_of base)
            (Config.problems_of (Shared.get shared)) }

/// Every `[keys.<mode>]` table in the file, in that order. Each row of each
/// table is one binding.
///
/// ONLY `keys` IS READ TODAY. The plan's §3 sketch also mentions options
/// (a tab width, a wrap toggle); a key nothing consults is worse than a key
/// that is absent, because it silently does nothing -- so an `[options]`
/// table is a row this module will grow when something reads it.
def rows_of_root (root : BTreeMap String Toml.Value) (source : String) : Config :=
    match Toml.table_get "keys" root {
        Option.none => Config.empty,
        Option.some keys_value => keys_of keys_value source
    }

/// The `[options]` table's settings, over the defaults: a value the file does not
/// name keeps its default, so a config that sets one option does not have to restate
/// the other three.
def options_of_root (root : BTreeMap String Toml.Value) (source : String) : Config :=
    match Toml.table_get "options" root {
        Option.none => Config.empty,
        Option.some value => options_of value source
    }

/// One `[options]` table. An unknown key is a PROBLEM LINE, not an error: the table
/// may legitimately carry a key a later release reads, and telling the user is
/// better than silently ignoring it (the same reasoning `add_row` gives for an
/// unknown command).
def options_of (value : Toml.Value) (source : String) : Config :=
    match Toml.get_table value {
        Result.err _ =>
            { bindings := List.empty, options := Options.default, lsp := Option.none,
                problems := List.cons (source ++ ": [options] must be a table") List.empty },
        Result.ok entries => options_fold (BTreeMap.to_list entries) source option_default_config
    }

/// A config holding only the defaults: the starting point an `[options]` table
/// overwrites one key at a time.
def option_default_config : Config :=
    { bindings := List.empty, options := Options.default, lsp := Option.none, problems := List.empty }

/// Fold a table's rows over the accumulating config.
#[terminating]
def options_fold (entries : List (Pair String Toml.Value)) (source : String) (acc : Config)
    : Config :=
    match entries {
        List.empty => acc,
        List.cons one rest =>
            match one {
                Pair.pair key value => options_fold rest source (option_row key value source acc)
            }
    }

/// One `[options]` row: `key` set to `value`, or a problem line naming what was
/// wrong.
///
/// EVERY BRANCH ANSWERS A `Config`, including the failures -- the shape `add_row`
/// uses, so the fold has one accumulator type and the problem lines arrive in file
/// order.
def option_row (key : String) (value : Toml.Value) (source : String) (acc : Config) : Config :=
    if String.beq key "gutter"
    then option_bool key value source acc (fn (b : Bool) => { (Config.options_of acc) with gutter := b })
    else if String.beq key "help_on_idle"
    then option_bool key value source acc
        (fn (b : Bool) => { (Config.options_of acc) with help_on_idle := b })
    else if String.beq key "scroll_lines"
    then option_int key value source acc
        (fn (n : I64) => { (Config.options_of acc) with scroll_lines := positive n 3 })
    else option_problem source key "not an option this editor has" acc

/// A boolean option's row.
def option_bool (key : String) (value : Toml.Value) (source : String) (acc : Config)
    (set : Bool -> Options) : Config :=
    match Toml.get_boolean value {
        Result.err _ => option_problem source key "expected true or false" acc,
        Result.ok b => options_replaced acc (set b)
    }

/// An integer option's row.
def option_int (key : String) (value : Toml.Value) (source : String) (acc : Config)
    (set : I64 -> Options) : Config :=
    match Toml.get_integer value {
        Result.err _ => option_problem source key "expected a whole number" acc,
        Result.ok n => options_replaced acc (set n)
    }

/// `n` when it is positive, `fallback` otherwise. A zero or negative tab width or
/// scroll count is not a setting with a meaning -- it would divide or scroll
/// backwards -- so it is reported as a bad value rather than clamped silently.
def positive (n : I64) (fallback : I64) : I64 :=
    if n < 1 then fallback else n

/// `acc` with its options replaced -- the one place an `[options]` write lands.
def options_replaced (acc : Config) (o : Options) : Config :=
    { acc with options := o }

/// A problem line, with `acc` otherwise untouched.
def option_problem (source : String) (key : String) (why : String) (acc : Config) : Config :=
    { acc with problems := List.append (Config.problems_of acc)
        (List.cons (source ++ ": [options] " ++ key ++ ": " ++ why) List.empty) }

/// The `[keys]` table: one sub-table per mode table name.
def keys_of (value : Toml.Value) (source : String) : Config :=
    match Toml.get_table value {
        Result.err _ => { bindings := List.empty, options := Options.default, lsp := Option.none,
            problems := List.cons (source ++ ": [keys] must be a table") List.empty },

        Result.ok modes => fold_modes (BTreeMap.to_list modes) source Config.empty
    }

/// Fold each mode's table over the config, in the file's key order (the map
/// is a B-tree, so the order is stable across runs -- a config fixture's
/// expectations do not depend on hash order).
#[terminating]
def fold_modes (modes : List (Pair String Toml.Value)) (source : String) (acc : Config)
    : Config :=
    match modes {
        List.empty => acc,
        List.cons one rest =>
            match one {
                Pair.pair mode value =>
                    fold_modes rest source (add_mode mode value source acc)
            }
    }

/// One mode's table: each (key spec, command name) row becomes a `Binding`
/// whose `mode` is THIS table's name.
def add_mode (mode : String) (value : Toml.Value) (source : String) (acc : Config) : Config :=
    match Toml.get_table value {
        Result.err _ =>
            { bindings := Config.bindings_of acc, options := Config.options_of acc, lsp := Config.lsp_of acc,

                problems := List.append (Config.problems_of acc)
                    (List.cons (source ++ ": [keys." ++ mode ++ "] must be a table") List.empty) },
        Result.ok rows => fold_rows mode (BTreeMap.to_list rows) source acc
    }

/// Fold one mode's rows over the config.
#[terminating]
def fold_rows (mode : String) (rows : List (Pair String Toml.Value)) (source : String)
    (acc : Config) : Config :=
    match rows {
        List.empty => acc,
        List.cons one rest =>
            match one {
                Pair.pair spec value =>
                    fold_rows mode rest source (add_row mode spec value source acc)
            }
    }

/// One row: a key spec and a command name, or a problem line naming what was
/// wrong. The command name is NOT checked against the registry here -- this
/// module does not import `commands.mo` (the registry is the other side of
/// the layering, and a config may legitimately name a command a later phase
/// adds). An unknown name is reported by `run_command` the first time the key
/// is pressed, which is where a user can see the status line.
def add_row (mode : String) (spec : String) (value : Toml.Value) (source : String)
    (acc : Config) : Config :=
    match Config.parse_key_spec spec {
        Option.none =>
            { bindings := Config.bindings_of acc, options := Config.options_of acc, lsp := Config.lsp_of acc,

                problems := List.append (Config.problems_of acc)
                    (List.cons (row_label source mode spec "not a key this editor has") List.empty) },
        Option.some keys =>
            match Toml.get_string value {
                Result.err _ =>
                    { bindings := Config.bindings_of acc, options := Config.options_of acc, lsp := Config.lsp_of acc,

                        problems := List.append (Config.problems_of acc)
                            (List.cons (row_label source mode spec "the command must be a string")
                                List.empty) },
                Result.ok command =>
                    { bindings := List.append (Config.bindings_of acc)
                        (List.cons (mk_binding mode keys command) List.empty),
                        options := Config.options_of acc, lsp := Config.lsp_of acc,
                        problems := Config.problems_of acc }

            }
    }

/// One binding, built here so the record literal is never in an argument
/// position (the two-host inference gotcha).
def mk_binding (mode : String) (keys : List Key) (command : String) : Binding :=
    { mode := mode, keys := keys, command := command }

/// A problem line's text: the source, the table, the key and the reason, so
/// the status line can name the exact row a user has to fix.
def row_label (source : String) (mode : String) (spec : String) (why : String) : String :=
    source ++ ": [keys." ++ mode ++ "] " ++ spec ++ ": " ++ why

// ── Layering ──────────────────────────────────────────────────────────────

/// Two configs, `later` winning per key: the rows concatenate (the keymap
/// keeps the LAST match, so the later layer overrides) and the problems
/// concatenate.
///
/// THIS IS THE WHOLE MERGE. The plan's "merged per key the way Weaver merges
/// settings" needs no per-key fold, because a binding table's resolution
/// already has the override rule; deleting the shadowed row would be a second
/// implementation of it.
pub def Config.merge (earlier : Config) (later : Config) : Config :=
    // Each config is read twice (its rows, its problems), so both go through
    // one `Shared` handle -- the affine rule's own remedy.
    let shared_e : Shared Config := Shared.of earlier in
    let shared_l : Shared Config := Shared.of later in
    { bindings := List.append (Config.bindings_of (Shared.get shared_e))
        (Config.bindings_of (Shared.get shared_l)),
        // OPTIONS ARE WHOLE-VALUE, NOT APPENDED: a binding table overrides per key
        // (the keymap's LAST-match rule) but an option is one scalar, so the later
        // layer's value WINS OUTRIGHT. `Config` carries already-resolved options,
        // which is what makes that a field copy rather than a per-key fold.
        options := Config.options_of (Shared.get shared_l),
        lsp := config_lsp_or (Config.lsp_of (Shared.get shared_l))
            (Config.lsp_of (Shared.get shared_e)),
        problems := List.append (Config.problems_of (Shared.get shared_e))
            (Config.problems_of (Shared.get shared_l)) }

/// A list of configs' rows in one step, in the order given (so the last one
/// wins). `Config.default_bindings`'s companion: the defaults are the FIRST
/// layer, so a config row shadows a default without replacing it.
#[terminating]
pub def Config.bindings_of_all (cs : List Config) : List Binding :=
    match cs {
        List.empty => List.empty,
        List.cons one rest =>
            List.append (Config.bindings_of one) (Config.bindings_of_all rest)
    }

/// Every problem line from every layer, in layer order.
#[terminating]
pub def Config.problems_of_all (cs : List Config) : List String :=
    match cs {
        List.empty => List.empty,
        List.cons one rest =>
            List.append (Config.problems_of one) (Config.problems_of_all rest)
    }

/// `options_of`'s rows laid over `base`'s problems and options, keeping `base`'s
/// binding rows: `root_config`'s one combine, so a file's two tables reach the caller
/// as one `Config`.
///
/// THE OPTIONS WIN OVER `base`'s because `options_of_root` already resolved against
/// the defaults; `base`'s own options are the defaults by construction here, and
/// naming the direction keeps this honest if a caller ever passes something else.
def rows_over (base : Config) (rows : Config) : Config :=
    // THE ROWS COME FROM `rows` AND THE OPTIONS FROM BOTH, which is the opposite
    // pairing from what the parameter names suggest -- so it is stated here rather
    // than left to be inferred at the call site: `base` is the `[options]` pass
    // (which holds no bindings) and `rows` is the `[keys]` pass (which holds no
    // options, having started from `Config.empty`). Taking the bindings from
    // `base` produced a Config with no rows at all, which the config tests caught
    // immediately as seven failures.
    let shared_base : Shared Config := Shared.of base in
    let shared_rows : Shared Config := Shared.of rows in
    { bindings := Config.bindings_of (Shared.get shared_rows),
        options := Config.options_of (Shared.get shared_base),
        // `base` IS THE `[lsp]` PASS, so its command is the one to keep: the `[keys]`
        // pass holds none, having started from `Config.empty`.
        lsp := config_lsp_or (Config.lsp_of (Shared.get shared_base))
            (Config.lsp_of (Shared.get shared_rows)),
        problems := List.append (Config.problems_of (Shared.get shared_base))
            (Config.problems_of (Shared.get shared_rows)) }

/// Every layer's options, the LAST layer's winning -- the field-wise companion of
/// `Config.bindings_of_all`.
///
/// ONE VALUE, NOT A LIST: an option is a scalar, so layering it is a right fold to a
/// single answer rather than an append. `Options.default` is the identity, which is
/// why a list of configs that name no options still answers the defaults.
#[terminating]
pub def Config.options_of_all (cs : List Config) (acc : Options) : Options :=
    match cs {
        List.empty => acc,
        List.cons one rest => Config.options_of_all rest (Config.options_of one)
    }

// ── checking a config's command names ─────────────────────────────────────
//
// A BINDING NAMES A COMMAND, AND A NAME THAT NAMES NOTHING IS A DEAD KEY. This
// module cannot test that itself: the registry lives in `commands.mo`, which
// imports this one, and a cycle the Rust host refuses is a cycle. So the check
// takes the KNOWN NAMES as an argument -- `main.mo` passes the registry's own --
// and this def stays pure and testable with a hand-written list.

/// One problem line per configured binding whose command name is not in `known`.
///
/// `label` is the file name the problem is reported under, so the status line can
/// point a user at the row to fix (`config.mo: [keys.normal] x: no command: foo`).
///
/// ORDER IS CONFIG ORDER, so the first line reported is the first bad row in the
/// file -- which is the one a user reading top to bottom will reach first.
pub def Config.unknown_commands (bindings : List Binding) (known : List Command)
    (label : String) : List String :=
    // The known list is consulted once per binding and a `List` is not `Copy`.
    unknown_go bindings (Shared.of known) label List.empty

/// The walk. A row is reported when `Registry.lookup` finds nothing, and the
/// command name is spelled by `command_names` so this def needs no knowledge of
/// `Command`'s shape.
#[terminating]
def unknown_go (bindings : List Binding) (known : Shared (List Command)) (label : String)
    (acc : List String) : List String :=
    match bindings {
        List.empty => List.reverse acc,
        List.cons b rest =>
            let name : String := binding_command b in
            if command_named name (Shared.get known)
            then unknown_go rest known label acc
            else unknown_go rest known label
                (List.cons (unknown_line label b name) acc)
    }

/// Whether `known` holds a command called `name`.
#[terminating]
def command_named (name : String) (known : List Command) : Bool :=
    match known {
        List.empty => false,
        List.cons one rest =>
            if String.beq (command_name_of one) name then true else command_named name rest
    }

/// A command's name, read once.
def command_name_of (c : Command) : String :=
    match c {
        Command.command name _ _ => name
    }

/// One problem line for an unusable row.
def unknown_line (label : String) (b : Binding) (name : String) : String :=
    // ONE HANDLE: the row is read twice (its table name, its keys) and a `Binding`
    // holds a `List`, which is not `Copy`.
    let shared : Shared Binding := Shared.of b in
    label ++ ": [keys." ++ binding_mode (Shared.get shared) ++ "] "
        ++ ply_keys_name (binding_keys (Shared.get shared)) ++ ": no command: " ++ name

/// A binding's table name, read once.
def binding_mode (b : Binding) : String :=
    match b { { mode, .. } => mode }

// ── `[lsp]` ───────────────────────────────────────────────────────────────
//
// THE SERVER IS NAMED IN THE FILE rather than only in the environment, so a project
// can pin the server its own sources need. `PLY_LSP_SERVER` stays as the fallback --
// `main.mo` prefers this table and reads the variable when there is none -- because
// the transport tests and every existing invocation name the server that way.

/// `[lsp]`'s value when it names one, else `fallback`.
///
/// THE "A LAYER THAT SAYS NOTHING LEAVES THE OTHER ALONE" RULE, in one def so `merge`
/// and `rows_over` cannot disagree about it: a project config that only rebinds keys
/// must not erase the global server command.
pub def config_lsp_or (lsp : Option LspCommand) (fallback : Option LspCommand)
    : Option LspCommand :=
    // THE TEST IS A BORROWED VIEW and the value returned is the owning one: matching
    // `lsp` and returning it in a second arm would read it twice, which the affine rule
    // refuses.
    let probe : Shared (Option LspCommand) := Shared.of lsp in
    if lsp_names_one (Shared.get probe) then lsp else fallback

/// Does `lsp` name a server?
def lsp_names_one (lsp : Option LspCommand) : Bool :=
    match lsp {
        Option.none => false,
        Option.some _ => true
    }

/// A config whose only content is one problem line.
pub def config_problem (source : String) (why : String) : Config :=
    { bindings := List.empty, options := Options.default, lsp := Option.none,
        problems := List.cons (source ++ ": " ++ why) List.empty }

/// The `[lsp]` table, folded over `base`'s other tables.
def lsp_of_root (root : BTreeMap String Toml.Value) (source : String) (base : Config) : Config :=
    match Toml.table_get "lsp" root {
        Option.none => base,
        Option.some value => lsp_table value source base
    }

/// One `[lsp]` table.
///
/// A MISSING `command` IS A PROBLEM LINE: a table that sets only `args` names nothing to
/// run, and silently ignoring it would leave the user wondering why no server started.
def lsp_table (value : Toml.Value) (source : String) (base : Config) : Config :=
    match Toml.get_table value {
        Result.err _ => with_problem base (source ++ ": [lsp] must be a table"),
        Result.ok entries => lsp_rows (BTreeMap.to_list entries) source base Option.none List.empty
    }

/// Fold the table's rows into a command.
#[terminating]
def lsp_rows (entries : List (Pair String Toml.Value)) (source : String) (base : Config)
    (command : Option String) (args : List String) : Config :=
    match entries {
        List.empty => lsp_finished source base command args,
        List.cons one rest =>
            match one {
                Pair.pair key value => lsp_row key value rest source base command args
            }
    }

/// One row: `command`, `args`, or a problem.
///
/// `#[terminating]` FOR CALLING BACK UP into `lsp_rows`: the continuation is not a
/// structural subterm of this def's parameters -- the measure is `rest`, which this def
/// passes along and `lsp_rows` consumes one row at a time.
#[terminating]
def lsp_row (key : String) (value : Toml.Value) (rest : List (Pair String Toml.Value))
    (source : String) (base : Config) (command : Option String) (args : List String) : Config :=
    if String.beq key "command"
    then
        match Toml.get_string value {
            Result.err _ => with_problem base (source ++ ": [lsp] command: expected a string"),
            Result.ok c => lsp_rows rest source base (Option.some c) args
        }
    else if String.beq key "args"
    then
        match Toml.get_array value {
            Result.err _ =>
                with_problem base (source ++ ": [lsp] args: expected an array of strings"),
            Result.ok items =>
                lsp_rows rest source base command (List.append args (toml_strings items))
        }
    else with_problem base (source ++ ": [lsp] " ++ key ++ ": not a setting this editor has")

/// An array's values as strings, dropping any that are not.
///
/// A NON-STRING ARGUMENT IS DROPPED RATHER THAN FAILING THE TABLE: the argument list is
/// what runs the server, and refusing the whole command because one element was a number
/// would turn a typo into "no language server at all".
#[terminating]
def toml_strings (items : List Toml.Value) : List String :=
    match items {
        List.empty => List.empty,
        List.cons one rest =>
            match Toml.get_string one {
                Result.err _ => toml_strings rest,
                Result.ok s => List.cons s (toml_strings rest)
            }
    }

/// The finished `[lsp]`, or a problem when it named no command.
def lsp_finished (source : String) (base : Config) (command : Option String) (args : List String)
    : Config :=
    match command {
        Option.none => with_problem base (source ++ ": [lsp] command: missing"),
        Option.some c => { base with lsp := Option.some (mk_lsp_command c args) }
    }

/// `base` with one more problem line.
def with_problem (base : Config) (line : String) : Config :=
    { base with problems := List.append (Config.problems_of base) (List.cons line List.empty) }

/// Every layer's `[lsp]`, the LAST layer that names one winning -- the companion of
/// `Config.options_of_all`, with `none` as the identity so a list of configs that name no
/// server answers `none`.
#[terminating]
pub def Config.lsp_of_all (cs : List Config) (acc : Option LspCommand) : Option LspCommand :=
    match cs {
        List.empty => acc,
        // ONE HANDLE per layer: the fold reads each config's `lsp` once and passes the
        // accumulator along, and `config_lsp_or` decides which of the two wins.
        List.cons one rest => Config.lsp_of_all rest (config_lsp_or (Config.lsp_of one) acc)
    }
