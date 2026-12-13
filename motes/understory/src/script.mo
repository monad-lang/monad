/// The script stage: run a page's script through canebrake, read the DOM operations it
/// declared, and apply them as a pure document transition.
///
/// `plans/library-ideas/javascript-engine.md` S7.1 fixes this boundary. Understory's S0
/// invariant is that a frame is a PURE function of `(Document, List Stylesheet, Viewport)`;
/// a script that mutated a document in place would make that false, so a script does not
/// mutate -- it declares, and the engine applies the declaration:
///
///     source --canebrake--> CbStop      (no IO: the interpreter is total)
///            --emit--------> List DomOp  (a value, `dom_ops.mo`)
///            --apply-------> Document    (pure, `dom_ops.mo`)
///            --frame-------> EngineFrame (pure, S0)
///
/// WHY THE SCRIPT'S OUTPUT IS THE OP LANGUAGE. Canebrake has no DOM and by design will not
/// get one: it supplies a host SEAM (a native registry) and lets its embedder say what a
/// node is. Its seam today is `CbHost` -- closures for stdout, stderr, stdin, the clock and
/// a fuel budget -- and stdout is the one that can carry a page's intent without teaching
/// the engine what a document is. So a page's script prints a line-oriented op script and
/// this module reads it.
///
/// That is a minimal binding and it is deliberately the SHAPE the plan describes: the ops
/// are already a data type, so when canebrake grows a `CbDomOp`-emitting native the change
/// is to produce `DomOp` values another way, not to move the boundary. What it buys today
/// is that the whole path -- script source to changed document -- is executable and tested.
///
/// THE OP FORMAT. One op per line, blank lines ignored:
///
///     create <parent> <tag> [name=value ...]
///     text <parent> <text...>
///     set_attrs <node> [name=value ...]
///     set_text <node> <text...>
///     remove <node>
///
/// Keys are spelled `arena:index` (`DomOp.render_key`'s spelling, so a diagnostic and an op
/// agree). The text of `text`/`set_text` is the REST of the line, spaces included -- a text
/// run's content is the one argument that legitimately contains them. A line that does not
/// parse is REPORTED rather than skipped: a browser that silently dropped a malformed
/// operation would present a document the page never asked for, and the page's author would
/// have nothing to look at.
use std::parse {Parse.i64}
use lib::types {Attr, Document, NodeKey, NodeKey.of}
use lib::dom_ops {
    DomOp, DomOpError, DomOpError.render, ScriptEffect, ScriptEffect.of, apply_effect,
}
use canebrake {
    CbError, CbError.render, CbProgram, CbRunOut, cb_compile_pure, cb_run_pure, CbStop,
}

/// A script the engine could not run, and why.
///
/// A closed sum so a caller can tell "the page's script is bad" from "the page's op stream is
/// bad": both are the PAGE's fault, and neither may take the engine down. A browser does not
/// stop being a browser because a script threw.
pub type ScriptError {
    /// Canebrake could not compile it, it threw, it trapped, or it ran out of fuel.
    script_failed (detail : String),
    /// A line of the op stream did not parse.
    script_bad_op (line : String) (detail : String),
    /// An op named a node the document does not have, or a text op hit an element.
    script_bad_apply (detail : String),
}

pub def ScriptError.render (e : ScriptError) : String :=
    match e {
        ScriptError.script_failed detail => String.concat "script: " detail,
        ScriptError.script_bad_op line detail =>
            String.concat "script op: " (String.concat detail (String.concat " in: " line)),
        ScriptError.script_bad_apply detail => String.concat "script apply: " detail,
    }

/// Run `source` and apply what it declared to `d`.
///
/// PURE, and that is the load-bearing part: `cb_run_pure` is the interpreter without a host's
/// writers, so no stage here has `IO` in its type and none can break S0. A page's script can
/// run inside a `frame` call, on any fiber, and the result is a value like any other.
///
/// A script that fails to compile, throws or runs out of fuel yields an ERROR and, for a
/// throw, still applies whatever ops it declared before it threw -- a browser does that, and
/// it is why the stop is read for its output rather than only for its verdict.
pub def run_script (source : String) (fuel : I64) (d : Document)
    : Result ScriptError Document :=
    match cb_compile_pure source {
        Result.err e => Result.err (ScriptError.script_failed (CbError.render e)),
        Result.ok program => run_program program fuel d,
    }

/// Run an already-compiled program and apply its ops.
def run_program (program : CbProgram) (fuel : I64) (d : Document)
    : Result ScriptError Document :=
    // The stop is read from the SAME `CbRunOut` as the printed lines, and `CbRunOut` is affine,
    // so the verdict is taken first and the lines are taken inside the same destructuring.
    verdict_of (cb_run_pure program fuel) d

/// A run's verdict and its printed lines, applied to `d`.
///
/// THE VERDICT COMES FIRST, and that ordering is the point: a script that ran out of fuel or
/// threw has NOT told the page's story, so its error is reported rather than its (partial) op
/// list applied. The one case that still applies ops is `cb_trapped`, which is an ENGINE
/// fault rather than the page's -- and even there the error is returned alongside, so a
/// caller cannot mistake a trapped script for a successful one.
///
/// (An earlier version ignored the stop entirely and applied whatever had been printed, which
/// made a runaway script look like a clean run -- exactly the bug this shape prevents.)
def verdict_of (ran : CbRunOut) (d : Document) : Result ScriptError Document :=
    match ran {
        { stop, printed } => stop_verdict stop printed d,
    }

/// `stop`'s verdict: apply `printed`'s ops, or report why the script did not finish.
def stop_verdict (stop : CbStop) (printed : String) (d : Document) : Result ScriptError Document :=
    match stop {
        CbStop.cb_halted _value => apply_printed (lines_of printed) d,
        CbStop.cb_trapped msg => Result.err (ScriptError.script_failed (String.concat "trap: " msg)),
        CbStop.cb_out_of_fuel => Result.err (ScriptError.script_failed "out of fuel"),
        CbStop.cb_threw value => Result.err (ScriptError.script_failed "uncaught throw"),
    }

/// Parse `printed` and apply it. A script that threw still reaches this through the caller's
/// choice to ignore the verdict; `run_program` does not.
def apply_printed (printed : List String) (d : Document) : Result ScriptError Document :=
    match parse_effect printed {
        Result.err e => Result.err e,
        Result.ok effect =>
            match apply_effect d effect {
                Result.err e => Result.err (ScriptError.script_bad_apply (DomOpError.render e)),
                Result.ok applied => Result.ok applied,
            },
    }

/// A script's captured output as lines.
///
/// `String.split` on a single newline, and that is exact rather than approximate: the
/// interpreter terminates every captured line itself (`heap.mo`'s output builder), so the
/// text is already line-shaped and a trailing newline yields one empty final element that
/// `parse_line` ignores as blank.
def lines_of (text : String) : List String :=
    String.split text "\n"

// ═══ The op language ═══

/// An op stream, or the first line that did not parse.
pub def parse_effect (lines : List String) : Result ScriptError ScriptEffect :=
    parse_ops lines List.empty

/// Fold the lines into ops left to right, so a malformed line is reported in SOURCE ORDER
/// with every earlier line already parsed. The accumulator is reversed on the way out rather
/// than appended per line, which would be quadratic in a long stream.
#[terminating]
def parse_ops (lines : List String) (acc : List DomOp) : Result ScriptError ScriptEffect :=
    match lines {
        List.empty => Result.ok (ScriptEffect.of (reverse_ops acc List.empty)),
        List.cons line rest => parse_step line rest acc,
    }

/// One line's contribution to the fold.
///
/// A separate def rather than a nested `match` on `Result (Option DomOp)`: the checker does
/// not handle a `match` on one type variable's `Result` inside another's (AGENTS.md's
/// "match on two different type variables"), and flattening is also the shape that reads
/// best -- a blank line, an error, and an op are three answers, not a two-level test.
#[terminating]
def parse_step (line : String) (rest : List String) (acc : List DomOp)
    : Result ScriptError ScriptEffect :=
    match parse_line line {
        Result.err e => Result.err e,
        Result.ok parsed => parse_parsed parsed rest acc,
    }

/// `parsed` is `none` for a blank line (neither an op nor an error: a `console.log ""` is an
/// ordinary thing for a script to do).
#[terminating]
def parse_parsed (parsed : Option DomOp) (rest : List String) (acc : List DomOp)
    : Result ScriptError ScriptEffect :=
    match parsed {
        Option.none => parse_ops rest acc,
        Option.some op => parse_ops rest (List.cons op acc),
    }

#[terminating]
def reverse_ops (ops : List DomOp) (acc : List DomOp) : List DomOp :=
    match ops {
        List.empty => acc,
        List.cons head rest => reverse_ops rest (List.cons head acc),
    }

/// One line, or `none` when it is blank.
def parse_line (line : String) : Result ScriptError (Option DomOp) :=
    match words_of line {
        List.empty => Result.ok Option.none,
        List.cons verb rest => parse_verb verb rest line,
    }

def parse_verb (verb : String) (rest : List String) (line : String)
    : Result ScriptError (Option DomOp) :=
    if String.beq verb "create"
    then parse_create rest line
    else parse_verb_more verb rest line

def parse_verb_more (verb : String) (rest : List String) (line : String)
    : Result ScriptError (Option DomOp) :=
    if String.beq verb "text"
    then parse_text rest line
    else parse_verb_rest verb rest line

def parse_verb_rest (verb : String) (rest : List String) (line : String)
    : Result ScriptError (Option DomOp) :=
    if String.beq verb "set_attrs"
    then parse_set_attrs rest line
    else parse_verb_last verb rest line

def parse_verb_last (verb : String) (rest : List String) (line : String)
    : Result ScriptError (Option DomOp) :=
    if String.beq verb "set_text"
    then parse_set_text rest line
    else parse_verb_remove verb rest line

def parse_verb_remove (verb : String) (rest : List String) (line : String)
    : Result ScriptError (Option DomOp) :=
    if String.beq verb "remove"
    then parse_remove rest line
    else Result.err (ScriptError.script_bad_op line (String.concat "unknown verb " verb))

/// `create <parent> <tag> [name=value ...]`.
def parse_create (rest : List String) (line : String) : Result ScriptError (Option DomOp) :=
    match rest {
        List.cons parent rest2 => parse_create_tag parent rest2 line,
        List.empty => Result.err (ScriptError.script_bad_op line "create needs a parent"),
    }

def parse_create_tag (parent : String) (rest : List String) (line : String)
    : Result ScriptError (Option DomOp) :=
    match rest {
        List.cons tag rest2 => keyed parent line (fn (key : NodeKey) =>
            DomOp.dom_create_element key tag (attrs_of rest2)),
        List.empty => Result.err (ScriptError.script_bad_op line "create needs a tag"),
    }

/// `text <parent> <text...>`.
def parse_text (rest : List String) (line : String) : Result ScriptError (Option DomOp) :=
    match rest {
        List.cons parent rest2 => keyed parent line (fn (key : NodeKey) =>
            DomOp.dom_create_text key (unwords rest2)),
        List.empty => Result.err (ScriptError.script_bad_op line "text needs a parent"),
    }

/// `set_attrs <node> [name=value ...]`.
def parse_set_attrs (rest : List String) (line : String) : Result ScriptError (Option DomOp) :=
    match rest {
        List.cons node rest2 => keyed node line (fn (key : NodeKey) =>
            DomOp.dom_set_attrs key (attrs_of rest2)),
        List.empty => Result.err (ScriptError.script_bad_op line "set_attrs needs a node"),
    }

/// `set_text <node> <text...>`.
def parse_set_text (rest : List String) (line : String) : Result ScriptError (Option DomOp) :=
    match rest {
        List.cons node rest2 => keyed node line (fn (key : NodeKey) =>
            DomOp.dom_set_text key (unwords rest2)),
        List.empty => Result.err (ScriptError.script_bad_op line "set_text needs a node"),
    }

/// `remove <node>`.
def parse_remove (rest : List String) (line : String) : Result ScriptError (Option DomOp) :=
    match rest {
        List.cons node _rest2 => keyed node line (fn (key : NodeKey) => DomOp.dom_remove key),
        List.empty => Result.err (ScriptError.script_bad_op line "remove needs a node"),
    }

// ═══ Lexing a line ═══

/// A line split on runs of spaces and tabs, empty pieces dropped.
///
/// Split, then flatten: `words_of` is only ever asked "what are the tokens", so an empty
/// piece carries no information and dropping it here is what makes `create   a  b` the same
/// op as `create a b`.
def words_of (line : String) : List String :=
    keep_nonempty (split_ws line (String.split line " "))

/// `line`'s pieces, with tab-separated pieces split again.
#[terminating]
def split_ws (line : String) (pieces : List String) : List String :=
    match pieces {
        List.empty => List.empty,
        List.cons piece rest =>
            List.append (String.split piece "\t") (split_ws line rest),
    }

/// The non-empty pieces of `pieces`.
def keep_nonempty (pieces : List String) : List String :=
    match pieces {
        List.empty => List.empty,
        List.cons piece rest => keep_or_skip piece (keep_nonempty rest),
    }

def keep_or_skip (piece : String) (rest : List String) : List String :=
    if String.beq piece "" then rest else List.cons piece rest

/// `pieces` joined with single spaces -- the text of a `text`/`set_text` op.
def unwords (pieces : List String) : String :=
    unwords_go pieces ""

#[terminating]
def unwords_go (pieces : List String) (acc : String) : String :=
    match pieces {
        List.empty => acc,
        List.cons piece rest =>
            if String.beq acc ""
            then unwords_go rest piece
            else unwords_go rest (String.concat acc (String.concat " " piece)),
    }

/// `name=value` pieces as attributes; a piece with no `=` is a boolean attribute, which is
/// `Attr`'s `Option.none` value (the same distinction `Html.Attr` and `style.mo`'s
/// `pairs_of` make).
#[terminating]
def attrs_of (pieces : List String) : List Attr :=
    match pieces {
        List.empty => List.empty,
        List.cons piece rest => List.cons (attr_of piece) (attrs_of rest),
    }

def attr_of (piece : String) : Attr :=
    attr_of_split (split_once piece)

/// A `name`/`value` pair, split and not yet an `Attr`.
pub struct Split {
    name : String,
    value : Option String,
}

/// Split `s` at its first `=`, or a boolean attribute.
def split_once (s : String) : Split :=
    split_at_eq s 0i64

/// `pair`'s halves as an `Attr` -- two FIELDS of one record, which is one use of the value
/// (`Pair` would be two uses, and is affine).
def attr_of_split (pair : Split) : Attr :=
    match pair {
        { name, value } => Attr.of_value name value,
    }

#[terminating]
def split_at_eq (s : String) (i : I64) : Split :=
    if I64.beq i (String.length s)
    then { name := s, value := Option.none }
    else split_at_eq_at s i (String.beq (String.slice s i 1i64) "=")

#[terminating]
def split_at_eq_at (s : String) (i : I64) (is_eq : Bool) : Split :=
    if is_eq
    then
        { name := String.slice s 0i64 i,
            value := Option.some
                (String.slice s (I64.add i 1i64) (I64.sub (String.length s) (I64.add i 1i64))) }
    else split_at_eq s (I64.add i 1i64)

/// A key as the op language spells it, `arena:index`; `none` when the text is not one.
def parse_key (text : String) : Option NodeKey :=
    match split_at_eq_key text {
        Option.none => Option.none,
        Option.some pair => key_of_pair pair,
    }

/// `(arena, index)` text, split at its colon.
def split_at_eq_key (text : String) : Option SplitKey :=
    split_at_colon text 0i64

/// A key split at its colon, not yet numbers.
pub struct SplitKey {
    arena_text : String,
    index_text : String,
}

#[terminating]
def split_at_colon (text : String) (i : I64) : Option SplitKey :=
    if I64.beq i (String.length text)
    then Option.none
    else
        if String.beq (String.slice text i 1i64) ":"
        then
            Option.some
                { arena_text := String.slice text 0i64 i,
                    index_text := String.slice text (I64.add i 1i64)
                        (I64.sub (String.length text) (I64.add i 1i64)) }
        else split_at_colon text (I64.add i 1i64)

/// A parsed `arena:index` pair as a key, or `none` when either half is not a number.
///
/// The two halves go through a helper rather than a nested `match` on two `Option I64`s,
/// which is the same checker limitation `parse_step` dodges.
def key_of_pair (pair : SplitKey) : Option NodeKey :=
    match pair {
        { arena_text, index_text } =>
            match Parse.i64 arena_text {
                Option.none => Option.none,
                Option.some arena => key_with_arena arena index_text,
            },
    }

def key_with_arena (arena : I64) (index_text : String) : Option NodeKey :=
    match Parse.i64 index_text {
        Option.none => Option.none,
        Option.some index => Option.some (NodeKey.of arena index),
    }

/// Run `f` on the key `text` names, or report a bad key.
def keyed (text : String) (line : String) (f : NodeKey -> DomOp)
    : Result ScriptError (Option DomOp) :=
    match parse_key text {
        Option.none => Result.err (ScriptError.script_bad_op line (String.concat "bad key " text)),
        Option.some key => Result.ok (Option.some (f key)),
    }
