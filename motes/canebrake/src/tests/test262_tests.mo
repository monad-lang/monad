/// The Test262 harness's frontmatter parser (Phase 2.5): the four keys that
/// change how a case runs, in both the flow and the block list forms, the
/// negative mapping, and the prose keys the parser must ignore.
use canebrake::test262 {CbFm, cb_fm_parse, cb_fm_text}
use std::list {}

/// Parse a source's frontmatter.
def fm_of (source : String) : CbFm := cb_fm_parse (cb_fm_text source)

/// List equality for the assertions.
#[terminating]
def list_eq (a : List String) (b : List String) : Bool :=
    match a {
        List.empty => list_eq_empty b,
        List.cons h rest => list_eq_cons h rest b,
    }

def list_eq_empty (b : List String) : Bool :=
    match b {
        List.empty => true,
        List.cons _ _ => false,
    }

#[terminating]
def list_eq_cons (h : String) (rest : List String) (b : List String) : Bool :=
    match b {
        List.empty => false,
        List.cons h2 rest2 =>
            if String.beq h h2 then list_eq rest rest2 else false,
    }

/// Option String equality.
def opt_eq (a : Option String) (b : Option String) : Bool :=
    match a {
        Option.none => opt_eq_none b,
        Option.some x => opt_eq_some x b,
    }

def opt_eq_none (b : Option String) : Bool :=
    match b {
        Option.none => true,
        Option.some _ => false,
    }

def opt_eq_some (x : String) (b : Option String) : Bool :=
    match b {
        Option.none => false,
        Option.some y => String.beq x y,
    }

/// A flow-list frontmatter: every key on one line.
#[test]
def test_fm_flow_lists : Bool :=
    match fm_of "/*---\nflags: [onlyStrict]\nincludes: [assert.js, sta.js]\nfeatures: [arrow-function]\n---*/\nvar x = 1;" {
        { flags, includes, features, neg_phase, neg_type } =>
            Bool.and (list_eq flags ["onlyStrict"])
                (Bool.and (list_eq includes ["assert.js", "sta.js"])
                    (Bool.and (list_eq features ["arrow-function"])
                        (Bool.and (opt_eq neg_phase Option.none) (opt_eq neg_type Option.none)))),
    }

/// A block-list frontmatter: `- item` lines under an empty key.
#[test]
def test_fm_block_lists : Bool :=
    match fm_of "/*---\nincludes:\n  - assert.js\n  - sta.js\nflags:\n  - noStrict\n---*/\n1;" {
        { flags, includes, features, neg_phase, neg_type } =>
            Bool.and (list_eq includes ["assert.js", "sta.js"])
                (Bool.and (list_eq flags ["noStrict"])
                    (Bool.and (list_eq features List.empty)
                        (opt_eq neg_phase Option.none))),
    }

/// The negative mapping: phase and type as indented sub-keys.
#[test]
def test_fm_negative : Bool :=
    match fm_of "/*---\nnegative:\n  phase: parse\n  type: SyntaxError\n---*/\nvar x = ;" {
        { flags, includes, features, neg_phase, neg_type } =>
            Bool.and (opt_eq neg_phase (Option.some "parse"))
                (Bool.and (opt_eq neg_type (Option.some "SyntaxError"))
                    (list_eq flags List.empty)),
    }

/// A file with no frontmatter parses to all-empty fields.
#[test]
def test_fm_absent : Bool :=
    match fm_of "var x = 1;" {
        { flags, includes, features, neg_phase, neg_type } =>
            Bool.and (list_eq flags List.empty)
                (Bool.and (list_eq includes List.empty)
                    (Bool.and (list_eq features List.empty)
                        (Bool.and (opt_eq neg_phase Option.none) (opt_eq neg_type Option.none)))),
    }

/// Prose keys are ignored, including a block scalar whose content looks
/// like a list item -- the mode resets at every top-level key, so the
/// indented `- not a list item` line under `info: |` must not leak into
/// any list.
#[test]
def test_fm_prose_ignored : Bool :=
    match fm_of "/*---\ndescription: some prose\ninfo: |\n  line one\n  - not a list item\nflags: [raw]\n---*/\n1;" {
        { flags, includes, features, neg_phase, neg_type } =>
            Bool.and (list_eq flags ["raw"])
                (Bool.and (list_eq includes List.empty)
                    (Bool.and (list_eq features List.empty)
                        (opt_eq neg_type Option.none))),
    }

/// A frontmatter that is never closed yields no keys rather than a crash.
#[test]
def test_fm_unterminated : Bool :=
    match fm_of "/*---\nflags: [raw]\nvar x = 1;" {
        { flags, includes, features, neg_phase, neg_type } =>
            Bool.and (list_eq flags List.empty) (list_eq includes List.empty),
    }
