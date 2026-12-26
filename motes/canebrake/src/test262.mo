/// The Test262 harness (plans/library-ideas/javascript-engine.md §8 layer 3,
/// Phase 2.5): run a directory of test262 cases through the engine and
/// report per-directory pass/fail/skip counts.
///
/// The corpus is vendored as a pinned submodule at
/// `fixtures/canebrake/test262` (upstream commit recorded in the plan); this
/// module is the runner. `canebrake test262 DIR [--limit N] [--fuel N]
/// [--harness DIR]` walks DIR (the test262 `test/` directory), runs every
/// case, and prints one machine-readable `RESULT <dir> <pass> <fail> <skip>`
/// line per top-level directory plus a TOTAL line, so a gate script can
/// assert floors on the pass counts.
///
/// What a case's verdict means, honestly scoped for Phase 2.5:
///
/// - SKIP, with a reason: the case names a flag the engine refuses (module,
///   async, generators), a feature on the in-mote skip list, a missing
///   harness include, or -- the self-maintaining case -- a construct the
///   PARSER refuses by name (exit 7). The engine's own refusal message
///   becomes the reason, so the skip list shrinks by itself as phases land.
/// - PASS: the case ran clean, or it expects a parse-phase error and the
///   compile failed, or it expects a runtime throw and the thrown error
///   object's `name` matches the expected type.
/// - FAIL: everything else, with a reason. A low pass count at Phase 2.5 is
///   expected; the plan grades the number on being measured and monotone,
///   not on being large.
///
/// Deviations from the full test262 harness, recorded rather than hidden:
/// the YAML frontmatter parser reads only the four keys that change how a
/// case runs (flags, includes, features, negative) and ignores the prose
/// keys; `negative` runtime cases compare the thrown error's `name` but not
/// its message; and `raw`/`onlyStrict`/`noStrict` flags do not change how a
/// case is run (the engine has one strictness mode per source text).
use std::io {IO.println, IO.read_file, IO.list_dir, IO.is_dir}
use std::stream {StreamError}
use std::path {Path, Path.file_name}
use std::list {}
use init::shared {Shared, Shared.read_with}
use lib::error {CbError, CbError.exit_code, CbError.message}
use lib::pipeline {cb_compile_pure, CbProgram, CbProgram.script}
use lib::interp {cb_interp_script, CbExit, CbExit.threw, CbExit.out_of_fuel, CbExit.broke, CbExit.store}
use lib::value {CbVal}
use lib::string {CbStr, CbStr.to_units, cb_text_of_units}
use lib::realm {cb_get_prop}

// ─── the verdict ───

/// The verdict for one case.
pub type CbVerdict {
    cb_pass,
    cb_fail (reason : String),
    cb_skip (reason : String),
}

/// The walk's carried state: counts, cases run, and failure lines printed
/// (bounded, so a large directory does not flood the report).
pub struct CbWalk {
    pass : I64,
    fail : I64,
    skip : I64,
    ran : I64,
    printed : I64,
}

pub instance Copy CbWalk {
    def copy (w : CbWalk) : Pair CbWalk CbWalk := Pair.pair w w
}

pub def cb_walk_zero : CbWalk :=
    { pass := 0i64, fail := 0i64, skip := 0i64, ran := 0i64, printed := 0i64 }

// ─── the frontmatter ───

/// The four frontmatter keys that change how a case runs. The prose keys
/// (description, info, esid) are ignored.
pub struct CbFm {
    flags : List String,
    includes : List String,
    features : List String,
    neg_phase : Option String,
    neg_type : Option String,
}

pub def cb_fm_empty : CbFm :=
    { flags := List.empty, includes := List.empty, features := List.empty,
        neg_phase := Option.none, neg_type := Option.none }

/// The text between the first `/*---` and the following `---*/`, or "" when
/// the file carries no frontmatter. test262 puts the YAML block in the
/// file's first multiline comment; copyright lines before it are ordinary
/// line comments.
def cb_fm_text (source : String) : String :=
    match String.index_of source "/*---" {
        Option.none => "",
        Option.some start => cb_fm_text_from (String.drop (start + 5i64) source),
    }

def cb_fm_text_from (rest : String) : String :=
    match String.index_of rest "---*/" {
        Option.none => "",
        Option.some stop => String.slice rest 0i64 stop,
    }

/// Parse the frontmatter text into the four keys the harness reads.
pub def cb_fm_parse (text : String) : CbFm :=
    cb_fm_lines (String.split text "\n") cb_fm_empty 0i64

/// `mode`: 0 none, 1 flags, 2 includes, 3 features, 4 negative. A block
/// list's `- item` lines extend the mode's key; a top-level key line resets
/// the mode, which is also what ends a `key: |` block scalar's content.
#[terminating]
def cb_fm_lines (lines : List String) (fm : CbFm) (mode : I64) : CbFm :=
    match lines {
        List.empty => fm,
        List.cons line rest => cb_fm_line line rest fm mode,
    }

#[terminating]
def cb_fm_line (line : String) (rest : List String) (fm : CbFm) (mode : I64) : CbFm :=
    let trimmed := String.trim line in
    if String.is_empty trimmed then cb_fm_lines rest fm mode
    else if String.starts_with "#" trimmed then cb_fm_lines rest fm mode
    else if cb_indented line then cb_fm_indented trimmed rest fm mode
    else cb_fm_top trimmed rest fm

/// Whether the line begins with a space or tab (a continuation line).
def cb_indented (line : String) : Bool :=
    let b := String.byte_at line 0i64 in
    Bool.or (I64.beq b 32i64) (I64.beq b 9i64)

/// A top-level key line: reset the mode, then pick up the keys we read.
#[terminating]
def cb_fm_top (trimmed : String) (rest : List String) (fm : CbFm) : CbFm :=
    if String.starts_with "flags:" trimmed then
        cb_fm_key rest fm 1i64 (cb_fm_value trimmed "flags:")
    else if String.starts_with "includes:" trimmed then
        cb_fm_key rest fm 2i64 (cb_fm_value trimmed "includes:")
    else if String.starts_with "features:" trimmed then
        cb_fm_key rest fm 3i64 (cb_fm_value trimmed "features:")
    else if String.starts_with "negative:" trimmed then
        cb_fm_lines rest fm 4i64
    else cb_fm_lines rest fm 0i64

/// A list key's value: a flow list `[a, b]` completes on the line; an empty
/// value means a block list follows, so the mode stays open for `- item`
/// lines.
#[terminating]
def cb_fm_key (rest : List String) (fm : CbFm) (which : I64) (value : String) : CbFm :=
    if String.starts_with "[" value then
        cb_fm_lines rest (cb_fm_set_list fm which (cb_fm_flow value)) 0i64
    else if String.is_empty value then cb_fm_lines rest fm which
    else cb_fm_lines rest fm 0i64

/// The value after `key:` on a (trimmed) line.
def cb_fm_value (line : String) (key : String) : String :=
    String.trim (String.drop (String.length key + 1i64) line)

/// `[a, b]` as a list of trimmed items; anything else as empty.
def cb_fm_flow (value : String) : List String :=
    if Bool.and (String.starts_with "[" value) (String.ends_with value "]") then
        cb_fm_flow_items (String.slice value 1i64 (String.length value - 2i64))
    else List.empty

def cb_fm_flow_items (inner : String) : List String :=
    if String.is_empty (String.trim inner) then List.empty
    else List.map (fn (item : String) => String.trim item) (String.split inner ",")

/// An indented line: a `- item` extending a block list, a `negative:`
/// sub-key, or content to ignore.
#[terminating]
def cb_fm_indented (trimmed : String) (rest : List String) (fm : CbFm) (mode : I64) : CbFm :=
    if I64.beq mode 4i64 then cb_fm_negative_line trimmed rest fm
    else if I64.beq mode 0i64 then cb_fm_lines rest fm mode
    else cb_fm_list_item trimmed rest fm mode

#[terminating]
def cb_fm_list_item (trimmed : String) (rest : List String) (fm : CbFm) (mode : I64) : CbFm :=
    if String.starts_with "-" trimmed then
        let item := String.trim (String.drop 1i64 trimmed) in
        cb_fm_lines rest (cb_fm_add_item fm mode item) mode
    else cb_fm_lines rest fm 0i64

#[terminating]
def cb_fm_negative_line (trimmed : String) (rest : List String) (fm : CbFm) : CbFm :=
    if String.starts_with "phase:" trimmed then
        cb_fm_lines rest (cb_fm_set_neg fm 1i64 (cb_fm_value trimmed "phase:")) 4i64
    else if String.starts_with "type:" trimmed then
        cb_fm_lines rest (cb_fm_set_neg fm 2i64 (cb_fm_value trimmed "type:")) 4i64
    else cb_fm_lines rest fm 4i64

/// Set a list field, destructuring once so the affine rule sees one use.
def cb_fm_set_list (fm : CbFm) (which : I64) (items : List String) : CbFm :=
    match fm {
        { flags, includes, features, neg_phase, neg_type } =>
            cb_fm_set_list_pick which items flags includes features neg_phase neg_type,
    }

def cb_fm_set_list_pick (which : I64) (items : List String) (flags : List String)
    (includes : List String) (features : List String) (neg_phase : Option String)
    (neg_type : Option String) : CbFm :=
    if I64.beq which 1i64 then
        { flags := items, includes := includes, features := features,
            neg_phase := neg_phase, neg_type := neg_type }
    else if I64.beq which 2i64 then
        { flags := flags, includes := items, features := features,
            neg_phase := neg_phase, neg_type := neg_type }
    else
        { flags := flags, includes := includes, features := items,
            neg_phase := neg_phase, neg_type := neg_type }

/// Append one block-list item to the mode's field.
def cb_fm_add_item (fm : CbFm) (mode : I64) (item : String) : CbFm :=
    match fm {
        { flags, includes, features, neg_phase, neg_type } =>
            cb_fm_add_item_pick mode item flags includes features neg_phase neg_type,
    }

def cb_fm_add_item_pick (mode : I64) (item : String) (flags : List String)
    (includes : List String) (features : List String) (neg_phase : Option String)
    (neg_type : Option String) : CbFm :=
    if I64.beq mode 1i64 then
        { flags := List.append flags [item], includes := includes, features := features,
            neg_phase := neg_phase, neg_type := neg_type }
    else if I64.beq mode 2i64 then
        { flags := flags, includes := List.append includes [item], features := features,
            neg_phase := neg_phase, neg_type := neg_type }
    else
        { flags := flags, includes := includes, features := List.append features [item],
            neg_phase := neg_phase, neg_type := neg_type }

/// Set a `negative:` sub-key.
def cb_fm_set_neg (fm : CbFm) (which : I64) (value : String) : CbFm :=
    match fm {
        { flags, includes, features, neg_phase, neg_type } =>
            cb_fm_set_neg_pick which value flags includes features neg_phase neg_type,
    }

def cb_fm_set_neg_pick (which : I64) (value : String) (flags : List String)
    (includes : List String) (features : List String) (neg_phase : Option String)
    (neg_type : Option String) : CbFm :=
    if I64.beq which 1i64 then
        { flags := flags, includes := includes, features := features,
            neg_phase := Option.some value, neg_type := neg_type }
    else
        { flags := flags, includes := includes, features := features,
            neg_phase := neg_phase, neg_type := Option.some value }

// ─── skip policy ───

/// Features the engine does not have at all, so their cases are counted
/// skips rather than failures. The parser's own named refusals (exit 7)
/// cover the rest and maintain themselves; this list covers builtins that
/// parse fine but are absent at run time. It shrinks as phases land.
def cb_unsupported_features : List String := [
    "BigInt", "Symbol", "Proxy", "Reflect", "Intl", "Atomics", "SharedArrayBuffer",
    "ArrayBuffer", "TypedArray", "DataView", "WebAssembly", "WeakRef",
    "FinalizationRegistry", "async-iteration", "for-await-of", "top-level-await",
    "dynamic-import", "import-meta", "regexp-named-groups", "regexp-lookbehind",
    "regexp-match-indices", "regexp-unicode-property-escapes", "string-match-all",
    "promise-all-settled", "array-find-from-last", "iterator-helpers",
]

/// A flag the engine refuses outright, with the phase that owns it.
#[terminating]
def cb_flag_skip_go (flags : List String) : Option String :=
    match flags {
        List.empty => Option.none,
        List.cons f rest => cb_flag_skip_one f rest,
    }

#[terminating]
def cb_flag_skip_one (f : String) (rest : List String) : Option String :=
    if String.beq f "module" then Option.some "module code (Phase 9 owns import/export)"
    else if String.beq f "async" then Option.some "async/await (Phase 7)"
    else if String.beq f "generators" then Option.some "generators (Phase 7)"
    else cb_flag_skip_go rest

/// A feature on the skip list, named in the reason.
#[terminating]
def cb_feature_skip_go (features : List String) : Option String :=
    match features {
        List.empty => Option.none,
        List.cons f rest => cb_feature_skip_one f rest,
    }

#[terminating]
def cb_feature_skip_one (f : String) (rest : List String) : Option String :=
    if cb_list_member f cb_unsupported_features then
        Option.some (String.concat "feature " (String.concat f " is not implemented"))
    else cb_feature_skip_go rest

#[terminating]
def cb_list_member (x : String) (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons h rest =>
            if String.beq x h then true
            else cb_list_member x rest,
    }

// ─── includes ───

/// Look an include name up in the loaded harness files.
#[terminating]
def cb_harness_lookup (name : String) (items : List (Pair String String)) : Option String :=
    match items {
        List.empty => Option.none,
        List.cons p rest => cb_harness_lookup_one name p rest,
    }

#[terminating]
def cb_harness_lookup_one (name : String) (p : Pair String String) (rest : List (Pair String String)) : Option String :=
    match p {
        Pair.pair key text =>
            if String.beq key name then Option.some text
            else cb_harness_lookup name rest,
    }

/// Prepend the harness sources for the case's includes, in order. A missing
/// include skips the case with a reason. The harness list travels behind one
/// bare alias because it is read once per include of every case.
#[terminating]
def cb_with_includes (includes : List String) (harness : List (Pair String String))
    (source : String) : Result CbVerdict String :=
    cb_with_includes_go includes harness source List.empty

#[terminating]
def cb_with_includes_go (includes : List String) (harness : List (Pair String String))
    (source : String) (acc : List String) : Result CbVerdict String :=
    match includes {
        List.empty => Result.ok (String.concat_list (List.reverse (List.cons source acc))),
        List.cons name rest => cb_with_include name rest harness source acc,
    }

#[terminating]
def cb_with_include (name : String) (rest : List String) (harness : List (Pair String String))
    (source : String) (acc : List String) : Result CbVerdict String :=
    // A bare alias: the affine rule exempts an unannotated alias from the use
    // count, so two reads of the same list are fine as long as both go through
    // it (`view-migration-state.md` rule 3).
    let h := harness in
    cb_with_include_of name rest h h source acc

#[terminating]
def cb_with_include_of (name : String) (rest : List String) (harness : List (Pair String String))
    (items : List (Pair String String)) (source : String) (acc : List String) : Result CbVerdict String :=
    match cb_harness_lookup name items {
        Option.none =>
            Result.err (cb_skip (String.concat "harness file " (String.concat name " is missing"))),
        Option.some text => cb_with_includes_go rest harness source (List.cons text acc),
    }

// ─── running one case ───

/// The verdict for one case's source: frontmatter skips, include assembly,
/// compile, run. The frontmatter is destructured once and the fields travel
/// as separate parameters so no struct is read twice.
#[partial]
def cb_case_verdict (source : String) (harness : List (Pair String String)) (fuel : I64) : CbVerdict :=
    match cb_fm_parse (cb_fm_text source) {
        { flags, includes, features, neg_phase, neg_type } =>
            cb_case_flags source flags includes features neg_phase neg_type harness fuel,
    }

#[partial]
def cb_case_flags (source : String) (flags : List String) (includes : List String)
    (features : List String) (neg_phase : Option String) (neg_type : Option String)
    (harness : List (Pair String String)) (fuel : I64) : CbVerdict :=
    match cb_flag_skip_go flags {
        Option.some reason => cb_skip reason,
        Option.none => cb_case_features source includes features neg_phase neg_type harness fuel,
    }

#[partial]
def cb_case_features (source : String) (includes : List String) (features : List String)
    (neg_phase : Option String) (neg_type : Option String)
    (harness : List (Pair String String)) (fuel : I64) : CbVerdict :=
    match cb_feature_skip_go features {
        Option.some reason => cb_skip reason,
        Option.none => cb_case_includes source includes neg_phase neg_type harness fuel,
    }

#[partial]
def cb_case_includes (source : String) (includes : List String) (neg_phase : Option String)
    (neg_type : Option String) (harness : List (Pair String String)) (fuel : I64) : CbVerdict :=
    match cb_with_includes includes harness source {
        Result.err v => v,
        Result.ok full => cb_run_source full neg_phase neg_type fuel,
    }

/// Compile, then run. A parser refusal (exit 7) is a SKIP whose reason is the
/// engine's own message -- the skip list maintains itself as phases land --
/// because the engine cannot tell a correct rejection from its own gap.
#[partial]
def cb_run_source (source : String) (neg_phase : Option String) (neg_type : Option String)
    (fuel : I64) : CbVerdict :=
    match cb_compile_pure source {
        Result.err e => cb_compile_verdict e neg_phase,
        Result.ok p => cb_run_verdict (cb_interp_script (CbProgram.script p) fuel) neg_phase neg_type,
    }

def cb_compile_verdict (e : CbError) (neg_phase : Option String) : CbVerdict :=
    if I64.beq (CbError.exit_code e) 7i64 then cb_skip (CbError.message e)
    else cb_compile_error_verdict neg_phase (CbError.message e)

/// A lex/parse failure passes a case that EXPECTS a parse-phase error.
def cb_compile_error_verdict (neg_phase : Option String) (msg : String) : CbVerdict :=
    match neg_phase {
        Option.some phase => cb_negative_parse_verdict phase msg,
        Option.none => cb_fail (String.concat "compile error: " msg),
    }

def cb_negative_parse_verdict (phase : String) (msg : String) : CbVerdict :=
    if Bool.or (String.beq phase "parse") (String.beq phase "early") then cb_pass
    else cb_fail (String.concat "compile error but the case expects a runtime throw: " msg)

#[partial]
def cb_run_verdict (exit : CbExit) (neg_phase : Option String) (neg_type : Option String) : CbVerdict :=
    if CbExit.out_of_fuel exit then cb_fail "out of fuel"
    else cb_run_broke exit neg_phase neg_type

#[partial]
def cb_run_broke (exit : CbExit) (neg_phase : Option String) (neg_type : Option String) : CbVerdict :=
    match CbExit.broke exit {
        Option.some msg => cb_fail (String.concat "engine broke: " msg),
        Option.none => cb_run_threw exit neg_phase neg_type,
    }

#[partial]
def cb_run_threw (exit : CbExit) (neg_phase : Option String) (neg_type : Option String) : CbVerdict :=
    match CbExit.threw exit {
        Option.some v => cb_thrown_verdict exit v neg_type,
        Option.none => cb_completed_verdict neg_phase,
    }

/// A thrown value passes a runtime-negative case when the thrown error
/// object's `name` matches the expected type.
def cb_thrown_verdict (exit : CbExit) (v : CbVal) (neg_type : Option String) : CbVerdict :=
    match neg_type {
        Option.none => cb_fail "threw but the case expects no error",
        Option.some want => cb_thrown_named exit v want,
    }

def cb_thrown_named (exit : CbExit) (v : CbVal) (want : String) : CbVerdict :=
    match v {
        CbVal.cb_obj id _ => cb_thrown_obj exit id want,
        _ => cb_fail "threw a primitive, not an error object",
    }

def cb_thrown_obj (exit : CbExit) (id : I64) (want : String) : CbVerdict :=
    match cb_get_prop (CbExit.store exit) id "name" {
        CbVal.cb_str s => cb_thrown_name (cb_text_of_units (CbStr.to_units s)) want,
        _ => cb_fail "threw an object with no string name",
    }

def cb_thrown_name (got : String) (want : String) : CbVerdict :=
    if String.beq got want then cb_pass
    else cb_fail (String.concat "threw " (String.concat got (String.concat ", expected " want)))

def cb_completed_verdict (neg_phase : Option String) : CbVerdict :=
    match neg_phase {
        Option.some _ => cb_fail "completed but the case expects an error",
        Option.none => cb_pass,
    }

// ─── the walk ───

/// Whether the entry is a case file: `.js`, and not a `_FIXTURE` helper.
def cb_is_case (name : String) : Bool :=
    Bool.and (String.ends_with name ".js") (Bool.not (String.starts_with "_" name))

/// Whether the per-directory limit (0 = none) has been reached.
def cb_over_limit (w : CbWalk) (limit : I64) : Bool :=
    Bool.and (I64.gt limit 0i64) (Bool.not (I64.lt w.ran limit))

#[partial]
def cb_walk_dir (dir : Path) (top : String) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (w : CbWalk) : IO CbWalk := do {
    let entries <- IO.list_dir dir;
    let w2 <- cb_walk_entries entries top harness limit fuel w;
    return w2
}

#[partial]
def cb_walk_entries (entries : List Path) (top : String) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (w : CbWalk) : IO CbWalk :=
    match entries {
        List.empty => IO.pure w,
        List.cons e rest => cb_walk_cons e rest top harness limit fuel w,
    }

#[partial]
def cb_walk_cons (e : Path) (rest : List Path) (top : String) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (w : CbWalk) : IO CbWalk := do {
    // One alias for the two walks (an unannotated alias is Copy-exempt).
    let h := harness;
    let w1 <- cb_walk_entry e top h limit fuel w;
    let w2 <- cb_walk_entries rest top h limit fuel w1;
    return w2
}

#[partial]
def cb_walk_entry (e : Path) (top : String) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (w : CbWalk) : IO CbWalk := do {
    let isdir <- IO.is_dir e;
    let w2 <- cb_walk_kind e isdir top harness limit fuel w;
    return w2
}

#[partial]
def cb_walk_kind (e : Path) (isdir : Bool) (top : String) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (w : CbWalk) : IO CbWalk :=
    if isdir then cb_walk_dir e top harness limit fuel w
    else cb_walk_file e top harness limit fuel w

#[partial]
def cb_walk_file (e : Path) (top : String) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (w : CbWalk) : IO CbWalk :=
    cb_walk_file_name (Path.file_name e) e top harness limit fuel w

#[partial]
def cb_walk_file_name (name : String) (e : Path) (top : String) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (w : CbWalk) : IO CbWalk :=
    if Bool.not (cb_is_case name) then IO.pure w
    else if cb_over_limit w limit then IO.pure w
    else cb_walk_read_file e top name harness fuel w

#[partial]
def cb_walk_read_file (e : Path) (top : String) (name : String) (harness : List (Pair String String))
    (fuel : I64) (w : CbWalk) : IO CbWalk := do {
    let read <- IO.read_file e;
    let w2 <- cb_walk_read top name read harness fuel w;
    return w2
}

#[partial]
def cb_walk_read (top : String) (name : String) (read : Result StreamError String)
    (harness : List (Pair String String)) (fuel : I64) (w : CbWalk) : IO CbWalk :=
    match read {
        Result.err _ => cb_walk_verdict top name (cb_fail "unreadable file") w,
        Result.ok source => cb_walk_verdict top name (cb_case_verdict source harness fuel) w,
    }

/// Fold a verdict into the walk state, printing a bounded number of failure
/// lines so a large directory does not flood the report.
#[partial]
def cb_walk_verdict (top : String) (name : String) (v : CbVerdict) (w : CbWalk) : IO CbWalk :=
    match v {
        CbVerdict.cb_pass => IO.pure (cb_walk_bump w 1i64 0i64 0i64 0i64),
        CbVerdict.cb_skip _ => IO.pure (cb_walk_bump w 0i64 0i64 1i64 0i64),
        CbVerdict.cb_fail reason => cb_walk_fail_print top name reason w,
    }

#[partial]
def cb_walk_fail_print (top : String) (name : String) (reason : String) (w : CbWalk) : IO CbWalk :=
    if I64.lt w.printed 5i64 then do {
        let _p <- IO.println (String.concat top (String.concat "/" (String.concat name (String.concat ": FAIL " reason))));
        return (cb_walk_bump w 0i64 1i64 0i64 1i64)
    } else IO.pure (cb_walk_bump w 0i64 1i64 0i64 0i64)

def cb_walk_bump (w : CbWalk) (dp : I64) (df : I64) (ds : I64) (dpr : I64) : CbWalk :=
    match w {
        { pass, fail, skip, ran, printed } =>
            { pass := pass + dp, fail := fail + df, skip := skip + ds,
                ran := ran + 1i64, printed := printed + dpr },
    }

// ─── the harness files ───

/// Read every file in the harness directory once, as (name, source) pairs.
#[partial]
def cb_load_harness (dir : Path) : IO (List (Pair String String)) := do {
    let entries <- IO.list_dir dir;
    let loaded <- cb_load_harness_entries entries;
    return loaded
}

#[partial]
def cb_load_harness_entries (entries : List Path) : IO (List (Pair String String)) :=
    match entries {
        List.empty => IO.pure List.empty,
        List.cons e rest => cb_load_harness_cons e rest,
    }

#[partial]
def cb_load_harness_cons (e : Path) (rest : List Path) : IO (List (Pair String String)) := do {
    let read <- IO.read_file e;
    let tail <- cb_load_harness_entries rest;
    return (cb_load_harness_cons_of (Path.file_name e) read tail)
}

def cb_load_harness_cons_of (name : String) (read : Result StreamError String)
    (tail : List (Pair String String)) : List (Pair String String) :=
    match read {
        Result.err _ => tail,
        Result.ok text => List.cons (Pair.pair name text) tail,
    }

// ─── the report ───

/// Add one directory's walk state into the totals.
def cb_walk_add (a : CbWalk) (b : CbWalk) : CbWalk :=
    match a {
        { pass, fail, skip, ran, printed } => cb_walk_add_of pass fail skip ran printed b,
    }

def cb_walk_add_of (p1 : I64) (f1 : I64) (s1 : I64) (r1 : I64) (pr1 : I64) (b : CbWalk) : CbWalk :=
    match b {
        { pass, fail, skip, ran, printed } =>
            { pass := p1 + pass, fail := f1 + fail, skip := s1 + skip,
                ran := r1 + ran, printed := pr1 + printed },
    }

/// The machine-readable line a gate script greps: `RESULT <dir> <pass> <fail> <skip>`.
def cb_report_line (name : String) (w : CbWalk) : String :=
    match w {
        { pass, fail, skip, ran, printed } =>
            String.concat_list ["RESULT ", name, " ", I64.to_string pass, " ",
                I64.to_string fail, " ", I64.to_string skip],
    }

/// Run one top-level entry and print its RESULT line.
#[partial]
def cb_run_top (e : Path) (harness : List (Pair String String)) (limit : I64)
    (fuel : I64) : IO CbWalk := do {
    let isdir <- IO.is_dir e;
    let w <- cb_run_top_kind e isdir harness limit fuel;
    let _p <- IO.println (cb_report_line (Path.file_name e) w);
    return w
}

#[partial]
def cb_run_top_kind (e : Path) (isdir : Bool) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) : IO CbWalk :=
    if isdir then cb_walk_dir e (Path.file_name e) harness limit fuel cb_walk_zero
    else IO.pure cb_walk_zero

#[partial]
def cb_run_tops (entries : List Path) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (totals : CbWalk) : IO CbWalk :=
    match entries {
        List.empty => IO.pure totals,
        List.cons e rest => cb_run_tops_cons e rest harness limit fuel totals,
    }

#[partial]
def cb_run_tops_cons (e : Path) (rest : List Path) (harness : List (Pair String String))
    (limit : I64) (fuel : I64) (totals : CbWalk) : IO CbWalk := do {
    // One alias for the two uses (an unannotated alias is Copy-exempt).
    let h := harness;
    let w <- cb_run_top e h limit fuel;
    let totals2 <- cb_run_tops rest h limit fuel (cb_walk_add totals w);
    return totals2
}

/// Run the harness over `root` (the test262 `test/` directory) and print the
/// report. `limit` caps the cases run per top-level directory (0 = all);
/// `fuel` bounds each case.
pub def cb_test262_run (root : Path) (harness_dir : Path) (limit : I64) (fuel : I64) : IO I64 := do {
    let harness <- cb_load_harness harness_dir;
    // The harness is loaded ONCE and then read by every case, which is what a
    // bare alias gives: the recursive drivers take it as a parameter, so each
    // level uses it once (`view-migration-state.md` rules 1 and 3).
    let entries <- IO.list_dir root;
    let totals <- cb_run_tops entries harness limit fuel cb_walk_zero;
    let _p <- IO.println (cb_report_line "TOTAL" totals);
    return 0i64
}
