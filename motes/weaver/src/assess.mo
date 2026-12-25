/// weaver / assess -- where a tool pick reaches, read from its input before
/// the gate decides. A file tool names its `path`; a `shell` command is
/// tokenized (`shell_words.mo`) and every
/// path-like word, `cd` target and redirect target is resolved against the
/// working directory. Lexical, like `Permissions.within`: no symlinks are
/// followed and nothing runs. The one exception is inside a tool's own
/// walk: `glob` follows symlinks (bounded), so its RESULTS may name paths
/// outside the workspace while the pick itself is still judged by its
/// lexical `path`.
use shuttle::gate {Pick, Capability}
use json::json {Json, Json.get_object, Json.object_get, Json.get_str}
use std::path {Path, Path.of, Path.to_string, Path.beq}
use std::list {List.intercalate, List.any, List.filter}
use weaver::danger {Danger.command, Danger.base_name, Danger.short_flag, Danger.read_only, Danger.lease_force_push}
use weaver::shell_words {ShellWord, ShellRedir, ShellCmd, ShellScript, ShellWords.parse}
use weaver::permissions {Permissions.within, Permissions.normalize}

/// `inside`: every path the pick names is under the working directory (a
/// command naming none is inside too); `scratch`: every path it names is
/// under the session's scratch directory (or none is named and the command
/// runs there); `outside` lists the ones that are not; `unknown` when a
/// path depends on something only known when the command runs.
pub type Reach {
    inside,
    scratch,
    outside (paths : List Path),
    unknown,
}

/// The gate's reading of one pick. `danger` names why a command is
/// destructive: it is asked about in every mode, whatever was granted.
/// `force_lease` is a `git push --force-with-lease` and nothing harder:
/// not a `danger`, so auto mode runs it (the lease refuses to clobber
/// remote work the clone has not fetched), but the interactive modes
/// still treat it as flagged -- no grant covers it and the dialog
/// defaults to Deny. `outside_write` names a write outside the
/// workspace: auto mode asks before it, but an `anywhere` grant covers
/// it.
pub struct Assessment {
    scope : Reach,
    danger : Option String,
    force_lease : Option String,
    outside_write : Option String,
    /// Every simple command in the line is on `Danger.read_only`'s allowlist
    /// and nothing in it writes (no output redirect, no write-shaped flag, no
    /// substitution that escapes). Plan mode runs an `exec` pick only when
    /// this is true; everything else about plan mode is unchanged.
    read_only : Bool,
}

/// Commands longer than this are not scanned (the scanner recurses per
/// byte): their scope is unknown.
def scan_max_bytes : I64 := 16384

/// Nested `$(..)`, `sh -c '..'` and `eval` text is scanned this deep.
def nest_max : I64 := 3

pub def Assess.pick (root : Option Path) (scratch : Option Path) (p : Pick) : Assessment :=
    if String.beq p.name "shell"
    then command_pick root scratch p
    else match input_str "path" p.input {
        Option.none => Assess.unknown,
        Option.some path => file_pick root scratch p.cap path,
    }

/// A file tool's target, and whether it writes outside the workspace.
def file_pick (root : Option Path) (scratch : Option Path) (cap : Capability) (path : String) : Assessment :=
    let a : Assessment := Assess.path root scratch path in
    match cap {
        Capability.write => match a.scope {
            Reach.outside ps => match ps {
                List.cons p _ =>
                    let d : Assessment := { a with outside_write := Option.some (String.concat "writes outside the workspace: " (Path.to_string p)) } in
                    d,
                List.empty => a,
            },
            _ => a,
        },
        _ => a,
    }

pub def Assess.unknown : Assessment :=
    let a : Assessment := { scope := Reach.unknown, danger := Option.none,
        force_lease := Option.none, outside_write := Option.none, read_only := false } in
    a

/// A file tool's target.
pub def Assess.path (root : Option Path) (scratch : Option Path) (path : String) : Assessment :=
    let w : Walk := note_word (walk_start root scratch root) (plain_word path) in
    walk_result w

def command_pick (root : Option Path) (scratch : Option Path) (p : Pick) : Assessment :=
    match input_str "command" p.input {
        Option.none => Assess.unknown,
        Option.some cmd => Assess.command root scratch cmd,
    }

/// `command` run from the root.
pub def Assess.command (root : Option Path) (scratch : Option Path) (cmd : String) : Assessment :=
    walk_result (walk_text 0 cmd (walk_start root scratch root))

def input_str (key : String) (input : Json) : Option String :=
    match Json.get_object input {
        Result.err _ => Option.none,
        Result.ok obj => match Json.object_get key obj {
            Option.none => Option.none,
            Option.some j => match Json.get_str j {
                Result.ok s => if String.is_empty s then Option.none else Option.some s,
                Result.err _ => Option.none,
            },
        },
    }

def plain_word (text : String) : ShellWord :=
    let w : ShellWord := { text := text, dynamic := false } in
    w

// ── the walk ────────────────────────────────────────────────────────────

/// Clear the read-only claim. Every rule below uses this rather than writing
/// the field, so "something about this pick writes" has one spelling.
def not_read_only (w : Walk) : Walk :=
    let w2 : Walk := { w with read_only := false } in
    w2

/// A substitution makes the COMMAND NAME unknowable (`$(which git) log`,
/// `$RUNNER status`), so that always ends the claim. An expansion in an
/// argument is refused too: `git log $BRANCH` would become
/// `git log --output=x` with one variable, and the allowlist cannot see
/// the expansion's value. `--grep=$PAT` is the one shape this costs, and a
/// plan can spell it out.
#[partial]
def any_dynamic (ws : List ShellWord) : Bool :=
    match ws {
        List.empty => false,
        List.cons x rest => if x.dynamic then true else any_dynamic rest,
    }

/// One simple command: is it on the allowlist, and did it write?
def judge_read_only (n : String) (name : ShellWord) (args : List ShellWord) (w : Walk) : Walk :=
    if Bool.not w.read_only then w
    else if Bool.or name.dynamic (any_dynamic args) then not_read_only w
    else if Danger.read_only n (word_texts args) then w
    else not_read_only w

/// A dynamic word could be anything at run time, so a command word or an
/// operand that expands (`git $(echo log)`, `git log $BRANCH`) ends the
/// claim. A dynamic word in a VALUE position (`--grep=$PAT`) is harmless.
def word_texts (ws : List ShellWord) : List String :=
    List.map (fn (x : ShellWord) => x.text) ws

/// `base` is where relative words resolve: the root, moved by `cd`; none
/// once a `cd` went somewhere unknowable.
struct Walk {
    root : Option Path,
    /// The session's disposable scratch dir, when persistence is on.
    scratch : Option Path,
    base : Option Path,
    outside : List Path,
    unknown : Bool,
    danger : Option String,
    /// A lease-only force push, diverted here so auto mode runs it while
    /// the interactive modes still ask (see `Assessment.force_lease`).
    force_lease : Option String,
    outside_write : Option String,
    /// Whether any word resolved as a path, and whether one was in the
    /// workspace / the scratch dir.
    saw_path : Bool,
    saw_workspace : Bool,
    saw_scratch : Bool,
    /// Whether `$WEAVER_SCRATCH`/`$TMPDIR` may be expanded as the scratch
    /// path. False once the script assigns either name: the shell could
    /// point it anywhere, so the spelling must stay dynamic.
    expand_scratch : Bool,
    /// The previous simple command's name, for `curl .. | sh`.
    prev : String,
    /// Whether every command seen so far is on the read-only allowlist.
    /// Starts true and only ever falls; a pick that ran no command keeps it
    /// (the scope says whether it reached anything).
    read_only : Bool,
}

def walk_start (root : Option Path) (scratch : Option Path) (base : Option Path) : Walk :=
    let w : Walk := { root := root, scratch := scratch, base := base, outside := List.empty,
        unknown := false, danger := Option.none, force_lease := Option.none,
        outside_write := Option.none, saw_path := false,
        saw_workspace := false, saw_scratch := false, expand_scratch := true, prev := "",
        read_only := true } in
    w

def walk_result (w : Walk) : Assessment :=
    let known : Bool := Bool.or (match w.root { Option.some _ => true, Option.none => false })
        (match w.scratch { Option.some _ => true, Option.none => false }) in
    let scope : Reach := if Bool.not known then Reach.unknown
        else if w.unknown then Reach.unknown
        else if Bool.not (List.is_empty w.outside) then Reach.outside (List.reverse w.outside)
        else if only_scratch w then Reach.scratch
        else Reach.inside in
    let a : Assessment := { scope := scope, danger := w.danger, force_lease := w.force_lease,
        outside_write := w.outside_write, read_only := w.read_only } in
    a

/// Every path the pick names is in the scratch dir, or none is named and
/// the command runs there.
def only_scratch (w : Walk) : Bool :=
    if w.saw_path
    then Bool.and w.saw_scratch (Bool.not w.saw_workspace)
    else match w.base { Option.some b => Assess.inside_scratch w.scratch b, Option.none => false }

def lost (w : Walk) : Walk :=
    let w2 : Walk := { w with unknown := true } in
    w2

def add_outside (p : Path) (w : Walk) : Walk :=
    if List.any (fn (q : Path) => Path.beq p q) w.outside then w
    else
        let w2 : Walk := { w with outside := List.cons p w.outside } in
        w2

def add_outside_write (reason : String) (w : Walk) : Walk :=
    match w.outside_write {
        Option.some _ => w,
        Option.none =>
            let w2 : Walk := { w with outside_write := Option.some reason } in
            w2,
    }

def add_danger (reason : String) (w : Walk) : Walk :=
    match w.danger {
        Option.some _ => w,
        Option.none =>
            let w2 : Walk := { w with danger := Option.some reason } in
            w2,
    }

def add_force_lease (reason : String) (w : Walk) : Walk :=
    match w.force_lease {
        Option.some _ => w,
        Option.none =>
            let w2 : Walk := { w with force_lease := Option.some reason } in
            w2,
    }

/// Bounded by `nest_max`: each nested text is one level deeper.
#[terminating]
def walk_text (depth : I64) (text : String) (w : Walk) : Walk :=
    if I64.lt nest_max depth then lost w
    else if I64.lt scan_max_bytes (String.length text) then lost w
    else walk_script depth (ShellWords.parse text) w

/// A word that names or assigns one of the two scratch variables (a
/// `NAME=` assignment or a bare name, as `export`/`unset` take). A
/// script containing one loses the expansion: the shell may point the
/// variable somewhere else entirely.
def assigns_var (x : ShellWord) : Bool :=
    Bool.or (String.starts_with "WEAVER_SCRATCH=" x.text)
        (Bool.or (String.starts_with "TMPDIR=" x.text)
            (Bool.or (String.beq x.text "WEAVER_SCRATCH") (String.beq x.text "TMPDIR")))

#[partial]
def words_assign_var (ws : List ShellWord) : Bool :=
    match ws {
        List.empty => false,
        List.cons x rest => if assigns_var x then true else words_assign_var rest,
    }

#[partial]
def cmds_assign_var (cs : List ShellCmd) : Bool :=
    match cs {
        List.empty => false,
        List.cons c rest => if words_assign_var c.words then true else cmds_assign_var rest,
    }

#[terminating]
def walk_script (depth : I64) (sc : ShellScript) (w0 : Walk) : Walk :=
    let w0b : Walk := if cmds_assign_var sc.cmds then { w0 with expand_scratch := false } else w0 in
    // A line the tokenizer could not read is never read-only: the allowlist
    // cannot vouch for text it did not see.
    let w1 : Walk := if sc.unknown then not_read_only (lost w0b) else w0b in
    let w2 : Walk := walk_cmds depth sc.cmds w1 in
    walk_nested depth sc.nested w2

#[terminating]
def walk_nested (depth : I64) (texts : List String) (w : Walk) : Walk :=
    match texts {
        List.empty => w,
        List.cons t rest => walk_nested depth rest (walk_text (depth + 1) t w),
    }

#[terminating]
def walk_cmds (depth : I64) (cmds : List ShellCmd) (w : Walk) : Walk :=
    match cmds {
        List.empty => w,
        List.cons c rest => walk_cmds depth rest (walk_cmd depth c w),
    }

#[terminating]
def walk_cmd (depth : I64) (c : ShellCmd) (w0 : Walk) : Walk :=
    let words : List ShellWord := Assess.command_words c.words in
    let w1 : Walk := walk_redirs c.redirs w0 in
    match words {
        List.empty => w1,
        List.cons name args =>
            let n : String := Danger.base_name name.text in
            let w2 : Walk := if Bool.and c.piped (Bool.and (is_shell n) (one_of w1.prev ["curl", "wget"]))
                then add_danger (String.concat w1.prev " output is piped into a shell") w1
                else w1 in
            let w3 : Walk := walk_named depth name args w2 in
            let w4 : Walk := judge_read_only n name args w3 in
            let w5 : Walk := { w4 with prev := n } in
            w5,
    }

#[terminating]
def walk_named (depth : I64) (name : ShellWord) (args : List ShellWord) (w : Walk) : Walk :=
    if String.beq name.text "cd" then walk_cd args w
    else
        let w2 : Walk := note_words args w in
        let w3 : Walk := match Danger.command name.text args {
            Option.some reason =>
                // A lease-only force push is diverted out of `danger`:
                // auto mode runs it, the interactive modes still ask.
                if Danger.lease_force_push name.text args
                then add_force_lease reason w2
                else add_danger reason w2,
            Option.none => path_danger (Danger.base_name name.text) args w2,
        } in
        match Assess.inline_script name.text args {
            Option.none => w3,
            Option.some text => walk_text (depth + 1) text w3,
        }

#[partial]
def note_words (ws : List ShellWord) (w : Walk) : Walk :=
    match ws {
        List.empty => w,
        List.cons x rest => note_words rest (note_word w x),
    }

/// A write redirect outside the workspace is an outside write as well as a
/// reach.
#[partial]
def walk_redirs (rs : List ShellRedir) (w : Walk) : Walk :=
    match rs {
        List.empty => w,
        List.cons r rest =>
            let w2 : Walk := note_word w r.target in
            // `git log > f` writes, so an output redirect ends the read-only
            // claim whatever the command is. An input redirect is fine.
            let w2b : Walk := if r.out then not_read_only w2 else w2 in
            let w3 : Walk := if r.out then note_outside_write (spot_of w2b true r.target) w2b else w2b in
            walk_redirs rest w3,
    }

/// `cd DIR` moves the base. `cd` and `cd ~` go home (outside); `cd -` and
/// a dynamic target go somewhere unknowable. Either way the base is lost.
def walk_cd (args : List ShellWord) (w : Walk) : Walk :=
    match args {
        List.empty => cd_lost (add_outside (Path.path "~") w),
        List.cons d0 _ =>
            let d : ShellWord := if w.expand_scratch then Assess.expand_word w.scratch d0 else d0 in
            if String.beq d.text "-" then cd_lost (lost w)
            else if Bool.or d.dynamic (String.starts_with "~" d.text)
            then cd_lost (note_word w d)
            else
                let w2 : Walk := note_word w d in
                let w3 : Walk := { w2 with base := resolve_dir w2.base d.text } in
                w3,
    }

def cd_lost (w : Walk) : Walk :=
    let w2 : Walk := { w with base := Option.none } in
    w2

/// Where one word points, when it is a path. `operand` reads a plain word
/// (`build`) as a relative path too: an `rm` or `mv` operand always is.
type Spot {
    spot_none,
    spot_inside (p : Path),
    spot_scratch (p : Path),
    spot_outside (p : Path),
    spot_lost,
}

def spot_of (w : Walk) (operand : Bool) (x0 : ShellWord) : Spot :=
    let x : ShellWord := if w.expand_scratch then Assess.expand_word w.scratch x0 else x0 in
    let text : String := if operand then x.text else Assess.path_part x.text in
    if String.is_empty text then Spot.spot_none
    else if Bool.not (Bool.or operand (Assess.path_like text)) then Spot.spot_none
    else if x.dynamic then Spot.spot_lost
    else match Assess.resolve w.base text {
        Option.none => Spot.spot_lost,
        Option.some p =>
            if Assess.harmless p then Spot.spot_none
            else if Assess.inside_scratch w.scratch p then Spot.spot_scratch p
            else if Assess.inside w.root p then Spot.spot_inside p
            else Spot.spot_outside p,
    }

/// One word: when it reads as a path, classify where it points.
def note_word (w : Walk) (x : ShellWord) : Walk :=
    match spot_of w false x {
        Spot.spot_none => w,
        Spot.spot_inside _ => { w with saw_path := true, saw_workspace := true },
        Spot.spot_scratch _ => { w with saw_path := true, saw_scratch := true },
        Spot.spot_outside p => add_outside p { w with saw_path := true },
        Spot.spot_lost => lost w,
    }

def note_outside_write (sp : Spot) (w : Walk) : Walk :=
    match sp {
        Spot.spot_outside p => add_outside_write (String.concat "writes outside the workspace: " (Path.to_string p)) w,
        _ => w,
    }

// ── path-dependent dangers ──────────────────────────────────────────────

/// The rules that need to know where an operand points: deleting outside
/// the workspace, at its root or on a wildcard; a recursive chmod/chown
/// or a move outside it. Copying or teeing onto a path outside it is an
/// outside write.
def path_danger (n : String) (args : List ShellWord) (w : Walk) : Walk :=
    let ops : List ShellWord := operands args in
    if one_of n ["rm", "rmdir", "unlink"] then rm_danger n (has_recursive_or_force args) ops w
    else if Bool.and (one_of n ["chmod", "chown", "chgrp"]) (has_recursive args) then outside_danger (String.concat n " -R changes ") ops w
    else if one_of n ["mv"] then outside_danger "mv moves " ops w
    else if one_of n ["tee"] then outside_write_all ops w
    else if one_of n ["cp", "install", "ln", "rsync"] then last_outside_write ops w
    else w

def one_of (t : String) (ks : List String) : Bool :=
    List.any (fn (k : String) => String.beq k t) ks

/// The non-flag words (`--` ends the flags).
#[partial]
def operands (ws : List ShellWord) : List ShellWord :=
    match ws {
        List.empty => ws,
        List.cons x rest =>
            if String.beq x.text "--" then rest
            else if Bool.and (String.starts_with "-" x.text) (Bool.not (String.beq x.text "-")) then operands rest
            else List.cons x (operands rest),
    }

def flag_texts (ws : List ShellWord) : List String :=
    List.map (fn (x : ShellWord) => x.text) (List.filter (fn (x : ShellWord) => String.starts_with "-" x.text) ws)

def has_recursive (ws : List ShellWord) : Bool :=
    let fs : List String := flag_texts ws in
    Danger.short_flag "R" fs || Danger.short_flag "r" fs || List.any (fn (f : String) => String.beq f "--recursive") fs

def has_recursive_or_force (ws : List ShellWord) : Bool :=
    let fs : List String := flag_texts ws in
    has_recursive ws || Danger.short_flag "f" fs || List.any (fn (f : String) => String.beq f "--force") fs

/// `rm` outside the workspace, or `rm -r`/`-f` on a wildcard, the
/// workspace root itself, or a path only known at run time.
#[partial]
def rm_danger (n : String) (forced : Bool) (ops : List ShellWord) (w : Walk) : Walk :=
    match ops {
        List.empty => w,
        List.cons x rest =>
            match rm_reason n forced x w {
                Option.some reason => add_danger reason w,
                Option.none => rm_danger n forced rest w,
            },
    }

def rm_reason (n : String) (forced : Bool) (x : ShellWord) (w : Walk) : Option String :=
    match spot_of w true x {
        Spot.spot_scratch p =>
            if is_scratch_root w.scratch p
            then Option.some (String.concat n " deletes the session scratch dir itself")
            else Option.none,
        Spot.spot_outside p => Option.some (String.concat n (String.concat " deletes outside the workspace: " (Path.to_string p))),
        Spot.spot_lost => if forced then Option.some (String.concat n " -r on a path only known at run time") else Option.none,
        Spot.spot_inside p =>
            if Bool.and forced (Bool.or (String.contains x.text "*") (is_root w.root p))
            then Option.some (String.concat n (String.concat " -r deletes " x.text))
            else Option.none,
        Spot.spot_none => Option.none,
    }

/// `p` is the scratch dir itself (not something inside it).
def is_scratch_root (scratch : Option Path) (p : Path) : Bool :=
    match scratch {
        Option.none => false,
        Option.some s => String.beq (Permissions.normalize (Path.to_string s)) (Path.to_string p),
    }

def is_root (root : Option Path) (p : Path) : Bool :=
    match root {
        Option.none => false,
        Option.some r => String.beq (Permissions.normalize (Path.to_string r)) (Path.to_string p),
    }

#[partial]
def outside_danger (what : String) (ops : List ShellWord) (w : Walk) : Walk :=
    match ops {
        List.empty => w,
        List.cons x rest => match spot_of w true x {
            Spot.spot_outside p => add_danger (String.concat what (String.concat "outside the workspace: " (Path.to_string p))) w,
            _ => outside_danger what rest w,
        },
    }

/// `cp a b dest`: the last operand is the one written.
def last_outside_write (ops : List ShellWord) (w : Walk) : Walk :=
    match List.last ops {
        Option.none => w,
        Option.some x => note_outside_write (spot_of w true x) w,
    }

/// `tee a b`: every operand is written.
#[partial]
def outside_write_all (ops : List ShellWord) (w : Walk) : Walk :=
    match ops {
        List.empty => w,
        List.cons x rest => outside_write_all rest (note_outside_write (spot_of w true x) w),
    }

// ── words ───────────────────────────────────────────────────────────────

/// The words that name and drive the command: leading assignments,
/// grouping and control keywords, and transparent wrappers (`env`,
/// `command`, `nice`, `nohup`, `time`, `exec`, `timeout`) are dropped.
#[partial]
pub def Assess.command_words (ws : List ShellWord) : List ShellWord :=
    match ws {
        List.empty => ws,
        List.cons x rest =>
            if Bool.or (is_assignment x.text) (is_keyword x.text) then Assess.command_words rest
            else if is_wrapper x.text then Assess.command_words (skip_wrapper_opts x.text rest)
            else ws,
    }

def is_keyword (t : String) : Bool :=
    List.any (fn (k : String) => String.beq k t)
        ["{", "}", "!", "if", "then", "else", "elif", "fi", "do", "done", "while", "until", "time"]

def is_wrapper (t : String) : Bool :=
    List.any (fn (k : String) => String.beq k t)
        ["env", "command", "builtin", "nice", "nohup", "exec", "timeout", "stdbuf", "ionice"]

/// A wrapper's own options (`env -i`, `nice -n 5`, `timeout -k 5 30s`):
/// flags, assignments, and for `nice`/`timeout` the one operand they take.
#[partial]
def skip_wrapper_opts (wrapper : String) (ws : List ShellWord) : List ShellWord :=
    match ws {
        List.empty => ws,
        List.cons x rest =>
            if Bool.or (String.starts_with "-" x.text) (is_assignment x.text) then skip_wrapper_opts wrapper rest
            else if Bool.and (String.beq wrapper "timeout") (starts_with_digit x.text) then rest
            // `nice -n 5`, `ionice -c 3`: the flag's value.
            else if Bool.and (one_of wrapper ["nice", "ionice"]) (starts_with_digit x.text) then skip_wrapper_opts wrapper rest
            else ws,
    }

def starts_with_digit (t : String) : Bool :=
    match String.get t 0 {
        Option.none => false,
        Option.some b =>
            let c : I64 := U8.to_i64 b in
            Bool.and (Bool.not (c < 48)) (Bool.not (57 < c)),
    }

/// `NAME=value` before a command.
def is_assignment (t : String) : Bool :=
    let eq : I64 := index_of_eq t in
    if I64.lt eq 1 then false
    else Bool.not (String.contains (String.slice t 0 eq) "/")
        && Bool.not (String.starts_with "-" t)

#[partial]
def index_of_eq_go (t : String) (i : I64) (n : I64) : I64 :=
    if Bool.not (i < n) then 0 - 1
    else if String.beq (String.slice t i 1) "=" then i
    else index_of_eq_go t (i + 1) n

def index_of_eq (t : String) : I64 := index_of_eq_go t 0 (String.length t)

/// The text a word names as a path: `--out=/x` and `of=/x` name `/x`.
pub def Assess.path_part (t : String) : String :=
    let eq : I64 := index_of_eq t in
    if I64.lt eq 1 then t
    else
        let key : String := String.slice t 0 eq in
        if String.contains key "/" then t
        else String.drop (eq + 1) t

pub def Assess.path_like (t : String) : Bool :=
    if String.is_empty t then false
    else if String.contains t "://" then false
    else String.starts_with "/" t
        || String.starts_with "~" t
        || String.beq t "."
        || String.beq t ".."
        || String.starts_with "./" t
        || String.starts_with "../" t
        || String.contains t "/"

/// `sh -c '<text>'`, `bash -c`, and `eval <words>` run text that is
/// itself a command line.
pub def Assess.inline_script (name : String) (args : List ShellWord) : Option String :=
    if String.beq name "eval" then Option.some (List.intercalate " " (List.map (fn (x : ShellWord) => x.text) args))
    else if is_shell name then dash_c args
    else Option.none

def is_shell (t : String) : Bool :=
    List.any (fn (k : String) => String.beq k t) ["sh", "bash", "zsh", "dash", "ksh", "fish"]

#[partial]
def dash_c (args : List ShellWord) : Option String :=
    match args {
        List.empty => Option.none,
        List.cons x rest =>
            if String.beq x.text "-c" then match rest {
                List.empty => Option.none,
                List.cons body _ => Option.some body.text,
            }
            else if String.starts_with "-" x.text then dash_c rest
            else Option.none,
    }

// ── paths ───────────────────────────────────────────────────────────────

/// Absolute and normalized against `base`; `~` stays literal (it is never
/// inside a workspace this check can vouch for); none when a relative word
/// has no base to resolve against.
pub def Assess.resolve (base : Option Path) (t : String) : Option Path :=
    if String.starts_with "~" t then Option.some (Path.path t)
    else if String.starts_with "/" t then of_normal (Permissions.normalize t)
    else match base {
        Option.none => Option.none,
        Option.some b => of_normal (Permissions.normalize (String.concat (Path.to_string b) (String.concat "/" t))),
    }

def of_normal (s : String) : Option Path :=
    match Path.of s {
        Result.ok p => Option.some p,
        Result.err _ => Option.some (Path.path "/"),
    }

def resolve_dir (base : Option Path) (t : String) : Option Path :=
    if String.starts_with "~" t then Option.none else Assess.resolve base t

/// `~` paths stay literal and are never inside.
pub def Assess.inside (root : Option Path) (p : Path) : Bool :=
    match root {
        Option.none => false,
        Option.some r => Bool.and (Bool.not (String.starts_with "~" (Path.to_string p))) (Permissions.within r p),
    }

/// `p` is the session's scratch dir or below it (lexical, like `inside`).
pub def Assess.inside_scratch (scratch : Option Path) (p : Path) : Bool :=
    match scratch {
        Option.none => false,
        Option.some s => Bool.and (Bool.not (String.starts_with "~" (Path.to_string p))) (Permissions.within s p),
    }

/// Device files every command may name.
pub def Assess.harmless (p : Path) : Bool :=
    let t : String := Path.to_string p in
    List.any (fn (k : String) => String.beq k t)
        ["/dev/null", "/dev/stdin", "/dev/stdout", "/dev/stderr", "/dev/tty", "/dev/zero", "/dev/random", "/dev/urandom"]
        || String.starts_with "/dev/fd/" t

// ── the scratch env spelling ────────────────────────────────────────────

/// Expand the one expansion the gate can resolve: `$WEAVER_SCRATCH` or
/// `$TMPDIR`, braced or not, is the session scratch path. Every other
/// `$`/backtick stays dynamic. The tokenizer loses quote context, so a
/// single-quoted literal spelling expands too -- permissive by design, and
/// only for the two names the shell setup sets.
pub def Assess.expand_word (scratch : Option Path) (x : ShellWord) : ShellWord :=
    match scratch {
        Option.none => x,
        Option.some p => expand_named (Path.to_string p) x,
    }

#[partial]
def expand_named (scr : String) (x : ShellWord) : ShellWord :=
    if Bool.not (String.contains x.text "$") then x
    else
        let t1 : String := replace_var x.text "${WEAVER_SCRATCH}" scr in
        let t2 : String := replace_var t1 "$WEAVER_SCRATCH" scr in
        let t3 : String := replace_var t2 "${TMPDIR}" scr in
        let t4 : String := replace_var t3 "$TMPDIR" scr in
        if String.beq t4 x.text
        then x
        else
            let out : ShellWord := { text := t4, dynamic := Bool.or (String.contains t4 "$") (String.contains t4 "`") } in
            out

/// Replace `needle` (a variable spelling) only where the name ends: a
/// following letter, digit or `_` means it is a longer name.
#[partial]
def replace_var_go (s : String) (needle : String) (repl : String) (i : I64) (acc : String) : String :=
    if String.length s - String.length needle < i then String.concat acc (String.drop i s)
    else if String.starts_with needle (String.drop i s) then
        if var_boundary s (i + String.length needle)
        then replace_var_go s needle repl (i + String.length needle) (String.concat acc repl)
        else replace_var_go s needle repl (i + 1) (String.concat acc (String.slice s i 1))
    else replace_var_go s needle repl (i + 1) (String.concat acc (String.slice s i 1))

def replace_var (s : String) (needle : String) (repl : String) : String :=
    replace_var_go s needle repl 0 ""

def var_boundary (s : String) (i : I64) : Bool :=
    match String.get s i {
        Option.none => true,
        Option.some b =>
            let c : I64 := U8.to_i64 b in
            Bool.not (Bool.or (Bool.and (47 < c) (c < 58))
                (Bool.or (Bool.and (64 < c) (c < 91))
                    (Bool.or (Bool.and (96 < c) (c < 123)) (c == 95)))),
    }

// ── display ─────────────────────────────────────────────────────────────

/// The approval prompt's scope line.
pub def Assess.scope_line (root : Option Path) (s : Reach) : String :=
    match s {
        Reach.inside => match root {
            Option.none => "inside the workspace",
            Option.some r => String.concat "inside " (Path.to_string r),
        },
        Reach.scratch => "inside the scratch directory",
        Reach.outside ps => String.concat "outside the workspace: " (List.intercalate ", " (List.map Path.to_string ps)),
        Reach.unknown => "can't tell where this runs",
    }

pub def Reach.is_inside (s : Reach) : Bool :=
    match s {
        Reach.inside => true,
        Reach.scratch => true,
        _ => false,
    }

pub def Reach.is_scratch (s : Reach) : Bool :=
    match s {
        Reach.scratch => true,
        _ => false,
    }
