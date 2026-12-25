/// weaver / danger -- the destructive-command rules auto mode checks before
/// it lets a command run. Each rule reads one simple command's name and
/// words (`shell_words.mo`) and names why it must still be approved. The
/// rules that depend on WHERE a path points (`rm -r` outside the
/// workspace, a write redirect outside it) live in `assess.mo`, which
/// knows the working directory.
use std::list {List.any}
use weaver::shell_words {ShellWord}

/// Why `name args` needs approval even in auto mode; none when no rule
/// matches. `name` is the command word as written (`/bin/rm` reads as `rm`).
pub def Danger.command (name : String) (args : List ShellWord) : Option String :=
    let n : String := Danger.base_name name in
    let ts : List String := texts args in
    if one_of n ["sudo", "su", "doas", "pkexec", "run0"] then Option.some (String.concat n " runs as another user")
    else if is_disk_tool n then Option.some (String.concat n " formats or repartitions a disk")
    else if one_of n ["shutdown", "reboot", "poweroff", "halt"] then Option.some (String.concat n " stops the machine")
    else if String.beq n "systemctl" then systemctl_rule ts
    else if one_of n ["killall", "pkill"] then Option.some (String.concat n " kills processes by name")
    else if String.beq n "kill" then kill_rule ts
    else if String.beq n "dd" then dd_rule ts
    else if String.beq n "find" then find_rule ts
    else if String.beq n "xargs" then xargs_rule ts
    else if one_of n ["shred", "truncate", "wipe"] then Option.some (String.concat n " destroys file contents")
    else if String.beq n "git" then Danger.git ts
    else if String.beq n "gh" then gh_rule ts
    else if one_of n ["cargo", "npm", "yarn", "pnpm", "gem", "twine", "poetry"] then publish_rule n ts
    else if String.starts_with "nix-collect-garbage" n then nix_gc_rule ts
    else if one_of n ["docker", "podman"] then prune_rule n ts
    else Option.none

/// `/usr/bin/rm` -> `rm`.
pub def Danger.base_name (t : String) : String :=
    String.from_list (List.reverse (after_slash (String.to_list t) List.empty))

/// The bytes after the last `/`, reversed.
#[partial]
def after_slash (bs : List U8) (acc : List U8) : List U8 :=
    match bs {
        List.empty => acc,
        List.cons b rest => after_slash rest (if U8.to_i64 b == 47 then List.empty else List.cons b acc),
    }

#[partial]
def texts (ws : List ShellWord) : List String :=
    match ws {
        List.empty => List.empty,
        List.cons w rest => List.cons w.text (texts rest),
    }

def one_of (t : String) (ks : List String) : Bool :=
    List.any (fn (k : String) => String.beq k t) ks

def has (k : String) (ts : List String) : Bool :=
    List.any (fn (t : String) => String.beq k t) ts

def has_prefix (k : String) (ts : List String) : Bool :=
    List.any (fn (t : String) => String.starts_with k t) ts

/// A short-flag cluster (`-fdx`) holding `c`; never a `--long` flag.
pub def Danger.short_flag (c : String) (ts : List String) : Bool :=
    List.any (fn (t : String) => Bool.and (String.starts_with "-" t)
        (Bool.and (Bool.not (String.starts_with "--" t)) (String.contains t c))) ts

def is_disk_tool (n : String) : Bool :=
    String.starts_with "mkfs" n
        || one_of n ["mke2fs", "mkswap", "wipefs", "fdisk", "sfdisk", "gdisk", "sgdisk", "cfdisk", "parted", "blkdiscard"]

def systemctl_rule (ts : List String) : Option String :=
    if List.any (fn (t : String) => one_of t ["reboot", "poweroff", "halt", "kexec", "suspend", "hibernate"]) ts
    then Option.some "systemctl stops the machine"
    else Option.none

/// `kill -9 -1` signals every process the user owns.
def kill_rule (ts : List String) : Option String :=
    match List.last ts {
        Option.some t => if String.beq t "-1" then Option.some "kill -1 signals every process" else Option.none,
        Option.none => Option.none,
    }

def dd_rule (ts : List String) : Option String :=
    if has_prefix "of=" ts then Option.some "dd writes raw bytes over its target" else Option.none

def find_rule (ts : List String) : Option String :=
    if has "-delete" ts then Option.some "find -delete removes files"
    else if Bool.and (Bool.or (has "-exec" ts) (has "-execdir" ts)) (has_rm ts) then Option.some "find -exec rm removes files"
    else Option.none

def xargs_rule (ts : List String) : Option String :=
    if has_rm ts then Option.some "xargs rm removes files" else Option.none

def has_rm (ts : List String) : Bool :=
    List.any (fn (t : String) => one_of (Danger.base_name t) ["rm", "shred", "unlink"]) ts

// ── git ─────────────────────────────────────────────────────────────────

/// The git subcommand and its words, after the global options
/// (`-C dir`, `-c k=v`, `--git-dir=..`, `--no-pager`).
#[partial]
def git_sub (ts : List String) : List String :=
    match ts {
        List.empty => ts,
        List.cons t rest =>
            if Bool.or (String.beq t "-C") (String.beq t "-c") then git_sub (List.tail rest)
            else if String.starts_with "-" t then git_sub rest
            else ts,
    }

pub def Danger.git (ts : List String) : Option String :=
    match git_sub ts {
        List.empty => Option.none,
        List.cons sub rest => git_rule sub rest,
    }

def git_rule (sub : String) (ts : List String) : Option String :=
    if String.beq sub "push" then git_push ts
    else if String.beq sub "reset" then
        (if Bool.or (has "--hard" ts) (has "--merge" ts) then Option.some "git reset --hard discards uncommitted changes" else Option.none)
    else if String.beq sub "clean" then
        (if Bool.or (Danger.short_flag "f" ts) (has "--force" ts) then Option.some "git clean deletes untracked files" else Option.none)
    else if String.beq sub "checkout" then git_checkout ts
    else if String.beq sub "restore" then
        (if Bool.and (has "--staged" ts) (Bool.not (Bool.or (has "--worktree" ts) (Danger.short_flag "W" ts))) then Option.none
            else Option.some "git restore discards working-tree changes")
    else if String.beq sub "branch" then
        (if Bool.or (Danger.short_flag "D" ts) (Bool.and (Bool.or (has "--delete" ts) (Danger.short_flag "d" ts)) (Bool.or (has "--force" ts) (Danger.short_flag "f" ts)))
            then Option.some "git branch -D deletes an unmerged branch" else Option.none)
    else if String.beq sub "stash" then
        (if Bool.or (has "drop" ts) (has "clear" ts) then Option.some "git stash drop/clear discards stashed work" else Option.none)
    else if one_of sub ["filter-branch", "filter-repo"] then Option.some (String.concat "git " (String.concat sub " rewrites history"))
    else if String.beq sub "reflog" then
        (if has "expire" ts then Option.some "git reflog expire drops recovery points" else Option.none)
    else if String.beq sub "update-ref" then
        (if Danger.short_flag "d" ts then Option.some "git update-ref -d deletes a ref" else Option.none)
    else Option.none

def git_push (ts : List String) : Option String :=
    let forced : Bool := has_prefix "--force" ts || Danger.short_flag "f" ts || has "--mirror" ts in
    let plus : Bool := List.any (fn (t : String) => String.starts_with "+" t) ts in
    if Bool.or forced plus then Option.some "git push --force rewrites remote history"
    else if push_deletes ts then Option.some "git push deletes remote refs"
    else Option.none

/// A push that deletes remote refs (`--delete`, `-d`, `--prune`, a `:ref`
/// refspec).
def push_deletes (ts : List String) : Bool :=
    has "--delete" ts || Danger.short_flag "d" ts || has "--prune" ts
        || List.any (fn (t : String) => String.starts_with ":" t) ts

/// `git push --force-with-lease` and nothing harder. The lease makes git
/// REFUSE the push when the remote has moved past what the local clone
/// has fetched, so auto mode runs it; a bare `--force`, an `-f` cluster,
/// `--mirror`, a `+` refspec or a ref delete riding along still flags.
/// `name` is the command word as written (`/usr/bin/git` reads as `git`).
pub def Danger.lease_force_push (name : String) (args : List ShellWord) : Bool :=
    Bool.and (String.beq (Danger.base_name name) "git") (git_lease_only (texts args))

def git_lease_only (ts : List String) : Bool :=
    match git_sub ts {
        List.empty => false,
        List.cons sub rest =>
            Bool.and (String.beq sub "push")
                (Bool.and (has_prefix "--force-with-lease" rest)
                    (Bool.not (hard_force rest))),
    }

/// Everything a lease does not cover: the bare `--force`, a short-flag
/// cluster, `--mirror`, a `+` refspec, a ref delete.
def hard_force (ts : List String) : Bool :=
    Bool.or (has "--force" ts)
        (Bool.or (Danger.short_flag "f" ts)
            (Bool.or (has "--mirror" ts)
                (Bool.or (List.any (fn (t : String) => String.starts_with "+" t) ts)
                    (push_deletes ts))))

/// `git checkout -- <paths>`, `git checkout .` and `-f` overwrite local
/// changes.
def git_checkout (ts : List String) : Option String :=
    if has "--" ts || has "." ts || has "--force" ts || Danger.short_flag "f" ts
    then Option.some "git checkout discards working-tree changes"
    else Option.none

// ── hosts, packages, stores ─────────────────────────────────────────────

def gh_rule (ts : List String) : Option String :=
    match ts {
        List.cons area rest => match rest {
            List.cons verb _ =>
                if Bool.and (one_of area ["repo", "release"]) (one_of verb ["delete", "archive"])
                then Option.some (String.concat "gh " (String.concat area (String.concat " " (String.concat verb " cannot be undone here"))))
                else Option.none,
            List.empty => Option.none,
        },
        List.empty => Option.none,
    }

// ── read-only commands (plan mode) ──────────────────────────────────────
//
// Plan mode refuses `exec` outright, which also refused the one thing a plan
// needs: LOOKING. Reading the history to write a plan meant leaving plan
// mode, so the mode whose whole job is producing a plan could not `git log`,
// `git diff` or `gh pr view` (`denied: plan mode: only read tools run`, seen
// live in this very repo).
//
// The rule is an ALLOWLIST, not a denylist: a command is read-only only when
// it is one of the listed forms, and anything unrecognised fails. A denylist
// would let every git subcommand nobody thought about through, and git has
// plenty that write (`git gc`, `git worktree add`, `git submodule update`,
// `git notes add`, `git tag -d`).
//
// `Danger.read_only` judges ONE simple command; composing it across a whole
// line (pipes, `&&`, redirects, `$(..)` substitutions) is `Assess.read_only`'s
// job, because only the walk sees the whole script.

/// git subcommands that only read. Anything absent is refused, including
/// `gc`, `worktree`, `submodule`, `notes`, `config` without `--get`, and
/// every alias (an alias can name anything).
def git_read_subs : List String :=
    [
        "log", "diff", "show", "status", "blame", "shortlog", "describe",
        "rev-parse", "rev-list", "merge-base", "ls-files", "ls-tree",
        "cat-file", "for-each-ref", "grep", "whatchanged", "name-rev",
        "show-ref", "cherry", "count-objects", "var", "version", "help",
    ]

/// Flags that may ride on a read subcommand. `-p`/`-U`/`--unified` take a
/// value in the next word; the composition rule tolerates operands, and none
/// of these can write on their own.
def git_read_flags : List String :=
    [
        "--stat", "--shortstat", "--numstat", "--dirstat", "--name-only",
        "--name-status", "--oneline", "--graph", "--decorate",
        "--abbrev-commit", "--no-color", "--color", "--color=always",
        "--patch", "-p", "--unified", "-U", "--format", "--pretty", "--date",
        "--topo-order", "--reverse", "--first-parent", "--root", "--all",
        "-n", "--since", "--until", "--author", "--grep", "-S", "-G",
        "--follow", "--no-patch", "-s", "--quiet", "--exit-code", "--cached",
        "--staged", "--stat-count", "--raw", "--word-diff", "--check",
        "--summary", "--full-index", "--binary", "--relative", "--find-renames",
        "-M", "-C", "--find-copies", "--no-renames", "--merge-base",
        "--left-right", "--cherry-pick", "--not", "--count", "--no-merges",
        "--merges", "--boundary", "--full-history", "--simplify-by-decoration",
        "--walk-reflogs", "--abbrev", "--long", "--short", "--branch",
        "--show-signature", "--no-notes", "--notes", "--ignore-all-space",
        "-w", "--ignore-space-change", "--ignore-blank-lines",
    ]

/// A read subcommand with a flag that turns it into a writer or escapes the
/// repo: `git diff --output=<f>` writes a file, `--no-index` diffs arbitrary
/// paths, and `-o` is `--output` short.
def git_read_flag_writes (ts : List String) : Bool :=
    List.any (fn (t : String) =>
        Bool.or (String.beq t "--no-index")
            (Bool.or (String.beq t "-o")
                (Bool.or (String.beq t "--output") (String.starts_with "--output=" t)))) ts

/// `git <sub> ...` reads and writes nothing.
pub def Danger.git_read_only (ts : List String) : Bool :=
    match git_sub ts {
        List.empty => false,
        List.cons sub rest =>
            if Bool.not (one_of sub git_read_subs) then false
            else if git_read_flag_writes rest then false
            else if sub_is_writing sub rest then false
            else true,
    }

/// Two subcommands are read-shaped but have a writing mode.
def sub_is_writing (sub : String) (ts : List String) : Bool :=
    // `git diff --no-index` is covered by the flag; `git show-ref --verify`
    // and `git tag` do not write, but `git grep -O` runs a pager command.
    Bool.and (String.beq sub "grep") (one_of "-O" ts)

/// gh areas and the verbs that only read. `gh api` is judged separately
/// (below): it can do anything, so it is read-only only when the method is
/// absent or GET.
def gh_read_verbs : List (Pair String String) :=
    [
        Pair.pair "pr" "view", Pair.pair "pr" "list", Pair.pair "pr" "diff",
        Pair.pair "pr" "checks", Pair.pair "pr" "status", Pair.pair "pr" "comment",
        Pair.pair "issue" "view", Pair.pair "issue" "list",
        Pair.pair "repo" "view", Pair.pair "repo" "list",
        Pair.pair "run" "view", Pair.pair "run" "list",
        Pair.pair "release" "view", Pair.pair "release" "list",
        Pair.pair "workflow" "view", Pair.pair "workflow" "list",
        Pair.pair "label" "list", Pair.pair "search" "issues",
        Pair.pair "search" "prs", Pair.pair "search" "repos",
        Pair.pair "auth" "status", Pair.pair "status" "",
    ]

def gh_pair_is (area : String) (verb : String) (p : Pair String String) : Bool :=
    match p {
        Pair.pair a v => Bool.and (String.beq a area) (String.beq v verb),
    }

/// The method a `-X`/`--method` flag names: the word after it, or `""` when
/// the flag ends the command. `""` matches neither `GET` nor `get`, so a
/// bare `-X` with no method falls to the writing side and needs approval.
/// Takes the REMAINDER of the words, not an `Option`: `rest` is a
/// `List String`, so matching it against `Option` patterns is a type error
/// (which the checker can only report as an ambiguous `none`, since its
/// fallback resolves the inductive by constructor name).
def gh_method_value (rest : List String) : Option String :=
    match rest {
        List.empty => Option.some "",
        List.cons v _ => Option.some v,
    }

/// The HTTP method `gh api` was asked for: `-X POST`, `--method POST`, or
/// the `-X`/`--method` value in the next word.
def gh_api_method (ts : List String) : Option String :=
    match ts {
        List.empty => Option.none,
        List.cons t rest =>
            if String.beq t "-X" then gh_method_value rest
            else if String.beq t "--method" then gh_method_value rest
            else if String.starts_with "-X" t then Option.some (String.drop 2 t)
            else if String.starts_with "--method=" t then Option.some (String.drop 9 t)
            else gh_api_method rest,
    }

/// `gh <area> <verb> ...` reads. `gh api` reads only on an explicit or
/// implied GET; `gh pr comment` is the one writing verb kept, because a
/// comment is additive and reversible -- drop it if you want plan mode
/// strictly non-mutating.
pub def Danger.gh_read_only (ts : List String) : Bool :=
    match ts {
        List.empty => false,
        List.cons area rest =>
            if String.starts_with "-" area then false
            else if String.beq area "api" then match gh_api_method rest {
                Option.none => true,
                Option.some m => Bool.or (String.beq m "GET") (String.beq m "get"),
            }
            else match rest {
                List.empty => false,
                List.cons verb _ =>
                    if String.starts_with "-" verb then false
                    else List.any (gh_pair_is area verb) gh_read_verbs,
            },
    }

/// One simple command reads and writes nothing. `name` is the command word
/// (`/usr/bin/git` reads as `git`); `ts` are its arguments.
pub def Danger.read_only (name : String) (ts : List String) : Bool :=
    let n : String := Danger.base_name name in
    if String.beq n "git" then Danger.git_read_only ts
    else if String.beq n "gh" then Danger.gh_read_only ts
    else if one_of n plain_read_names then Bool.not (plain_read_writes n ts)
    else false

/// The everyday readers. Each is checked by `plain_read_writes` for the
/// flags that turn it into a writer, because several have one: `find
/// -delete`, `grep -O` (runs a pager command), `cat >` (a redirect, which
/// the composition rule catches), `sort -o <file>`, `date -s`, `env -0`
/// (harmless), `printf` with a format that writes (it cannot).
def plain_read_names : List String :=
    [
        "ls", "cat", "head", "tail", "wc", "grep", "rg", "find", "stat",
        "file", "pwd", "echo", "printf", "which", "type", "sort", "uniq",
        "cut", "tr", "basename", "dirname", "realpath", "date", "env",
        "printenv", "test", "true", "false", "column", "jq", "diff", "comm",
        "nl", "od",
    ]

/// The writing flags on the otherwise-plain readers. `sort -o` writes a
/// file, `date -s` sets the clock, `grep -O` runs a pager command, and
/// `find -delete`/`-exec` do anything at all.
def plain_read_writes (n : String) (ts : List String) : Bool :=
    if String.beq n "find" then has_find_write ts
    else if String.beq n "grep" then has "-O" ts
    else if String.beq n "sort" then has "-o" ts
    else if String.beq n "date" then has "-s" ts
    else false

def has_find_write (ts : List String) : Bool :=
    Bool.or (has "-delete" ts) (Bool.or (has "-exec" ts) (has "-execdir" ts))

def publish_rule (n : String) (ts : List String) : Option String :=
    if Bool.or (has "publish" ts) (Bool.or (has "upload" ts) (Bool.and (String.beq n "gem") (has "push" ts)))
    then Option.some (String.concat n " publishes a package")
    else Option.none

def nix_gc_rule (ts : List String) : Option String :=
    if Bool.or (has "-d" ts) (has_prefix "--delete-old" ts) then Option.some "nix-collect-garbage -d deletes old generations"
    else Option.none

def prune_rule (n : String) (ts : List String) : Option String :=
    if has "prune" ts then Option.some (String.concat n " prune deletes containers, images or volumes")
    else if Bool.and (has "system" ts) (has "reset" ts) then Option.some (String.concat n " system reset deletes everything")
    else Option.none
