/// Where a pick reaches: file targets, command paths, `cd`, redirects and
/// the expansions the gate cannot read.
use weaver::assess {Assessment, Reach, Assess.command, Assess.path, Assess.pick, Assess.scope_line}
use shuttle::gate {Pick, Capability}
use std::path {Path, Path.to_string}
use std::list {List.intercalate}
use json::json {Json, Json.make_object, Json.make_str}
use std::map {Map, BTreeMap}

def root : Option Path := Option.some (Path.path "/repo")

/// `inside`, `unknown`, or `outside:` and the paths.
def shape (a : Assessment) : String :=
    match a.scope {
        Reach.inside => "inside",
        Reach.scratch => "scratch",
        Reach.unknown => "unknown",
        Reach.outside ps => String.concat "outside:" (List.intercalate "," (List.map Path.to_string ps)),
    }

def cmd (s : String) : String := shape (Assess.command root Option.none s)

#[test]
def test_commands_without_outside_paths_are_inside : Bool :=
    String.beq (cmd "cargo test -p core") "inside"
        && String.beq (cmd "ls src/ && cat ./README.md") "inside"
        && String.beq (cmd "git log origin/main --oneline") "inside"
        && String.beq (cmd "make 2>/dev/null > build/out.log") "inside"
        && String.beq (cmd "curl https://example.com/x") "inside"

#[test]
def test_outside_paths_are_listed : Bool :=
    String.beq (cmd "cat /etc/hosts") "outside:/etc/hosts"
        && String.beq (cmd "ls ../other") "outside:/other"
        && String.beq (cmd "cp a.txt ~/backup/") "outside:~/backup/"
        && String.beq (cmd "echo hi > /tmp/x") "outside:/tmp/x"
        && String.beq (cmd "tool --out=/var/log/x") "outside:/var/log/x"

#[test]
def test_cd_moves_the_base : Bool :=
    String.beq (cmd "cd src && ls ../docs") "inside"
        && String.beq (cmd "cd .. && ls ../x") "outside:/,/x"
        && String.beq (cmd "cd && ls") "outside:~"
        && String.beq (cmd "cd - && ls") "unknown"

#[test]
def test_expansions_are_unknown : Bool :=
    String.beq (cmd "ls $HOME/x") "unknown"
        && String.beq (cmd "echo 'unterminated") "unknown"
        && String.beq (cmd "echo $USER") "inside"

/// A substituted or `sh -c` command is scanned too.
#[test]
def test_nested_commands_are_scanned : Bool :=
    String.beq (cmd "echo $(cat /etc/passwd)") "outside:/etc/passwd"
        && String.beq (cmd "bash -c 'cat /etc/shadow'") "outside:/etc/shadow"
        && String.beq (cmd "sh -c \"ls src\"") "inside"

#[test]
def test_file_targets : Bool :=
    String.beq (shape (Assess.path root Option.none "src/a.mo")) "inside"
        && String.beq (shape (Assess.path root Option.none "/repo/b.mo")) "inside"
        && String.beq (shape (Assess.path root Option.none "/repo-evil/b.mo")) "outside:/repo-evil/b.mo"
        && String.beq (shape (Assess.path Option.none Option.none "src/a.mo")) "unknown"

def shell_pick (command : String) : Pick :=
    let input : Json := Json.make_object (Map.insert "command" (Json.make_str command) BTreeMap.empty) in
    { name := "shell", cap := Capability.exec, input := input }

/// A `shell` pick is judged by its command's words.
#[test]
def test_shell_pick_reads_the_command : Bool :=
    String.beq (shape (Assess.pick root Option.none (shell_pick "ls src"))) "inside"
        && String.beq (shape (Assess.pick root Option.none (shell_pick "cat /srv/x"))) "outside:/srv/x"

#[test]
def test_scope_lines : Bool :=
    String.beq (Assess.scope_line root Reach.inside) "inside /repo"
        && String.beq (Assess.scope_line root (Reach.outside [Path.path "/etc/hosts"])) "outside the workspace: /etc/hosts"
        && String.beq (Assess.scope_line root Reach.unknown) "can't tell where this runs"

// ── the session scratch dir ─────────────────────────────────────────────

def scratch : Option Path := Option.some (Path.path "/home/u/.w/s-1/scratch")

def scmd (s : String) : String := shape (Assess.command root scratch s)

#[test]
def test_scratch_paths_are_scratch : Bool :=
    String.beq (scmd "cd /home/u/.w/s-1/scratch && rm -rf *") "scratch"
        && String.beq (scmd "rm -rf $WEAVER_SCRATCH/build") "scratch"
        && String.beq (scmd "cd $WEAVER_SCRATCH && make") "scratch"
        && String.beq (shape (Assess.path root scratch "/home/u/.w/s-1/scratch/a.mo")) "scratch"
        && String.beq (shape (Assess.path root scratch "/home/u/.w/s-1/scratch")) "scratch"

#[test]
def test_a_mixed_pick_is_not_scratch : Bool :=
    String.beq (scmd "rm -rf /home/u/.w/s-1/scratch/x && rm src/a.mo") "inside"

#[test]
def test_a_pathless_command_runs_in_the_workspace : Bool :=
    String.beq (scmd "make test") "inside"

#[test]
def test_other_variables_stay_dynamic : Bool :=
    String.beq (scmd "rm -rf $HOME/x") "unknown"

#[test]
def test_a_scratch_scope_line : Bool :=
    String.beq (Assess.scope_line root Reach.scratch) "inside the scratch directory"

/// A script that ASSIGNS either name loses the expansion: the shell could
/// point the variable anywhere, so the word stays dynamic.
#[test]
def test_an_assignment_disables_the_scratch_expansion : Bool :=
    String.beq (scmd "WEAVER_SCRATCH=$HOME rm -rf \"$WEAVER_SCRATCH\"/Documents") "unknown"
        && String.beq (scmd "export TMPDIR=/elsewhere; rm -rf \"$TMPDIR\"/x") "unknown"
        && String.beq (scmd "rm -rf \"$WEAVER_SCRATCH\"/build") "scratch"

// ── read-only lines (what plan mode may run) ───────────────────────────
//
// `Assess.read_only` is the gate's proof that a command line only LOOKS.
// It is an allowlist composed over the whole line, so every vector that
// can turn `git log` into a writer must fail it: an output redirect, a
// second command chained on, a pipe into a writer, a substitution, a
// write-shaped flag, a dynamic word, an unparseable line.

// Field access on a PARENTHESIZED receiver -- `.read_only` on the result of
// `Assess.command` -- is accepted by the self-hosted compiler but NOT lowered
// by the Rust host, which reports `infix operator (.) has no entry in the
// lowering pass's infix table` (there, `.` is not an `infix` declaration but
// the parser's own field separator). Hence the annotated bind, which is the
// idiom every other test in this file already uses.
def ro (cmd : String) : Bool :=
    let a : Assessment := Assess.command root Option.none cmd in
    a.read_only

#[test]
def test_git_read_commands_are_read_only : Bool :=
    ro "git log --oneline -5"
        && ro "git diff HEAD~2"
        && ro "git show c6f9e5f5"
        && ro "git status --short"
        && ro "git blame motes/weaver/src/policy.mo"
        && ro "git rev-parse HEAD"
        && ro "git log --stat --all"

#[test]
def test_gh_read_commands_are_read_only : Bool :=
    ro "gh pr view 346"
        && ro "gh pr list"
        && ro "gh pr diff 346"
        && ro "gh pr checks 346"
        && ro "gh issue view 12"
        && ro "gh api repos/o/r/pulls/1"

/// The writers, and the read-shaped commands with a writing mode.
#[test]
def test_writing_commands_are_not_read_only : Bool :=
    Bool.not (ro "git push origin main")
        && Bool.not (ro "git commit -m x")
        && Bool.not (ro "git checkout -b b")
        && Bool.not (ro "git gc")
        && Bool.not (ro "git worktree add /tmp/w")
        && Bool.not (ro "git submodule update --init")
        && Bool.not (ro "git tag -d v1")
        && Bool.not (ro "gh pr create --title x")
        && Bool.not (ro "gh pr merge 1")
        && Bool.not (ro "gh api -X DELETE repos/o/r")
        && Bool.not (ro "gh api --method POST repos/o/r")

/// `gh api`'s method may arrive as `-X POST` (value in the next word),
/// `--method POST`, and the glued `-XPOST`/`--method=POST`. All four name the
/// same method and all four must land on the writing side; the explicit GET
/// forms must stay read-only. The glued forms are the ones a `-X`-only scan
/// would miss.
#[test]
def test_gh_api_method_is_read_in_every_spelling : Bool :=
    ro "gh api -X GET repos/o/r"
        && ro "gh api --method GET repos/o/r"
        && ro "gh api -XGET repos/o/r"
        && ro "gh api --method=GET repos/o/r"
        && ro "gh api repos/o/r"
        && Bool.not (ro "gh api -X DELETE repos/o/r")
        && Bool.not (ro "gh api --method DELETE repos/o/r")
        && Bool.not (ro "gh api -XDELETE repos/o/r")
        && Bool.not (ro "gh api --method=DELETE repos/o/r")

/// A `-X`/`--method` flag with NO value after it reads as an unknown method,
/// which must fall to the writing side rather than the reading one: `gh api
/// -X` alone cannot be proven a read, and guessing "read" is the unsafe
/// direction. (This is the branch `gh_method_value`'s `""` result feeds.)
#[test]
def test_gh_api_flag_with_no_value_is_not_read_only : Bool :=
    Bool.not (ro "gh api -X")
        && Bool.not (ro "gh api --method")

/// `git diff --output=<f>` writes a file: a read subcommand with a writing
/// flag must fail, or the allowlist would be a hole.
#[test]
def test_git_read_sub_with_a_writing_flag_is_not_read_only : Bool :=
    Bool.not (ro "git diff --output=/tmp/x HEAD")
        && Bool.not (ro "git diff --no-index a b")
        && Bool.not (ro "git grep -O vim pattern")

/// The composition rule: a read-only command cannot carry a writer along.
#[test]
def test_a_chained_writer_is_not_read_only : Bool :=
    Bool.not (ro "git log && rm -rf x")
        && Bool.not (ro "git log; touch /tmp/x")
        && Bool.not (ro "git log | sh")
        && Bool.not (ro "gh pr view 1 && gh pr merge 1")

/// An output redirect writes, whatever the command.
#[test]
def test_an_output_redirect_is_not_read_only : Bool :=
    Bool.not (ro "git log > /tmp/out")
        && Bool.not (ro "git diff >> /tmp/out")
        && ro "git diff < /dev/null"

/// A substitution is text the allowlist never saw.
#[test]
def test_a_substitution_is_not_read_only : Bool :=
    Bool.not (ro "git log $(rm -rf x)")
        && Bool.not (ro "$(which git) log")
        && Bool.not (ro "git log `whoami`")

/// A dynamic word could expand to a flag at run time, so it ends the claim.
#[test]
def test_a_dynamic_word_is_not_read_only : Bool :=
    Bool.not (ro "git log $BRANCH")

/// A line the tokenizer cannot read is never read-only.
#[test]
def test_an_unparseable_line_is_not_read_only : Bool :=
    Bool.not (ro "git log 'unterminated")

/// Non-git readers still count, and their own writing flags still fail.
#[test]
def test_plain_readers_are_read_only : Bool :=
    ro "ls -la motes/weaver/src"
        && ro "cat AGENTS.md"
        && ro "grep -n policy motes/weaver/src/lib.mo"
        && ro "wc -l motes/weaver/src/policy.mo"
        && ro "sort -n file"
        && Bool.not (ro "sort -o /tmp/x file")
        && Bool.not (ro "find . -delete")
        && Bool.not (ro "date -s 2020-01-01")
