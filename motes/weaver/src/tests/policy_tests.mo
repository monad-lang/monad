/// The policy engine tests -- weaver.md Phase 2's acceptance: every
/// cell of `Capability x Mode` pinned, the mode state machine's
/// transitions pinned, the `auto` warning flag pinned. All pure, no
/// I/O -- the point of the decision table being a function.
use weaver::policy {
    Mode, Decision, Policy.decide, Policy.decide_auto, Policy.classified, Verdict, AutoDanger,
    Mode.parse, Mode.approve_plan, Mode.resolve, Mode.is_auto, Mode.show, Mode.cycle,
}
use shuttle::gate {Capability}
use weaver::assess {Assessment, Reach, Assess.command}
use std::path {Path}

/// Structural equality on `Decision`, payload included: the refusal
/// reason is part of the contract (the model and the user both read it).
def decision_eq (a : Decision) (b : Decision) : Bool :=
    match a {
        Decision.allow => match b { Decision.allow => true, _ => false },
        Decision.ask => match b { Decision.ask => true, _ => false },
        Decision.refuse r => match b { Decision.refuse r2 => r == r2, _ => false },
    }

/// A pick inside the workspace, flagged by no rule: the plain cell.
def plain : Assessment :=
    let a : Assessment := { scope := Reach.inside, danger := Option.none,
        force_lease := Option.none, outside_write := Option.none, read_only := false } in
    a

def reaching (scope : Reach) : Assessment :=
    let a : Assessment := { scope := scope, danger := Option.none, force_lease := Option.none,
        outside_write := Option.none, read_only := false } in
    a

/// One cell of the table: the decision for (cap, mode) is `expected`.
def cell (cap : Capability) (mode : Mode) (expected : Decision) : Bool :=
    decision_eq (Policy.decide cap mode plain) expected

/// A cell the assessment splits.
def cell_at (cap : Capability) (mode : Mode) (a : Assessment) (expected : Decision) : Bool :=
    decision_eq (Policy.decide cap mode a) expected

/// The plan-mode refusal reason for a non-`exec` pick, exactly as
/// `Policy.decide` spells it.
def plan_refusal : String :=
    "plan mode: only read tools run; produce a plan, then switch with /mode"

/// The `exec` refusal, which is the one plan mode can now OVERRIDE.
def plan_exec_refusal : String :=
    String.concat "plan mode: only read-only commands run (git log/diff/show/status/blame, "
        (String.concat "gh pr view/list/diff/checks; no redirects, pipes to writers, or "
            "substitutions). Produce a plan, then switch with /mode")

/// The decision table, all 16 cells (Capability x Mode), one test per
/// mode. Deliberately four short chains instead of one 16-term `&&`: the
/// self-hosted checker's cost grows sharply with chain length (a 16-term
/// chain of `cell` calls took minutes; four 4-term chains take seconds).
#[test]
def test_decision_table_manual : Bool :=
    // manual asks for everything
    cell Capability.read Mode.manual Decision.ask
        && cell Capability.write Mode.manual Decision.ask
        && cell Capability.exec Mode.manual Decision.ask
        && cell Capability.net Mode.manual Decision.ask

/// Plan mode: reads always; a read-only command too (the whole point of the
/// `read_only` split); writes and the network still refused.
#[test]
def test_decision_table_plan : Bool :=
    cell Capability.read Mode.plan Decision.allow
        && cell Capability.write Mode.plan (Decision.refuse plan_refusal)
        && cell Capability.exec Mode.plan (Decision.refuse plan_exec_refusal)
        && cell Capability.net Mode.plan (Decision.refuse plan_refusal)

#[test]
def test_decision_table_allow_edit : Bool :=
    // allow_edit passes read and write, asks for exec and net
    cell Capability.read Mode.allow_edit Decision.allow
        && cell Capability.write Mode.allow_edit Decision.allow
        && cell Capability.exec Mode.allow_edit Decision.ask
        && cell Capability.net Mode.allow_edit Decision.ask

#[test]
def test_decision_table_auto : Bool :=
    // auto allows everything
    cell Capability.read Mode.auto Decision.allow
        && cell Capability.write Mode.auto Decision.allow
        && cell Capability.exec Mode.auto Decision.allow
        && cell Capability.net Mode.auto Decision.allow

/// `allow_edit` lets an edit through only inside the workspace: an edit
/// outside it, or one whose target cannot be read, asks. The other modes
/// do not split on scope.
#[test]
def test_allow_edit_asks_for_an_edit_outside_the_workspace : Bool :=
    let out : Assessment := reaching (Reach.outside [Path.path "/etc/hosts"]) in
    let unknown : Assessment := reaching Reach.unknown in
    cell_at Capability.write Mode.allow_edit out Decision.ask
        && cell_at Capability.write Mode.allow_edit unknown Decision.ask
        && cell_at Capability.read Mode.allow_edit out Decision.allow
        && cell_at Capability.write Mode.manual out Decision.ask
        && cell_at Capability.write Mode.plan out (Decision.refuse plan_refusal)
        && cell_at Capability.read Mode.auto out Decision.allow

/// `auto` refuses a destructive pick or a write outside the workspace
/// outright -- no human is in the loop. Every other mode decides as it
/// would anyway (manual already asks, plan refuses).
#[test]
def test_auto_refuses_a_flagged_pick : Bool :=
    let flagged : Assessment := { scope := Reach.inside,
        danger := Option.some "git push --force rewrites remote history",
        force_lease := Option.none,
        outside_write := Option.none, read_only := false } in
    let writes_out : Assessment := { scope := Reach.outside [Path.path "/etc/motd"],
        danger := Option.none, force_lease := Option.none,
        outside_write := Option.some "writes outside the workspace: /etc/motd",
        read_only := false } in
    cell_at Capability.exec Mode.auto flagged (Decision.refuse "auto mode: refused a dangerous command: git push --force rewrites remote history")
        && cell_at Capability.write Mode.auto writes_out (Decision.refuse "auto mode: refused: writes outside the workspace: /etc/motd")
        && cell_at Capability.write Mode.auto flagged (Decision.refuse "auto mode: refused a dangerous command: git push --force rewrites remote history")
        && cell_at Capability.exec Mode.manual flagged Decision.ask
        // plan refuses a FLAGGED command with the exec refusal (it is not
        // read-only); the non-exec refusal still names the plan-mode rule.
        && cell_at Capability.exec Mode.plan flagged (Decision.refuse plan_exec_refusal)

/// Auto mode runs a lease-only force push end to end: `--force-with-lease`
/// makes git REFUSE rather than clobber remote work the clone has not
/// fetched, so the scan diverts it out of `danger` and the auto cell
/// allows it. Anything harder -- a bare `--force`, an `-f` cluster,
/// `--mirror`, a `+` refspec, a ref delete riding along, or any other
/// danger on the same line -- still refuses.
def auto_allows (cmd : String) : Bool :=
    let a : Assessment := Assess.command (Option.some (Path.path "/repo")) Option.none cmd in
    decision_eq (Policy.decide Capability.exec Mode.auto a) Decision.allow

#[test]
def test_auto_allows_a_lease_force_push : Bool :=
    auto_allows "git push --force-with-lease origin main"
        && auto_allows "git push --force-with-lease=main:abc123 origin main"
        && Bool.not (auto_allows "git push --force origin main")
        && Bool.not (auto_allows "git push -f origin main")
        && Bool.not (auto_allows "git push --mirror")
        && Bool.not (auto_allows "git push origin +main")
        && Bool.not (auto_allows "git push --force --force-with-lease origin main")
        && Bool.not (auto_allows "git push --force-with-lease --delete origin old")
        && Bool.not (auto_allows "git push --force-with-lease origin main && rm -rf /")

// ── The mode state machine ──────────────────────────────────────────────

/// `/plan approve` drops plan mode to the named target mode.
#[test]
def test_plan_approve_drops_plan_mode : Bool :=
    mode_eq (Mode.approve_plan Mode.manual Mode.plan) Mode.manual
        && mode_eq (Mode.approve_plan Mode.allow_edit Mode.plan) Mode.allow_edit

/// `/plan approve` outside plan mode is a no-op: there is no plan to
/// approve, and the command must not change the mode by accident.
#[test]
def test_plan_approve_is_noop_outside_plan_mode : Bool :=
    mode_eq (Mode.approve_plan Mode.manual Mode.manual) Mode.manual
        && mode_eq (Mode.approve_plan Mode.manual Mode.allow_edit) Mode.allow_edit
        && mode_eq (Mode.approve_plan Mode.manual Mode.auto) Mode.auto

/// `/mode` accepts exactly the four names and rejects everything else.
#[test]
def test_mode_parse : Bool :=
    mode_opt_eq (Mode.parse "manual") (Option.some Mode.manual)
        && mode_opt_eq (Mode.parse "plan") (Option.some Mode.plan)
        && mode_opt_eq (Mode.parse "allow_edit") (Option.some Mode.allow_edit)
        && mode_opt_eq (Mode.parse "auto") (Option.some Mode.auto)
        && mode_opt_eq (Mode.parse "Manual") Option.none
        && mode_opt_eq (Mode.parse "fast") Option.none
        && mode_opt_eq (Mode.parse "") Option.none

/// `parse (show m)` round-trips: what the status bar prints is what
/// `/mode` accepts.
#[test]
def test_mode_show_parse_roundtrip : Bool :=
    roundtrip Mode.manual && roundtrip Mode.plan
        && roundtrip Mode.allow_edit && roundtrip Mode.auto

// ── Tab's mode cycle ─────────────────────────────────────────────────────

/// Tab cycles through every mode in the table's display order and is
/// back where it started on the fifth press.
#[test]
def test_mode_cycle_order : Bool :=
    mode_eq (Mode.cycle Mode.manual) Mode.plan
        && mode_eq (Mode.cycle Mode.plan) Mode.allow_edit
        && mode_eq (Mode.cycle Mode.allow_edit) Mode.auto
        && mode_eq (Mode.cycle Mode.auto) Mode.manual

#[test]
def test_mode_cycle_is_a_full_loop : Bool :=
    mode_eq (Mode.cycle (Mode.cycle (Mode.cycle (Mode.cycle Mode.manual)))) Mode.manual

// ── Startup mode resolution ─────────────────────────────────────────────

#[test]
def test_mode_resolve_flag_beats_settings : Bool :=
    match Mode.resolve (Option.some "auto") (Option.some Mode.plan) {
        Result.ok m => Mode.is_auto m,
        Result.err _ => false,
    }

#[test]
def test_mode_resolve_settings_when_no_flag : Bool :=
    match Mode.resolve Option.none (Option.some Mode.allow_edit) {
        Result.ok m => mode_eq m Mode.allow_edit,
        Result.err _ => false,
    }

#[test]
def test_mode_resolve_defaults_to_manual : Bool :=
    match Mode.resolve Option.none Option.none {
        Result.ok m => mode_eq m Mode.manual,
        Result.err _ => false,
    }

#[test]
def test_mode_resolve_rejects_an_unknown_flag : Bool :=
    match Mode.resolve (Option.some "fast") Option.none {
        Result.ok _ => false,
        Result.err _ => true,
    }

// ── helpers ─────────────────────────────────────────────────────────────

def mode_eq (a : Mode) (b : Mode) : Bool :=
    match a {
        Mode.manual => match b { Mode.manual => true, _ => false },
        Mode.plan => match b { Mode.plan => true, _ => false },
        Mode.allow_edit => match b { Mode.allow_edit => true, _ => false },
        Mode.auto => match b { Mode.auto => true, _ => false },
    }

def mode_opt_eq (a : Option Mode) (b : Option Mode) : Bool :=
    match a {
        Option.none => match b { Option.none => true, _ => false },
        Option.some m => match b { Option.some m2 => mode_eq m m2, _ => false },
    }

def roundtrip (m : Mode) : Bool :=
    mode_opt_eq (Mode.parse (Mode.show m)) (Option.some m)

// ── auto mode with a classifier verdict ─────────────────────────────────

def flagged : Assessment :=
    let a : Assessment := { scope := Reach.inside,
        danger := Option.some "deletes files", force_lease := Option.none,
        outside_write := Option.none,
        read_only := false } in
    a

def outside_write : Assessment :=
    let a : Assessment := { scope := Reach.unknown, danger := Option.none,
        force_lease := Option.none,
        outside_write := Option.some "writes outside the workspace: /etc/x",
        read_only := false } in
    a

def auto_cell (cap : Capability) (a : Assessment) (v : Option Verdict) (d : AutoDanger) (expected : Decision) : Bool :=
    decision_eq (Policy.decide_auto cap a v d) expected

/// Every verdict cell: safe runs (flagged or not), dangerous refuses with
/// the reason or asks, and no verdict is the static auto rule (which now
/// refuses a flagged or outside-write pick).
#[test]
def test_decide_auto_every_cell : Bool :=
    let r : String := "auto mode: the classifier blocked this: pushes" in
    let sd : String := "auto mode: refused a dangerous command: deletes files" in
    let so : String := "auto mode: refused: writes outside the workspace: /etc/x" in
    auto_cell Capability.exec plain (Option.some Verdict.safe) AutoDanger.refuse_it Decision.allow
        && auto_cell Capability.exec flagged (Option.some Verdict.safe) AutoDanger.refuse_it Decision.allow
        && auto_cell Capability.exec plain (Option.some (Verdict.dangerous "pushes")) AutoDanger.refuse_it (Decision.refuse r)
        && auto_cell Capability.exec plain (Option.some (Verdict.dangerous "pushes")) AutoDanger.ask_human Decision.ask
        && auto_cell Capability.exec plain Option.none AutoDanger.refuse_it Decision.allow
        && auto_cell Capability.exec flagged Option.none AutoDanger.refuse_it (Decision.refuse sd)
        && auto_cell Capability.write outside_write Option.none AutoDanger.refuse_it (Decision.refuse so)

/// What the classifier judges: code that reaches outside, the network, and
/// an outside write. In-repo code is NOT classified (auto runs it).
#[test]
def test_classified_picks : Bool :=
    Bool.not (Policy.classified Capability.exec plain)
        && Bool.not (Policy.classified Capability.exec (reaching Reach.scratch))
        && Bool.not (Policy.classified Capability.write plain)
        && Bool.not (Policy.classified Capability.read plain)

#[test]
def test_outside_code_and_the_net_are_classified : Bool :=
    let out : Assessment := reaching (Reach.outside [Path.path "/etc/hosts"]) in
    Policy.classified Capability.exec out
        && Policy.classified Capability.exec (reaching Reach.unknown)
        && Policy.classified Capability.net plain
        && Policy.classified Capability.write outside_write

// ── plan mode runs read-only commands ──────────────────────────────────
//
// The mode whose whole job is producing a plan could not `git log`: `exec`
// was refused wholesale, so reading the history meant leaving plan mode.
// These pin the split: a read-only line runs, everything that can write
// does not.

/// A read-only pick: the allowlist vouched for every command in it.
def readonly : Assessment :=
    let a : Assessment := { scope := Reach.inside, danger := Option.none,
        force_lease := Option.none, outside_write := Option.none, read_only := true } in
    a

#[test]
def test_plan_runs_a_read_only_command : Bool :=
    cell_at Capability.exec Mode.plan readonly Decision.allow

/// A command that is NOT on the allowlist is still refused: the split only
/// widens plan mode to the allowlist, never to `exec` in general.
#[test]
def test_plan_still_refuses_a_command_that_is_not_read_only : Bool :=
    cell_at Capability.exec Mode.plan plain (Decision.refuse plan_exec_refusal)

/// The read-only flag does not unlock a write: `read_only` widens `exec`
/// only, and a write stays refused even when the assessment says the line
/// read.
#[test]
def test_plan_read_only_does_not_unlock_write_or_net : Bool :=
    decision_eq (Policy.decide Capability.write Mode.plan readonly) (Decision.refuse plan_refusal)
        && decision_eq (Policy.decide Capability.net Mode.plan readonly) (Decision.refuse plan_refusal)

/// And it changes nothing outside plan mode: the flag is consulted only by
/// the plan arm, so every other mode's cells are unmoved.
#[test]
def test_read_only_flag_is_plan_only : Bool :=
    decision_eq (Policy.decide Capability.exec Mode.allow_edit readonly) Decision.ask
        && decision_eq (Policy.decide Capability.exec Mode.manual readonly) Decision.ask

/// The end-to-end shape: a real command line through the assessment and the
/// policy, which is what the gate does for a `shell` pick. This is the test
/// that would have caught the read-only flag being wired to nothing.
def plan_allows (cmd : String) : Bool :=
    let a : Assessment := Assess.command (Option.some (Path.path "/repo")) Option.none cmd in
    decision_eq (Policy.decide Capability.exec Mode.plan a) Decision.allow

#[test]
def test_plan_allows_the_read_only_commands_a_plan_needs : Bool :=
    plan_allows "git log --oneline -5"
        && plan_allows "git diff HEAD~1"
        && plan_allows "git show HEAD"
        && plan_allows "git status --short"
        && plan_allows "gh pr view 346"
        && plan_allows "gh pr diff 346"
        && plan_allows "gh pr checks 346"

#[test]
def test_plan_refuses_every_write_vector : Bool :=
    Bool.not (plan_allows "git push origin main")
        && Bool.not (plan_allows "git log > /tmp/x")
        && Bool.not (plan_allows "git log && rm -rf src")
        && Bool.not (plan_allows "git log | sh")
        && Bool.not (plan_allows "rm -rf src")
        && Bool.not (plan_allows "gh pr merge 346")
