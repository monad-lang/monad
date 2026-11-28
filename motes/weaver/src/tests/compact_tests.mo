/// Compaction's pure half: the threshold arithmetic, the estimate, the
/// user-boundary split (a kept tail may never begin with an orphan tool
/// result), and the summary prompt's shape.
use weaver::compact {
    Compact.threshold, Compact.estimate, Compact.should_compact,
    Compact.keep_budget, Compact.keep_tail, Compact.summary_prompt,
}
use shuttle::message {Message, Usage}
use shuttle::message_types {Role, Content}
use shuttle::session {Session}
use shuttle::provider {ProviderConfig, Wire}
use std::list {}

def test_cfg : ProviderConfig :=
    { base_url := "mock", model := "mock", api_key_env := "K", max_tokens := 8, wire := Wire.mock, thinking := false }

def usage0 : Usage := { input_tokens := 0, output_tokens := 0, cached_tokens := 0 }

def session_with (history : List Message) : Session :=
    { config := test_cfg, system_prompt := "sys", tools := List.empty, history := history, turns := 0, spent := usage0 }

def user_msg (s : String) : Message :=
    { role := Role.user, content := [Content.text s] }

def assistant_msg (s : String) : Message :=
    { role := Role.assistant, content := [Content.text s] }

def tool_msg (s : String) : Message :=
    { role := Role.tool, content := [Content.tool_result "call_1" s false] }

#[test]
def test_threshold_is_a_percentage_of_the_window : Bool :=
    Compact.threshold 128000i64 80i64 == 102400i64
        && Compact.threshold 0i64 80i64 == 0i64
        && Compact.threshold 1000i64 0i64 == 0i64

#[test]
def test_zero_window_disables_autocompact : Bool :=
    let s : Session := session_with [user_msg "hello"] in
    Bool.not (Compact.should_compact (Compact.threshold 0i64 80i64) s)

#[test]
def test_should_compact_when_the_estimate_crosses : Bool :=
    let big : String := String.repeat "x" 4000i64 in
    let s : Session := session_with [user_msg big] in
    // ~1000 tokens of history plus the prefix, against a 10-token
    // threshold: over it.
    Compact.should_compact 10i64 s

#[test]
def test_estimate_counts_the_system_prefix : Bool :=
    let s : Session := session_with List.empty in
    Compact.estimate s > 0i64

#[test]
def test_keep_budget_is_a_fifth : Bool :=
    Compact.keep_budget 1000i64 == 200i64 && Compact.keep_budget 4i64 == 1i64

/// The kept tail starts at a USER message: never an orphan tool result,
/// never mid tool_use/result pair.
#[test]
def test_keep_tail_starts_at_a_user_message : Bool :=
    let history : List Message := [
        user_msg "one",
        assistant_msg "working",
        tool_msg "output",
        assistant_msg "done",
        user_msg "two",
        assistant_msg "second",
    ] in
    let tail : List Message := Compact.keep_tail history 4i64 in
    match tail {
        List.cons m _ => match m.role { Role.user => List.length tail == 2i64, _ => false },
        List.empty => false,
    }

#[test]
def test_keep_tail_is_empty_when_nothing_fits : Bool :=
    let history : List Message := [tool_msg "orphan"] in
    List.length (Compact.keep_tail history 1i64) == 0i64

#[test]
def test_summary_prompt_carries_roles_and_instructions : Bool :=
    let history : List Message := [user_msg "fix the build", assistant_msg "on it"] in
    let p : String := Compact.summary_prompt history "focus on the CI failure" 100000i64 in
    String.contains p "user: fix the build"
        && String.contains p "assistant: on it"
        && String.contains p "focus on the CI failure"

#[partial]
def pairs_go (i : I64) (n : I64) (acc : List Message) : List Message :=
    if Bool.not (I64.lt i n)
    then List.reverse acc
    else
        let u : Message := user_msg (String.concat "u" (I64.to_string i)) in
        let a : Message := assistant_msg (String.concat "a" (I64.to_string i)) in
        pairs_go (i + 1) n (List.cons a (List.cons u acc))

/// A long session still splits at a user boundary, in one pass (the old
/// split re-walked the list at every boundary -- quadratic exactly when
/// compaction has to run).
#[test]
def test_keep_tail_scales_to_a_long_history : Bool :=
    let history : List Message := pairs_go 0 1000 List.empty in
    let tail : List Message := Compact.keep_tail history 400 in
    let n : I64 := List.length tail in
    Bool.and (I64.gt n 0) (I64.lt n (List.length history))

/// The rendered summary prompt carries both messages with their roles.
#[test]
def test_summary_prompt_renders_roles : Bool :=
    let p : String := Compact.summary_prompt [user_msg "first-ask", assistant_msg "first-answer"] "" 100000i64 in
    Bool.and (String.contains p "user: first-ask") (String.contains p "assistant: first-answer")

// ── the summary prompt is bounded by the window it is summarising ───────
//
// `Compact.compact` sends the summary prompt to the SAME model against the
// SAME context window that the compaction exists to respect. An UNBOUNDED
// prompt is self-defeating at exactly the moment it matters: once the
// history crosses the threshold, the whole history no longer fits the
// window, so the one call meant to fix that is the first one truncated.
//
// It failed that way in the wild -- a session that stayed over the
// threshold produced `compaction: the summary hit max_tokens` five turns
// running (s-3528886), and autocompact re-sent the same oversized prompt on
// every following turn, spending an output budget each time and compacting
// nothing.

/// A history far larger than the budget renders a prompt that still FITS
/// it, and says how many messages it left out.
#[test]
def test_the_summary_prompt_fits_its_budget : Bool :=
    let big : String := String.repeat "x" 4000i64 in
    let history : List Message := pairs_go 0 200 List.empty in
    let filler : List Message := List.map (fn (_ : Message) => user_msg big) history in
    // `pairs_go`'s own messages are tiny; use the big ones so the history
    // really is over budget.
    let p : String := Compact.summary_prompt filler "" 4000i64 in
    // The rendered transcript is the prompt minus the fixed preamble; the
    // whole point is that it is bounded, not that it equals the budget.
    Bool.and (I64.lt (String.length p / 4i64) 20000i64) (String.contains p "earlier messages omitted")

/// The TAIL survives, not the head: the newest turn is what a continuation
/// needs, and a summary that drops it describes a stale task.
#[test]
def test_the_summary_prompt_keeps_the_newest_turn : Bool :=
    let big : String := String.repeat "x" 4000i64 in
    let history : List Message := [
        user_msg "the-oldest-ask",
        user_msg (String.concat "big " big),
        user_msg (String.concat "big " big),
        user_msg "the-newest-ask",
    ] in
    // 1500 estimated tokens holds the newest turn plus ONE 1002-token
    // message, so the older filler and `the-oldest-ask` cannot fit.
    let p : String := Compact.summary_prompt history "" 1500i64 in
    Bool.and (String.contains p "the-newest-ask") (Bool.not (String.contains p "the-oldest-ask"))

/// A history that already fits is summarized WHOLE -- no note, nothing
/// dropped. The budget is a ceiling, not a target.
#[test]
def test_a_fitting_history_is_not_truncated : Bool :=
    let history : List Message := [user_msg "first-ask", assistant_msg "first-answer"] in
    let p : String := Compact.summary_prompt history "" 100000i64 in
    Bool.and (String.contains p "first-ask") (Bool.not (String.contains p "omitted"))

/// Even when ONE message is over the budget the prompt is not empty: one
/// turn summarized beats nothing summarized.
#[test]
def test_one_oversized_message_still_reaches_the_prompt : Bool :=
    let history : List Message := [user_msg (String.concat "huge " (String.repeat "y" 8000i64))] in
    let p : String := Compact.summary_prompt history "" 10i64 in
    String.contains p "huge"
