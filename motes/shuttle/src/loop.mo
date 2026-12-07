/// The tool-use loop -- agent-skills.md Phases 2 and 5. Phase 2's shape
/// is unchanged (build request, send, decode, and on `tool_use_stop`
/// dispatch every `tool_use`, append ALL `tool_result`s in one message
/// before recursing -- Design 3's parallel-tool-call requirement), and
/// the sequencing is now the indexed `Agent` monad (`agent.mo`):
/// `Loop.send` is `Agent Idle Answered Turn`, dispatch is `Agent
/// Answered Executing`, so the phase order ask-then-dispatch is a
/// type-level fact, not a discipline. Phase 5 also threads the
/// accumulated `Usage` through the run (the session's `spent`), which
/// the old loop dropped on the floor.
///
/// A tool failure (the implementation's own `ResultT` erring) becomes
/// an `is_error := true` tool_result, not a short-circuit of the whole
/// loop -- the model gets to see the failure and adapt. A gate DENIAL
/// takes the same shape (`denied: <reason>`): the model gets to see
/// the refusal and adapt, the run never dies of an approval.
///
/// KNOWN GAP (Rust host only): these modules `monad check` clean, but
/// the Rust host's `lower_core_ir` path fails on files importing them
/// with `MatchTraversalMismatch { expected: [Monad], found: [mk] }` --
/// the same checker/lowering desync documented for `StateT.bind` in
/// `init/src/transformers_tests.mo`. The
/// self-hosted compiled backend runs everything; the Rust host is
/// bootstrap-only and not a verification surface for this mote.
/// VERIFIED LIVE under the SELF-HOSTED compiled backend (Phase 2:
/// `tests/ollama_e2e_tests.mo` against a real local Ollama; Phase 5:
/// `tests/mock_e2e_tests.mo`, the scripted offline loop).
use init::transformers {ResultT}
use shuttle::message_types {Role, Content, StopReason}
use shuttle::message {Message, Turn, Usage}
use shuttle::provider {ProviderConfig}
use shuttle::provider {Provider.send, Provider.stopped_error}
use shuttle::tool {ToolSpec, ToolImpl}
use shuttle::registry {ToolRegistry}
use shuttle::session {Session}
use shuttle::agent {RunState, Agent, AgentIdle, AgentAnswered, AgentExecuting, AgentDone, silent_sleep, silent_usage, silent_stop, silent_inbox, silent_side_spend}
use shuttle::context {usage_zero, usage_add, Context.cap_text, Context.tool_output_max}
use std::list {List.intercalate, List.filter}
use shuttle::gate {Capability, Pick, Approval, Gate}
use json::json {Json}
use shuttle::retry {default_backoff_ms, delay_at}

/// A tool failure (the implementation's own `ResultT` erring) becomes
/// an `is_error := true` tool_result, not a short-circuit of the whole
/// loop -- the model gets to see the failure and adapt, the same way
/// `agent-skills.md`'s "non-recoverable tool error" stop condition is
/// the EXCEPTION, not the default. `ResultT.run` + `IO`'s own `Monad`
/// instance un-wraps and re-wraps the inner `Result` by hand for
/// exactly that reason: this is the one place a tool error must NOT
/// propagate through `ResultT`'s own short-circuiting bind.
def run_tool (id : String) (impl : ToolImpl) (input : Json) : ResultT String IO Content :=
    match impl {
        { run, .. } =>
            ResultT.mk (do {
                let r <- ResultT.run (run id input);
                return (Result.ok (match r {
                    Result.ok content => content,
                    Result.err msg => Content.tool_result id msg true,
                }))
            })
    }

// ── The approval gate (weaver.md Phase 1) ───────────────────────────────
//
// Consulted before `impl.run` on every pick. A denial is an
// `is_error := true` tool_result the model can see and react to -- the
// same contract as a tool failure, deliberately NOT a loop-killing
// `Result.err`. An `Approval.always` answer is cached per capability in
// `RunState.always` (Elm state -- there is no `IORef`), so the gate is
// asked once per capability, never once per pick.

/// The pick the gate sees for one dispatch: the tool's name, its
/// capability tag, and the model's input.
def gate_pick (impl : ToolImpl) (input : Json) : Pick :=
    let p : Pick := { name := impl.spec.name, cap := impl.cap, input := input } in
    p

/// Membership in the always-cache: spelled out because `List.any`'s
/// implicit `A` does not unify in this position.
#[partial]
def cap_cached (cap : Capability) (cached : List Capability) : Bool :=
    match cached {
        List.empty => false,
        List.cons h rest => if Capability.eq cap h then true else cap_cached cap rest,
    }

/// `Approval.always` grows the cache by one capability; every other
/// answer leaves it alone.
def cache_answer (ap : Approval) (cap : Capability) (cached : List Capability) : List Capability :=
    match ap {
        Approval.always => List.cons cap cached,
        Approval.always_note _ => List.cons cap cached,
        _ => cached,
    }

/// A pick whose capability is already cached: proceeds as `once`
/// without disturbing the cache -- and without asking.
def consult_cached (cached : List Capability) : IO (Pair Approval (List Capability)) :=
    IO.pure (Pair.pair Approval.once cached)

def consult_ask (gate : Gate) (impl : ToolImpl) (input : Json) (cached : List Capability) : IO (Pair Approval (List Capability)) := do {
    let ap <- gate.ask (gate_pick impl input);
    return (Pair.pair ap (cache_answer ap impl.cap cached))
}

/// One gate consultation with the cache threaded: `Pair.pair` the
/// answer and the updated cache. The PRECHECK runs FIRST, even when the
/// capability is cached: approving `write` in manual mode must not let a
/// later switch to plan mode run writes without asking.
def consult_gate (gate : Gate) (impl : ToolImpl) (input : Json) (cached : List Capability) : IO (Pair Approval (List Capability)) := do {
    let pre <- gate.precheck (gate_pick impl input);
    match pre {
        Option.some ap => IO.pure (Pair.pair ap cached),
        Option.none =>
            if cap_cached impl.cap cached then consult_cached cached else consult_ask gate impl input cached,
    }
}

/// One gated dispatch. `run_tool`'s error contract is unchanged; the
/// gate only decides whether it is reached.
def run_gated (id : String) (impl : ToolImpl) (input : Json) (gate : Gate) (cached : List Capability) : ResultT String IO (Pair Content (List Capability)) := do {
    let pap <- ResultT.lift (consult_gate gate impl input cached);
    gate_decided id impl input pap
}

def gate_decided (id : String) (impl : ToolImpl) (input : Json) (pap : Pair Approval (List Capability)) : ResultT String IO (Pair Content (List Capability)) :=
    match pap {
        Pair.pair ap cached2 => apply_approval id impl input ap cached2,
    }

/// The denial answer: an `is_error` tool_result naming the reason, so
/// the model can react to the refusal in its next turn. `once` and
/// `always` (and a cache hit, reported as `once`) reach the impl.
def apply_approval (id : String) (impl : ToolImpl) (input : Json) (ap : Approval) (cached : List Capability) : ResultT String IO (Pair Content (List Capability)) :=
    match ap {
        Approval.deny reason =>
            ResultT.mk (return (Result.ok (Pair.pair (Content.tool_result id (String.concat "denied: " reason) true) cached))),
        Approval.once_note note => ResultT.mk (do {
            let r <- ResultT.run (run_with_cache id impl input cached);
            match r {
                Result.err e => IO.pure (Result.err e),
                Result.ok pr => match pr {
                    Pair.pair content cached2 =>
                        IO.pure (Result.ok (Pair.pair (with_note content note) cached2)),
                },
            }
        }),
        Approval.always_note note => ResultT.mk (do {
            let r <- ResultT.run (run_with_cache id impl input cached);
            match r {
                Result.err e => IO.pure (Result.err e),
                Result.ok pr => match pr {
                    Pair.pair content cached2 =>
                        IO.pure (Result.ok (Pair.pair (with_note content note) cached2)),
                },
            }
        }),
        _ => run_with_cache id impl input cached,
    }

/// Attach a human note to a tool result: the model and the transcript
/// both see it, without inventing a second message.
def with_note (c : Content) (note : String) : Content :=
    match c {
        Content.tool_result id output is_error =>
            Content.tool_result id (String.concat output (String.concat "\nnote: " note)) is_error,
        _ => c,
    }

def run_with_cache (id : String) (impl : ToolImpl) (input : Json) (cached : List Capability) : ResultT String IO (Pair Content (List Capability)) := do {
    let c <- run_tool id impl input;
    ResultT.mk (return (Result.ok (Pair.pair c cached)))
}

// ── Dispatch ────────────────────────────────────────────────────────────

def unknown_tool_result (id : String) (name : String) : Content :=
    Content.tool_result id (String.concat "unknown tool: " name) true

def content_of (p : Pair Content (List Capability)) : Content :=
    match p { Pair.pair c _ => c }

def cache_of (p : Pair Content (List Capability)) : List Capability :=
    match p { Pair.pair _ cached => cached }

def result_of (p : Pair (Option Content) (List Capability)) : Option Content :=
    match p { Pair.pair oc _ => oc }

def cache_result_of (p : Pair (Option Content) (List Capability)) : List Capability :=
    match p { Pair.pair _ cached => cached }

def dispatch_fold (r : Result String (Pair Content (List Capability))) : Result String (Pair (Option Content) (List Capability)) :=
    match r {
        Result.err e => Result.err e,
        Result.ok pc => Result.ok (Pair.pair (Option.some (content_of pc)) (cache_of pc)),
    }

def dispatch_known (id : String) (impl : ToolImpl) (input : Json) (gate : Gate) (cached : List Capability) : ResultT String IO (Pair (Option Content) (List Capability)) :=
    ResultT.mk (do {
        let r <- ResultT.run (run_gated id impl input gate cached);
        return (dispatch_fold r)
    })

def dispatch_content (reg : ToolRegistry) (gate : Gate) (cached : List Capability) (c : Content) : ResultT String IO (Pair (Option Content) (List Capability)) :=
    match c {
        Content.tool_use id name input =>
            match ToolRegistry.lookup name reg {
                Option.some impl => dispatch_known id impl input gate cached,
                Option.none =>
                    ResultT.mk (return (Result.ok (Pair.pair (Option.some (unknown_tool_result id name)) cached))),
            },
        _ => ResultT.mk (return (Result.ok (Pair.pair Option.none cached))),
    }

def cons_opt (oc : Option Content) (rest : List Content) : List Content :=
    match oc {
        Option.some c => List.cons c rest,
        Option.none => rest,
    }

def results_of (p : Pair (List Content) (List Capability)) : List Content :=
    match p { Pair.pair rs _ => rs }

def allcache_of (p : Pair (List Content) (List Capability)) : List Capability :=
    match p { Pair.pair _ cached => cached }

/// The recursion is structural in `rest` but threads the ever-growing
/// cache, so the termination checker cannot see it -- `#[terminating]`
/// for the same reason `Loop.iterate` carries it.
#[terminating]
def dispatch_tail (p : Pair (Option Content) (List Capability)) (reg : ToolRegistry) (gate : Gate) (rest : List Content) : ResultT String IO (Pair (List Content) (List Capability)) := do {
    let pt <- dispatch_all reg gate (cache_result_of p) rest;
    ResultT.mk (return (Result.ok (Pair.pair (cons_opt (result_of p) (results_of pt)) (allcache_of pt))))
}

/// Dispatch every `tool_use` in `cs`, threading the always-cache through
/// the walk (a pick's `always` answer covers a LATER pick in the same
/// turn) and returning the updated cache alongside the results.
#[partial]
pub def dispatch_all (reg : ToolRegistry) (gate : Gate) (cached : List Capability) (cs : List Content) : ResultT String IO (Pair (List Content) (List Capability)) :=
    match cs {
        List.empty => ResultT.mk (return (Result.ok (Pair.pair List.empty cached))),
        List.cons c rest => do {
            let p <- dispatch_content reg gate cached c;
            dispatch_tail p reg gate rest
        }
    }

def turn_content (m : Message) : List Content :=
    match m { { content, .. } => content }

// ── The indexed phase steps ────────────────────────────────────────────

/// Idle -> Answered: ask the model for one turn. Consumes one unit of
/// the turn budget and accumulates the turn's `Usage` into the
/// session's `spent` (Phase 5's accounting -- the old loop dropped it).
pub def Loop.send : Agent AgentIdle AgentAnswered Turn :=
    Agent.agent agent_send_step

/// The budget guard for DIRECT callers of the pub `Loop.send`: the
/// loop itself ends cleanly at a spent budget (`Loop.check_budget`
/// below) and never asks send to exceed one, so a caller driving the
/// steps by hand gets the refusal here, named.
def agent_send_step (s : RunState) : ResultT String IO (Pair RunState Turn) :=
    if s.turns_left < 1 then ResultT.mk (return (Result.err "turn cap reached"))
    else agent_send_run s

/// The wire call, retried through the RunState's policy: `retries`
/// TOTAL attempts (1 = byte-identical to the pre-retry loop), sleeping
/// `sleep_ms` between attempts through the sleep seam, each retry
/// announced through `emit` so an interactive UI shows the wait. The
/// classification: a 4xx-status error is NOT retried (a malformed
/// request or an unknown key fails identically on every resend) except
/// 429 -- rate limiting is exactly what waiting is for; anything
/// without an `HTTP 4` marker is treated as transient.
def agent_send_run (s : RunState) : ResultT String IO (Pair RunState Turn) := do {
    let specs : List ToolSpec := ToolRegistry.specs s.reg;
    // The request's history goes through the projection seam: the stored
    // session is untouched (append-only), only what THIS call sends is
    // shaped. The default is the identity.
    let sent : List Message := s.send_history s.session.history;
    let turn0 <- Loop.retry_send
        (fn (_ : Unit) => Provider.send s.session.config s.session.system_prompt specs sent s.should_stop s.emit)
        s.sleep_ms
        (if s.retries < 1 then 1 else s.retries)
        1
        2000
        s.emit;
    let turn1 <- Loop.resend_truncated s specs sent turn0;
    let turn : Turn := Loop.drop_truncated_tool_use turn1;
    // A reply with nothing in it is not a normal finish: it is the shape
    // a proxy's HTML error page, a 200 with an empty stream, or a mangled
    // tool-use stop takes. Reject it BEFORE the turn is counted or written,
    // so the caller reports it and (in auto mode) the failure retry can
    // act; `max_tokens`/`refusal` are exempt -- they carry their own line.
    if Loop.turn_reply_bad turn
    then ResultT.mk (return (Result.err (Loop.turn_reply_error turn)))
    else do {
        let base : Session := s.session;
        let spent2 : Usage := usage_add s.session.spent turn.usage;
        let kept : Option I64 := Loop.kept_budget s.session.config s.output_ceiling turn0 turn;
        let cfg2 : ProviderConfig := Loop.config_with_budget s.session.config kept;
        let session2 : Session := { base with turns := s.session.turns + 1, spent := spent2, config := cfg2 };
        let s2 : RunState := { s with session := session2, turns_left := s.turns_left - 1, last_stop := Option.some turn.stop };
        // The usage hook is IO, so it runs inside the ResultT wrapper's own
        // do block (an `IO` bind in the ResultT do would not typecheck, and
        // `ResultT.lift` in a do block is the recorded compiled-backend trap).
        ResultT.mk (do {
            let _ <- Loop.emit_kept s.emit kept;
            let _ <- s.on_usage spent2;
            return (Result.ok (Pair.pair s2 turn))
        })
    }
}

/// Does any content block ask for a tool?
#[partial]
def content_has_tool_use (cs : List Content) : Bool :=
    match cs {
        List.empty => false,
        List.cons c rest => match c {
            Content.tool_use _ _ _ => true,
            _ => content_has_tool_use rest,
        },
    }

/// A reply that cannot be a real end of turn. `max_tokens` and `refusal`
/// are exempt: they are real outcomes the UI reports in their own words,
/// even when the content list is empty.
pub def Loop.turn_reply_bad (turn : Turn) : Bool :=
    if Bool.or (StopReason.is_truncated turn.stop) (StopReason.is_refusal turn.stop)
    then false
    else if List.is_empty turn.message.content
    then true
    else match turn.stop {
        StopReason.tool_use_stop => Bool.not (content_has_tool_use turn.message.content),
        _ => false,
    }

/// The error text for `turn_reply_bad`, tagged with the stop reason so the
/// log says what the wire claimed.
pub def Loop.turn_reply_error (turn : Turn) : String :=
    if List.is_empty turn.message.content
    then String.concat "empty assistant reply (stop: " (String.concat (StopReason.tag turn.stop) ")")
    else String.concat "the reply stopped for tool use with no tool_use block (stop: "
        (String.concat (StopReason.tag turn.stop) ")")

/// A cut-off reply with nothing usable in it: no text (the budget went
/// to reasoning) or a tool call whose arguments were cut mid-JSON.
pub def Loop.truncated_unusable (turn : Turn) : Bool :=
    Bool.and (StopReason.is_truncated turn.stop)
        (Bool.or (content_has_tool_use turn.message.content) (Bool.not (content_has_text turn.message.content)))

#[partial]
def content_has_text (cs : List Content) : Bool :=
    match cs {
        List.empty => false,
        List.cons c rest => match c {
            Content.text t => Bool.or (Bool.not (String.is_empty (String.trim t))) (content_has_text rest),
            _ => content_has_text rest,
        },
    }

/// The budget a cut-off reply is resent with: double, up to `ceiling`.
pub def Loop.raised_budget (max_tokens : I64) (ceiling : I64) : I64 :=
    if I64.lt ceiling (max_tokens * 2) then ceiling else max_tokens * 2

/// One resend of an unusable cut-off reply at a raised budget; any other
/// turn, or one already at the ceiling, passes through. The dropped
/// attempt's usage is still counted.
def Loop.resend_truncated (s : RunState) (specs : List ToolSpec) (sent : List Message) (turn : Turn)
    : ResultT String IO Turn :=
    let cfg : ProviderConfig := s.session.config in
    let raised : I64 := Loop.raised_budget cfg.max_tokens s.output_ceiling in
    if Bool.or (Bool.not (Loop.truncated_unusable turn)) (Bool.not (I64.lt cfg.max_tokens raised))
    then ResultT.mk (return (Result.ok turn))
    else ResultT.mk (do {
        // Any text the cut attempt streamed stays on screen; the note says it
        // is superseded by what follows.
        let _ <- s.emit (String.concat_list ["\n[output limit ", I64.to_string cfg.max_tokens, " -> ",
            I64.to_string raised, ": the reply was cut off and is resent; the partial reply above is discarded]\n"]);
        let cfg2 : ProviderConfig := { cfg with max_tokens := raised };
        let res <- ResultT.run (Loop.retry_send
            (fn (_ : Unit) => Provider.send cfg2 s.session.system_prompt specs sent s.should_stop s.emit)
            s.sleep_ms (if s.retries < 1 then 1 else s.retries) 1 2000 s.emit);
        return (Loop.with_dropped_usage turn res)
    })

/// The raised budget to keep for the rest of the session: a resend ran,
/// its reply was not cut again, and weaver (not the user) chose the
/// budget. `none` keeps the config as it is.
pub def Loop.kept_budget (cfg : ProviderConfig) (ceiling : I64) (first : Turn) (final : Turn) : Option I64 :=
    let raised : I64 := Loop.raised_budget cfg.max_tokens ceiling in
    let resent : Bool := Bool.and (Loop.truncated_unusable first) (I64.lt cfg.max_tokens raised) in
    if Bool.and (Bool.and resent cfg.max_tokens_auto) (Bool.not (StopReason.is_truncated final.stop))
    then Option.some raised
    else Option.none

def Loop.config_with_budget (cfg : ProviderConfig) (kept : Option I64) : ProviderConfig :=
    match kept {
        Option.none => cfg,
        Option.some n =>
            let out : ProviderConfig := { cfg with max_tokens := n } in
            out,
    }

def Loop.emit_kept (emit : String -> IO Unit) (kept : Option I64) : IO Unit :=
    match kept {
        Option.none => IO.pure unit,
        Option.some n => emit (String.concat_list ["\n[output limit is now ", I64.to_string n, " for this session]\n"]),
    }

/// The resend's result with the dropped attempt's usage folded in.
def Loop.with_dropped_usage (first : Turn) (res : Result String Turn) : Result String Turn :=
    match res {
        Result.err e => Result.err e,
        Result.ok t =>
            let t2 : Turn := { t with usage := usage_add first.usage t.usage } in
            Result.ok t2,
    }

/// A cut-off reply never keeps a tool call: its arguments are probably
/// incomplete, it would not be dispatched (the stop is not `tool_use`),
/// and a stored tool_use with no result breaks every later request.
pub def Loop.drop_truncated_tool_use (turn : Turn) : Turn :=
    if Bool.not (StopReason.is_truncated turn.stop) then turn
    else
        let m0 : Message := turn.message in
        let kept : List Content := List.filter (fn (c : Content) => Bool.not (content_is_tool_use c)) m0.content in
        let m : Message := { m0 with content := kept } in
        { turn with message := m }

def content_is_tool_use (c : Content) : Bool :=
    match c { Content.tool_use _ _ _ => true, _ => false }

/// Idle -> Idle: the send, or `none` when the stop seam interrupted it
/// mid-stream (the run is then marked stopped). The loop's own path:
/// Esc must not wait out a long reply.
def Loop.send_stoppable : Agent AgentIdle AgentIdle (Option Turn) :=
    Agent.agent agent_send_stoppable

def agent_send_stoppable (s : RunState) : ResultT String IO (Pair RunState (Option Turn)) :=
    if s.turns_left < 1 then ResultT.mk (return (Result.err "turn cap reached"))
    else ResultT.mk (do {
        let r <- ResultT.run (agent_send_run s);
        return (stoppable_result s r)
    })

def stoppable_result (s : RunState) (r : Result String (Pair RunState Turn)) : Result String (Pair RunState (Option Turn)) :=
    match r {
        Result.ok pr => Result.ok (Pair.pair pr.first (Option.some pr.second)),
        Result.err e =>
            if e == Provider.stopped_error
            then Result.ok (Pair.pair (mark_stopped s) Option.none)
            else Result.err e,
    }

/// Idle -> Answered: adopt the turn `send_stoppable` already received.
priv def Loop.answered (turn : Turn) : Agent AgentIdle AgentAnswered Turn :=
    Agent.agent (fn (s : RunState) => ResultT.mk (return (Result.ok (Pair.pair s turn))))

/// The retry loop. `send` is a `Unit ->` SEAM (the eagerness lesson:
/// a naked `ResultT ... IO` value is evaluated at the call site, so a
/// retried send must be rebuilt per attempt). `retries` is the total
/// attempt budget, `attempt` the attempt being made (1-based), `delay`
/// the first sleep in ms growing by 2000 per retry. The
/// unwrap-and-rewrap shape (`ResultT.run` inside a `do`, never
/// `ResultT.lift` -- the lift-in-a-do-block shape crashes the compiled
/// backend) matches `run_tool`'s above.
#[terminating]
pub def Loop.retry_send
    (send : Unit -> ResultT String IO Turn)
    (sleep_ms : I64 -> IO Unit)
    (retries : I64)
    (attempt : I64)
    (delay : I64)
    (emit : String -> IO Unit)
    : ResultT String IO Turn :=
    ResultT.mk (do {
        let res <- ResultT.run (send unit);
        match res {
            Result.ok turn => return (Result.ok turn),
            Result.err e =>
                if Bool.not (attempt < retries) || Bool.not (retry_worth_error e)
                then return (Result.err e)
                else do {
                    let _ <- sleep_ms delay;
                    let _ <- emit (String.concat "retrying ("
                        (String.concat (I64.to_string (attempt + 1))
                            (String.concat "/" (String.concat (I64.to_string retries)
                                (String.concat "): " (String.concat e "\n"))))));
                    let res2 <- ResultT.run (Loop.retry_send send sleep_ms retries (attempt + 1) (delay + 2000) emit);
                    return res2
                }
        }
    })

/// Retry a non-loop provider call: `attempts` TOTAL tries of `send`, sleeping
/// `delay_at` between them, stopping early on a success and on an error that is
/// not worth retrying (see `Loop.worth_resend`). Returns the LAST result, so a
/// caller reports the final failure rather than the first one -- the first is
/// usually the timeout that the retry then recovered from.
///
/// `send` is a `Unit ->` seam for the same reason `retry_send`'s is: a naked
/// `IO` value is evaluated where it is bound, so a retried call must be rebuilt
/// per attempt.
pub def Loop.retry_call
    (send : Unit -> IO (Result String a))
    (sleep_ms : I64 -> IO Unit)
    (attempts : I64)
    : IO (Result String a) :=
    retry_call_go send sleep_ms (if I64.lt attempts 1 then 1 else attempts) 1

#[terminating]
def retry_call_go
    (send : Unit -> IO (Result String a))
    (sleep_ms : I64 -> IO Unit)
    (attempts : I64)
    (attempt : I64)
    : IO (Result String a) := do {
    let r <- send unit;
    match r {
        Result.ok a => return (Result.ok a),
        Result.err e =>
            if Bool.or (Bool.not (I64.lt attempt attempts)) (Bool.not (Loop.worth_resend e))
            then return (Result.err e)
            else do {
                let _ <- sleep_ms (delay_at default_backoff_ms attempt);
                retry_call_go send sleep_ms attempts (attempt + 1)
            },
    }
}

/// Whether a wire error is worth a resend: the clients surface the HTTP
/// status in their error text (`openai: HTTP 429: ...`). A `4`xx is a
/// request error and fails identically on every resend -- EXCEPT 429,
/// rate limiting, which is exactly what waiting is for. Anything
/// without an `HTTP 4` marker is treated as transient. The scan is
/// bounded to the status MARKER's own neighborhood (the first bytes):
/// a 5xx whose body happens to mention "HTTP 4" or a 4xx whose body
/// mentions "429" must not flip the classification, and an
/// unbounded scan over a large gateway body is its own pathology.
#[terminating]
def retry_worth_error (e : String) : Bool :=
    let head : String := String.slice e 0 24 in
    if e == Provider.stopped_error then false
    else if Bool.and (retry_contains head 0 "HTTP 4") (Bool.not (retry_contains head 0 "429"))
    then false
    else true

/// Whether an error is worth ONE MORE attempt -- the shared policy, published
/// so a provider call that is NOT on the turn loop can apply the same rule
/// without a second copy of it (`shuttle::retry`). `retry_worth_error` and
/// this are the same predicate: that name says "worth a RESEND", this one says
/// "worth retrying", and both mean a transient transport failure -- a dropped
/// connection, a slow gateway, a `request timed out after 30000 ms`, a 5xx, or
/// a 429. What is never retried: a send the user interrupted
/// (`Provider.stopped_error`) and any other 4xx, which fails identically on
/// every resend.
pub def Loop.worth_resend (e : String) : Bool := retry_worth_error e

/// The bounded contains: at most scan_to_scan... `i` runs to
/// `String.length head` only, so this is linear in the marker's
/// neighborhood, not in the error body.
#[terminating]
def retry_contains (s : String) (i : I64) (needle : String) : Bool :=
    if String.starts_with needle (String.drop i s)
    then true
    else if i < String.length s then retry_contains s (i + 1) needle
    else false

/// Answered -> Executing: run every `tool_use` the turn asked for.
pub def Loop.dispatch (turn : Turn) : Agent AgentAnswered AgentExecuting (List Content) :=
    Agent.agent (fn (s : RunState) => agent_dispatch_run turn s)

/// Out-of-band activity lines ride the provider's `emit` sink with this
/// prefix. The leading control byte means model text can never forge
/// one; the UIs filter the prefix out of the transcript and route it to
/// their own live-status surface.
pub def activity_prefix : String := "\u{1}activity\u{2}"

pub def activity_start (name : String) : String :=
    String.concat activity_prefix (String.concat "start\u{2}" name)

pub def activity_end (name : String) : String :=
    String.concat activity_prefix (String.concat "end\u{2}" name)

/// The `tool_use` names in order, skipping non-tool content.
#[partial]
def tool_names (cs : List Content) : List String :=
    match cs {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                Content.tool_use _ name _ => List.cons name (tool_names rest),
                _ => tool_names rest,
            },
    }

/// Clamp one tool result's text to the shared cap, so any tool (read,
/// grep, glob, an MCP proxy) can contribute at most one bounded result
/// to the history.
def cap_content (c : Content) : Content :=
    match c {
        Content.tool_result id output is_error => Content.tool_result id (Context.cap_text output Context.tool_output_max) is_error,
        _ => c,
    }

#[partial]
def cap_contents (cs : List Content) : List Content :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.cons (cap_content c) (cap_contents rest),
    }

#[partial]
def emit_each (emit : String -> IO Unit) (lines : List String) : IO Unit :=
    match lines {
        List.empty => IO.pure unit,
        List.cons l rest => do {
            let _ <- emit l;
            emit_each emit rest
        },
    }

/// One start line per call, the whole dispatch (the gate may prompt in
/// the middle), then one end line per call. IO and ResultT stay in
/// separate do blocks: an `IO` bind inside a ResultT do does not
/// typecheck, and `ResultT.lift` there is a recorded compiled-backend
/// trap.
def agent_dispatch_run (turn : Turn) (s : RunState) : ResultT String IO (Pair RunState (List Content)) :=
    ResultT.mk (do {
        let names : List String := tool_names (turn_content turn.message);
        let starts : List String := List.map (fn (n : String) => activity_start n) names;
        let _ <- emit_each s.emit starts;
        let r <- ResultT.run (dispatch_all s.reg s.gate s.always (turn_content turn.message));
        match r {
            Result.err e => return (Result.err e),
            Result.ok p => do {
                let ends : List String := List.map (fn (n : String) => activity_end n) names;
                let _ <- emit_each s.emit ends;
                let capped : List Content := cap_contents (results_of p);
                let _ <- emit_each s.emit (tool_error_events names capped);
                let side <- s.side_spend unit;
                let s2 : RunState := with_side_spend (state_with_always s (allcache_of p)) side;
                let _ <- if usage_is_zero side then IO.pure unit else s2.on_usage s2.session.spent;
                return (Result.ok (Pair.pair s2 capped))
            }
        }
    })

/// How much of a failed tool's output the LOG keeps. The history is capped
/// separately (`Context.tool_output_max`, 48 KiB); this is the diagnostic
/// budget for the debug log, and it must be large enough to hold a real
/// compiler error verbatim. At 300 bytes every `monad_check` failure was cut
/// mid-sentence (`... error: expected an identifier at 9:9 --> ...:9:9 8 | 9 |
/// pub def use (i : Nat) ... ^--- 10 |`), so a post-mortem could not read the
/// diagnostic it had captured. The sanitizer's own 2000-byte cap is the bound
/// above this one, so the two agree.
def tool_error_log_bytes : I64 := 2000

/// One out-of-band event per failed tool call: the name and (capped) error
/// text, so the log can say WHY a tool failed, not just that it ended.
#[partial]
def tool_error_events (names : List String) (cs : List Content) : List String :=
    match names {
        List.empty => List.empty,
        List.cons n rest => match cs {
            List.empty => List.empty,
            // The flag is bound and tested, not matched as `true`: a Bool
            // literal pattern does not discriminate compiled, and every
            // successful result was logged as an error.
            List.cons c csr => match c {
                Content.tool_result _ out failed =>
                    if failed
                    then List.cons (String.concat "\u{1}toolerror\u{2}" (String.concat n
                        (String.concat "\u{2}" (Context.cap_text out tool_error_log_bytes)))) (tool_error_events rest csr)
                    else tool_error_events rest csr,
                _ => tool_error_events rest csr,
            },
        },
    }

/// Add the tools' own spend (a subagent's model calls) to the session's.
def with_side_spend (s : RunState) (side : Usage) : RunState :=
    let base : Session := s.session in
    let session2 : Session := { base with spent := usage_add base.spent side } in
    let s2 : RunState := { s with session := session2 } in
    s2

def usage_is_zero (u : Usage) : Bool :=
    u.input_tokens == 0 && u.output_tokens == 0 && u.cached_tokens == 0

def state_with_always (s : RunState) (cached : List Capability) : RunState :=
    let s2 : RunState := { s with always := cached } in
    s2

/// Executing -> Idle: append the assistant message and the one tool
/// message carrying all results, and hand control back to `send` for
/// the next model call. One tool message, never several -- Design 3.
pub def Loop.append_results (turn : Turn) (results : List Content) : Agent AgentExecuting AgentIdle Unit :=
    Agent.agent (fn (s : RunState) => agent_append_run turn results s)

def agent_append_run (turn : Turn) (results : List Content) (s : RunState) : ResultT String IO (Pair RunState Unit) :=
    ResultT.mk (do {
        let notes <- s.inbox unit;
        return (Result.ok (Pair.pair (append_results_state turn (Loop.with_notes notes results) s) unit))
    })

def append_results_state (turn : Turn) (results : List Content) (s : RunState) : RunState :=
    let tool_message : Message := { role := Role.tool, content := results } in
    let history2 : List Message := List.append s.session.history [turn.message, tool_message] in
    let base : Session := s.session in
    let session2 : Session := { base with history := history2 } in
    let s2 : RunState := { s with session := session2 } in
    s2

/// Inbox notes ride the LAST tool result's text: every wire accepts it
/// (no extra message between a tool call and the next model call), and
/// it lands after the output cap, so a long result cannot cut it off.
pub def Loop.with_notes (notes : List String) (results : List Content) : List Content :=
    match notes {
        List.empty => results,
        List.cons _ _ => List.reverse (note_last (List.intercalate "\n" notes) (List.reverse results)),
    }

def note_last (text : String) (rev : List Content) : List Content :=
    match rev {
        List.empty => rev,
        List.cons c rest => match c {
            Content.tool_result id output failed =>
                List.cons (Content.tool_result id (String.concat output (String.concat "\n\n" text)) failed) rest,
            _ => List.cons c rest,
        },
    }

/// Answered -> Done: append the final assistant message.
pub def Loop.finish (turn : Turn) : Agent AgentAnswered AgentDone Unit :=
    Agent.agent (fn (s : RunState) => agent_finish_run turn s)

def agent_finish_run (turn : Turn) (s : RunState) : ResultT String IO (Pair RunState Unit) := do {
    let history2 : List Message := List.append s.session.history [turn.message];
    let base : Session := s.session;
    let session2 : Session := { base with history := history2 };
    let s2 : RunState := { s with session := session2 };
    ResultT.mk (return (Result.ok (Pair.pair s2 unit)))
}

/// Idle -> Idle: the budget check that starts every iteration.
/// `Option.some` means the budget is spent and the run must END here,
/// with the session it has.
pub def Loop.check_budget : Agent AgentIdle AgentIdle (Option Unit) :=
    Agent.agent agent_budget_step

def agent_budget_step (s : RunState) : ResultT String IO (Pair RunState (Option Unit)) :=
    if s.turns_left < 1
    then ResultT.mk (return (Result.ok (Pair.pair s (Option.some unit))))
    else ResultT.mk (return (Result.ok (Pair.pair s Option.none)))

/// Idle -> Done without a model call: the turn budget is spent. Ending
/// at the cap is a NORMAL completion -- the transcript built so far
/// (assistant turns, tool results, accumulated usage) is the run's
/// RESULT, never an error to discard, and a `--save` caller still gets
/// it. The phantom markers police the ask-then-dispatch order; this
/// hand-built `Agent.agent` step is the one phase transition the type
/// discipline does not grant to dispatch, only to the budget.
pub def Loop.cap_done : Agent AgentIdle AgentDone Unit :=
    Agent.agent (fn (s : RunState) => ResultT.mk (return (Result.ok (Pair.pair s unit))))

// ── cooperative stop ───────────────────────────────────────────────────
//
// The UI can request a stop between steps. It is a NORMAL partial
// completion (`stopped := true`, Result.ok), never an error: the
// session built so far is the result. The check runs before every model
// call and after one, before any tool dispatches -- a stop never runs a
// tool, and a tool_use turn gets one synthetic error result per call so
// the appended history stays protocol-valid.

def mark_stopped (s : RunState) : RunState :=
    let s2 : RunState := { s with stopped := true } in
    s2

/// One synthetic error result per `tool_use`, in order, skipping
/// non-tool content.
#[partial]
def stop_tool_results (cs : List Content) : List Content :=
    match cs {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                Content.tool_use id _ _ => List.cons (Content.tool_result id "stopped by user" true) (stop_tool_results rest),
                _ => stop_tool_results rest,
            },
    }

/// The synthetic results a stop needs: only a tool_use turn that asked
/// for at least one tool gets a results message.
#[partial]
def stop_results (turn : Turn) : Option (List Content) :=
    match turn.stop {
        StopReason.tool_use_stop =>
            let rs : List Content := stop_tool_results (turn_content turn.message) in
            match rs {
                List.empty => Option.none,
                List.cons _ _ => Option.some rs,
            },
        _ => Option.none,
    }

/// The partial session a stopped turn keeps: the assistant message, plus
/// the synthetic results message when tools were preempted.
def stopped_session (s : RunState) (turn : Turn) (results : Option (List Content)) : Session :=
    let base : Session := s.session in
    match results {
        Option.none =>
            let history2 : List Message := List.append base.history [turn.message] in
            let out : Session := { base with history := history2 } in
            out,
        Option.some rs =>
            let tool_message : Message := { role := Role.tool, content := rs } in
            let history2 : List Message := List.append base.history [turn.message, tool_message] in
            let out : Session := { base with history := history2 } in
            out,
    }

def agent_stop_step (s : RunState) : ResultT String IO (Pair RunState (Option Unit)) :=
    ResultT.mk (do {
        let stop <- s.should_stop unit;
        let out : Pair RunState (Option Unit) :=
            if stop then Pair.pair (mark_stopped s) (Option.some unit) else Pair.pair s Option.none;
        return (Result.ok out);
    })

def agent_stop_after_run (turn : Turn) (s : RunState) : ResultT String IO (Pair RunState Unit) :=
    let session2 : Session := stopped_session s turn (stop_results turn) in
    let s1 : RunState := mark_stopped s in
    let s2 : RunState := { s1 with session := session2 } in
    ResultT.mk (return (Result.ok (Pair.pair s2 unit)))

/// Idle -> Idle: the stop check that precedes every model call. It
/// consumes no budget.
pub def Loop.check_stop : Agent AgentIdle AgentIdle (Option Unit) :=
    Agent.agent agent_stop_step

/// Idle -> Done without a model call: stop was requested before the send.
pub def Loop.stop_done : Agent AgentIdle AgentDone Unit :=
    Agent.agent (fn (s : RunState) => ResultT.mk (return (Result.ok (Pair.pair (mark_stopped s) unit))))

/// Answered -> Answered: the stop check after a send, before dispatch.
pub def Loop.check_stop_answered : Agent AgentAnswered AgentAnswered (Option Unit) :=
    Agent.agent agent_stop_step

/// Answered -> Done: keep the assistant message, synthesize an error
/// result for every preempted tool, and end normally with `stopped`.
pub def Loop.stop_after_send (turn : Turn) : Agent AgentAnswered AgentDone Unit :=
    Agent.agent (fn (s : RunState) => agent_stop_after_run turn s)

/// The existing dispatch-or-finish branch, extracted so the stop match
/// stays one level deep (the self-hosted parser's nested-match rule).
#[terminating]
def loop_dispatch_or_finish (turn : Turn) : Agent AgentAnswered AgentDone Unit :=
    match turn.stop {
        StopReason.tool_use_stop =>
            Agent.bind (Loop.dispatch turn) (fn (results : List Content) => Agent.and_then (Loop.append_results turn results) Loop.iterate),
        _ => Agent.bind (Loop.check_cutoff turn) (fn (cont : Option Unit) => loop_finish_or_continue turn cont),
    }

/// A reply cut off mid-text continues while the run allows it; any other
/// finish is final.
#[terminating]
def loop_finish_or_continue (turn : Turn) (cont : Option Unit) : Agent AgentAnswered AgentDone Unit :=
    match cont {
        Option.some _ => Agent.and_then (Loop.continue_cutoff turn) Loop.iterate,
        Option.none => Loop.finish turn,
    }

/// The line that asks the model to pick up a cut-off reply.
pub def Loop.continue_prompt : String :=
    String.concat "[your reply was cut off at the output limit; continue exactly where it stopped, "
        "without repeating what you already wrote]"

/// Should this run continue the reply? `some` when it was cut off with
/// text in it and the run has continuations left.
pub def Loop.check_cutoff (turn : Turn) : Agent AgentAnswered AgentAnswered (Option Unit) :=
    Agent.agent (fn (s : RunState) =>
        let go : Bool := Loop.should_continue_cutoff s.continue_cutoffs turn in
        let out : Pair RunState (Option Unit) := Pair.pair s (if go then Option.some unit else Option.none) in
        ResultT.mk (return (Result.ok out)))

pub def Loop.should_continue_cutoff (left : I64) (turn : Turn) : Bool :=
    Bool.and (I64.gt left 0)
        (Bool.and (StopReason.is_truncated turn.stop) (content_has_text turn.message.content))

/// Answered -> Idle: keep the cut-off reply, add the continue line, and
/// spend one continuation.
pub def Loop.continue_cutoff (turn : Turn) : Agent AgentAnswered AgentIdle Unit :=
    Agent.agent (fn (s : RunState) => agent_continue_run turn s)

def agent_continue_run (turn : Turn) (s : RunState) : ResultT String IO (Pair RunState Unit) :=
    ResultT.mk (do {
        let _ <- s.emit "\n[cut off at the output limit -- continuing]\n";
        return (Result.ok (Pair.pair (continue_state turn s) unit))
    })

def continue_state (turn : Turn) (s : RunState) : RunState :=
    let ask : Message := { role := Role.user, content := [Content.text Loop.continue_prompt] } in
    let history2 : List Message := List.append s.session.history [turn.message, ask] in
    let base : Session := s.session in
    let session2 : Session := { base with history := history2 } in
    let s2 : RunState := { s with session := session2, continue_cutoffs := s.continue_cutoffs - 1 } in
    s2

/// The value-level branch after one send: the stop check first, then the
/// usual dispatch-or-finish.
#[terminating]
def loop_after_send (turn : Turn) : Agent AgentAnswered AgentDone Unit :=
    Agent.bind Loop.check_stop_answered (fn (stopping : Option Unit) =>
        match stopping {
            Option.some _ => Loop.stop_after_send turn,
            Option.none => loop_dispatch_or_finish turn,
        })

/// The send's answer: a turn to dispatch, or the stop that cut it off.
#[terminating]
def loop_sent (sent : Option Turn) : Agent AgentIdle AgentDone Unit :=
    match sent {
        Option.some turn => Agent.bind (Loop.answered turn) (fn (t : Turn) => loop_after_send t),
        Option.none => Loop.stop_done,
    }

/// The budget's clear path: the stop check, then the send.
#[terminating]
def loop_uncapped : Agent AgentIdle AgentDone Unit :=
    Agent.bind Loop.check_stop (fn (stopping : Option Unit) =>
        match stopping {
            Option.some _ => Loop.stop_done,
            Option.none => Agent.bind Loop.send_stoppable loop_sent,
        })

/// One full iteration: the budget first, then ask, then either
/// dispatch-and-loop or finish. A spent budget ends the run through
/// `cap_done` instead of erroring; the two ask-arms agree on
/// `Agent Answered Done Unit`, which is what lets the value-level
/// branch on the stop reason live INSIDE one indexed program -- the
/// tool arm loops back to Idle via `append_results`, so the recursion
/// closes at the same indices. The stop checks sit at the same
/// boundaries; both end normally with the partial session.
#[terminating]
pub def Loop.iterate : Agent AgentIdle AgentDone Unit :=
    Agent.bind Loop.check_budget (fn (capped : Option Unit) =>
        match capped {
            Option.some _ => Loop.cap_done,
            Option.none => loop_uncapped,
        })

// ── Entry points ───────────────────────────────────────────────────────

/// Build the initial run state: a fresh session over the given config
/// and history, zero turns taken, nothing spent, `emit` the live-text
/// sink every provider call streams through (`Provider.silent_emit`
/// for a caller that wants no live output), and `gate` the approval
/// seam consulted before every tool run (`Gate.auto` for a caller
/// that wants no gate -- shuttle's own CLI and tests).
pub def Loop.initial_state (cfg : ProviderConfig) (reg : ToolRegistry) (system : String) (history : List Message) (turns_left : I64) (emit : String -> IO Unit) (gate : Gate) : RunState :=
    let session : Session := { config := cfg, system_prompt := system, tools := ToolRegistry.specs reg, history := history, turns := 0, spent := usage_zero } in
    let st : RunState := { session := session, reg := reg, turns_left := turns_left, emit := emit, gate := gate, always := List.empty, retries := 1, sleep_ms := silent_sleep, on_usage := silent_usage, should_stop := silent_stop, inbox := silent_inbox, side_spend := silent_side_spend, stopped := false, last_stop := Option.none } in
    st

def runstate_of_pair (p : Pair RunState Unit) : RunState :=
    match p { Pair.pair st _ => st }

/// Drive the loop from an explicit run state and return the FINAL
/// session -- transcript, accumulated usage and turn count all live
/// there, so this is both the result the caller reads and the value
/// `Session.save` checkpoints.
pub def Loop.run_state (st : RunState) : ResultT String IO Session := do {
    let p <- Agent.exec Loop.iterate st;
    let final : RunState := runstate_of_pair p;
    ResultT.mk (return (Result.ok final.session))
}

/// Drive the loop: fresh session, up to `turns_left` model calls.
pub def Loop.run (cfg : ProviderConfig) (reg : ToolRegistry) (system : String) (history : List Message) (turns_left : I64) (emit : String -> IO Unit) (gate : Gate) : ResultT String IO Session :=
    Loop.run_state (Loop.initial_state cfg reg system history turns_left emit gate)
