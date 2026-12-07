/// The BUDGET half of the one bounded retry policy shared by every provider
/// call that is not the main turn loop.
///
/// The main loop already retries through `Loop.retry_send`, which counts a
/// TOTAL attempt budget and sleeps between attempts. Two provider requests sit
/// OUTSIDE that loop and had no retry at all: context compaction's
/// summarization call, and the auto-mode safety classifier. A `request timed
/// out after 30000 ms` there is a transient transport failure like any other,
/// and reporting it as a compaction failure (or as an absent verdict) is the
/// wrong answer to "the network was slow once".
///
/// This module holds only the ATTEMPT BUDGET and the backoff ladder the caller
/// feeds to its own sleep seam: `default_attempts`, `default_backoff_ms` and
/// `delay_at`. The DRIVER and the retryability CLASSIFICATION live in
/// `shuttle::loop` (`Loop.retry_call`, `Loop.worth_resend`), and callers import
/// them from there.
///
/// It is deliberately NOT a second opinion: the numbers here are what
/// `retry_send` itself uses, so the two paths cannot drift into different
/// ideas of what a retry budget is.
///
/// WHY THE SPLIT IS MANDATORY, NOT STYLISTIC. This module used to re-export
/// `Loop.retry_call`/`Loop.worth_resend` for convenience, which made
/// `shuttle::retry` and `shuttle::loop` mutually importing -- a module cycle.
/// Both compilers now REJECT module cycles, so the re-export is gone and the
/// direction of the single edge is fixed: `loop.mo` uses `retry.mo` for its
/// budget constants, and nothing in `retry.mo` uses `loop.mo`.
///
/// A cycle is not a style problem: a loader cannot give either module a settled
/// interface before the other exists, so whatever it hands the first one is
/// provisional. Rejecting is the honest answer, and this split is the fix for
/// the one instance the compiler source's own closure had.

/// The default attempt budget for a non-loop provider call: one send plus two
/// resends. Three is the number the main loop's own `retries` uses.
pub def default_attempts : I64 := 3

/// The first backoff, in ms; each later wait adds `backoff_step`.
pub def default_backoff_ms : I64 := 2000

pub def backoff_step : I64 := 2000

/// The wait before attempt `n + 1`, given the first wait: linear, not
/// exponential. `retry_send` grows by `backoff_step` per attempt for the same
/// reason -- the failures this covers are a dropped connection or a slow
/// gateway, and a couple of seconds plus a growing margin is enough to ride
/// one out without making the user wait through a doubling ladder.
pub def delay_at (first : I64) (attempt : I64) : I64 :=
    first + backoff_step * (if I64.lt attempt 1 then 1 else attempt - 1)
