/// One bounded retry policy, shared by every provider call that is not the
/// main turn loop.
///
/// The main loop already retries through `Loop.retry_send`, which counts a
/// TOTAL attempt budget and sleeps between attempts. Two provider requests sit
/// OUTSIDE that loop and had no retry at all: context compaction's
/// summarization call, and the auto-mode safety classifier. A `request timed
/// out after 30000 ms` there is a transient transport failure like any other,
/// and reporting it as a compaction failure (or as an absent verdict) is the
/// wrong answer to "the network was slow once".
///
/// This is deliberately the SAME policy `retry_send` applies, not a second
/// opinion: `worth_resend` is the classification, and the budget/sleep are the
/// caller's. Keeping the classification in one place is what stops the two
/// paths from drifting into different ideas of what is retryable.
///
/// The sleep is a SEAM, exactly as in `retry_send`: `silent_sleep` costs
/// nothing (shuttle's CLI and every test), `Dumb.poll_sleep` keeps the
/// terminal responsive (weaver), and nothing here blocks a fiber's turn.
pub use shuttle::loop {Loop.worth_resend, Loop.retry_call}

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
