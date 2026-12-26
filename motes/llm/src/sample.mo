/// Greedy decoding.
///
/// ## Why greedy only, for now
///
/// Temperature, top-k and top-p all read the same logits and add a sampling
/// step; none of them needs a new primitive. What they DO need is a reason to
/// trust the logits underneath, and greedy is the only decoder whose output is
/// a direct function of `argmax` -- so a wrong greedy token is a wrong LOGIT,
/// while a wrong sampled token might have been the sampler. Greedy proves the
/// numerics; sampling is a later increment that inherits that proof.
///
/// ## Why `argmax` picks the FIRST maximum
///
/// `Tensor.argmax` compares with a strict `>`, so a tie goes to the lowest
/// index. That is what makes decoding deterministic: with `>=` the last of
/// several equal logits would win, and two runs of one model would produce
/// different text while every individual step looked correct.
///
/// ## What a stop condition means here
///
/// `generate` runs a fixed number of tokens. It does NOT look for an
/// end-of-sequence id, because the id is a property of the TOKENIZER, not of the
/// model -- a caller with a real tokenizer passes its EOS id to
/// `generate_until`. Baking in a guess would make every model stop at whatever
/// that guess meant, or never stop at all.
use std::derive {}

use tensor::lib {ModelConfig, Tensor, Tensor.argmax, Tensor.from_list}
use lib::model {Model, ModelError}
use init::buf {Buf}
use lib::forward {logits}

/// The next token: `argmax` of the LAST position's logits.
///
/// The last position is the only one whose logits predict the token AFTER the
/// prefix; taking an earlier row would decode from a shorter context and
/// silently ignore the tail of the prompt. That is why this reads `rows - 1`
/// rather than `0`.
pub def next_token (m : Model) (tokens : List I64) : Result ModelError I64 :=
    let m1 := m in
    match logits m1 tokens {
        Result.err e => Result.err e,
        Result.ok out =>
            match last_row out {
                Result.err e => Result.err e,
                Result.ok row => argmax_of row,
            },
    }

/// The final row of `[n, vocab]`, as its own `[1, vocab]` tensor.
///
/// Through `Tensor.slice`, which refuses a read past the source -- so an EMPTY
/// token list is an error here rather than a read of whatever preceded the
/// buffer.
def last_row (out : Tensor) : Result ModelError Tensor :=
    // Destructured ONCE, then rebuilt: `Tensor` is linear and `Tensor.slice`
    // wants an owned tensor, so a `Shared` view of `out` would be a second
    // handle to one linear value (a `Shared.get` borrow also cannot be stored or
    // returned). Copying the last row's elements is the honest path, and it runs
    // once per generated token.
    match out {
        { rows := n, cols := v, data } =>
            if I64.beq n 0
            then Result.err (ModelError.bad_token "no positions to decode from")
            else
                let take : I64 := if I64.lt (n - 1) 0 then 0 else n - 1 in
                Result.ok (Tensor.from_list 1 v
                    (last_row_elems data (take * v) v 0 List.empty)),
    }

/// `v` elements from `src` starting at `start`, in order.
#[terminating]
def last_row_elems (src : Buf F32) (start : I64) (v : I64) (j : I64)
    (acc : List F32) : List F32 :=
    if I64.lt j v
    then
        let b := src in
        last_row_elems b start v (j + 1)
            (List.cons (Buf.get_f32 b (start + j)) acc)
    else List.reverse acc

def argmax_of (t : Tensor) : Result ModelError I64 :=
    match Tensor.argmax t {
        Result.err e => Result.err (ModelError.bad_token e),
        Result.ok i => Result.ok i,
    }

/// `n` more tokens, appended to the prefix.
///
/// The prefix is kept in full and re-run each step: no KV cache, so this is
/// `O(n^2)` in the sequence length. At a tiny model's sizes that is the point
/// -- this is the REFERENCE a cached path is later differential-tested against,
/// and a cache sharing the reference's bug would agree with it.
#[terminating]
pub def generate (m : Model) (prefix : List I64) (n : I64) : Result ModelError (List I64) :=
    // EVERY STEP READS THE MODEL, and a `Model` is linear, so the driver re-binds
    // it to a BARE alias per step and passes it as a parameter: the affine rule
    // counts a parameter's uses and an alias is exempt
    // (`view-migration-state.md` rules 1 and 3). That is the whole job the
    // `Shared` handle used to do here, without an allocation.
    let view := m in
    if I64.lt 0 n
    then generate_go view n 0 prefix
    else Result.ok prefix

/// The accumulator is an OWNED `List I64` threaded forward, not a `Shared` one:
/// each step appends and hands the result on, so there is only ever one
/// reference and a `Shared` view would be a second one for no benefit.
#[terminating]
def generate_go (m : Model) (n : I64) (i : I64) (acc : List I64)
    : Result ModelError (List I64) :=
    if I64.lt i n
    then
        let m1 := m in
        let acc2 := acc in
        match next_token m1 acc2 {
            Result.err e => Result.err e,
            Result.ok tok => generate_go m1 n (i + 1) (List.append acc2 [tok]),
        }
    else Result.ok acc

/// `n` more tokens, stopping early at `eos`.
///
/// `Bool.not (I64.beq tok eos)` continues; the EOS token is NOT included in the
/// result, because a caller joining tokens into text does not want the marker.
pub def generate_until (m : Model) (prefix : List I64) (eos : I64) (n : I64)
    : Result ModelError (List I64) :=
    let view := m in
    if I64.lt 0 n
    then generate_until_go view n 0 prefix eos
    else Result.ok prefix

#[terminating]
/// One step, with the borrowed view closed: the accumulated list is OWNED
/// again by the time anything returns it, because a `Shared.get` borrow cannot
/// be stored or returned (`borrowed_value_escapes`).
def step_until (m : Model) (n : I64) (i : I64) (acc : List I64) (tok : I64)
    (eos : I64) : Result ModelError (List I64) :=
    if I64.beq tok eos
    then Result.ok acc
    else generate_until_go m n (i + 1) (List.append acc [tok]) eos

#[terminating]
def generate_until_go (m : Model) (n : I64) (i : I64) (acc : List I64) (eos : I64)
    : Result ModelError (List I64) :=
    if I64.lt i n
    then
        let m1 := m in
        let acc2 := acc in
        match next_token m1 acc2 {
            Result.err e => Result.err e,
            Result.ok tok => step_until m1 n i acc2 tok eos,
        }
    else Result.ok acc
