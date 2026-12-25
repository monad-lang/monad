# Termination Checking

Monad checks recursive definitions for termination. The check is structural,
and both compilers run it, on every `def`, by default.

> [!WARNING]
> **The check is structural, and both compilers enforce it.** A recursive call
> is accepted only when one of its arguments is a subterm bound by pattern
> matching *inside* the corresponding parameter, so recursion over `List`, `Nat`
> or any inductive type is fine while counting down an `I64` is not — that needs
> `#[terminating]` or `#[partial]`. It is the case you are most likely to hit.

## Why It Exists

In a dependently typed language, the type checker evaluates terms. A
non-terminating definition would make the checker loop, and — because a looping
definition can be given any type — would make the logic unsound. Only
definitions that provably terminate can be unfolded safely.

## The Rule: Structural Recursion

A recursive call is accepted when at least one argument is a **structural
subterm** of the corresponding parameter: something bound by pattern matching
*inside* that parameter, and therefore strictly smaller.

This is accepted, because `tail` comes out of destructuring `xs`:

```monad
def length {A : Type} (xs : List A) : I64 :=
    match xs {
        empty => 0,
        cons a tail => 1 + length tail
    }
```

So is this, recursing on `m` from `succ m`:

```monad
def double_nat (n : Nat) : Nat :=
    match n {
        zero => Nat.zero,
        succ m => Nat.succ (Nat.succ (double_nat m))
    }
```

Mutual recursion works too, as long as each step is structural:

```monad
def is_even (n : Nat) : Bool :=
    match n {
        zero => true,
        succ m => is_odd m
    }

def is_odd (n : Nat) : Bool :=
    match n {
        zero => false,
        succ m => is_even m
    }
```

## What Gets Rejected

Arithmetic recursion is the common case. `n - 1` is a *computed* value, not a
subterm of `n`, so the check cannot see that it decreases:

```monad,ignore
def countdown (n : I64) : I64 :=
    if n == 0 then 0 else countdown (n - 1)
```

Both compilers reject it, in the same words — below is the host's output, with
the elaborated call elided:

```text
error: Termination check failed for 'countdown'
  Recursive call: (countdown (... n 1i64))
  Argument(s) (...) are not structural subterms of parameter(s) (n)
    — add #[terminating] if this function is well-founded
```

The error prints the recursive call *after elaboration*, so the subtraction
arrives as its desugared `Sub` dispatch — and the two compilers spell that
dispatch differently (the host inlines the dictionary into a `match`, this
compiler keeps it as a call), so the middle line is the one line of the message
that differs between them. The self-hosted message is the reference; the
host's spelling is bootstrap-only. The parameter names at the end tell you
what it wanted either way.

## The Attributes

Two attributes decide what happens to a definition the structural rule cannot
justify. They are the only two.

### A written measure: `#[terminating <param>]`

A bare `#[terminating]` is **rejected** unless the structural rule already
proves the definition — it is not an assertion the compiler takes on trust any
more. What used to be a bare attribute is now a claim you have to make
falsifiable, by naming the parameter that shrinks:

```monad
#[terminating rest]
def fill (b : Buf F32) (i : I64) (rest : List F64) : Buf F32 :=
    match rest {
        List.empty => b,
        // position 0 is COMPUTED, so the left-to-right rule stops there;
        // `rest` is destructured to `more`, which is a strict subterm
        List.cons x more => fill (Buf.set_f32_own b i (F64.to_f32 x)) (I64.add i 1i64) more,
    }
```

The name must be a declared parameter, and **every** recursive call must pass a
strict subterm of it. `#[decreasing <param>]` is the older spelling and is
verified identically. A measure that does not hold is an error, in both modes:
this is the difference between the old attribute and this one.

A strict subterm means a constructor projection — `rest` to `more`,
`Nat.succ s` to `s`. It does **not** include arithmetic:

```monad
#[decreasing n]
def fact (n : I64) : I64 :=
    if n == 0 then 1 else n * fact (n - 1)   // error: `n - 1` is not a subterm
```

### `#[partial]`

"This may not terminate, and that is intended" — the one exemption that needs no
justification. It is where a definition whose measure is not statable must go: an
`I64` counter (`fact (n - 1)` above), an `F64` convergence loop, a `String` being
shortened, an interpreter driver loop. It is the corpus idiom, not a rarity.

```monad
#[partial]
def factorial (n : I64) : I64 :=
    if n == 0
    then 1
    else n * factorial (n - 1)
```

So the difference between the two is what you are telling the reader and what
the compiler does with it: a **measure** is a claim that is checked and may fail;
`#[partial]` is an admission that is accepted and asserts nothing.

## The Ratchet

A mote declares its enforcement in `mote.toml`:

```toml
[termination]
mode = "warn"
```

The default (no table) is `error`. `warn` demotes exactly one verdict — a bare
`#[terminating]` on a definition the structural rule cannot justify — so a mote
can migrate over time. It is narrower than the affine ratchet on purpose: a
*written measure that does not hold* still fails in `warn` mode, because that is
a false claim rather than debt. Delete the table when the mote reaches zero.

`init` and `std` carry no table and are at `error`; the remaining motes are at
`warn` while they migrate.

## Practical Guidance

The rule is narrow, so most recursion falls into one of three cases:

- Recursing over `List`, `Nat`, or any inductive type usually just works —
  recurse on what the `match` bound, not on something you computed.
- Counting down an `I64` needs `#[terminating]`. This is by far the most common
  case.
- Converting the loop counter to `Nat` makes the recursion structural and removes
  the need for the attribute, at the cost of unary arithmetic.
- The standard library uses these attributes freely; they are not a code smell.

Code written this way is accepted by both compilers, and stays accepted if the
checker ever grows stricter than the structural rule.

## Limitations

In both implementations the check is deliberately simple:

- No termination inference beyond the structural rule — no size measures, no
  lexicographic orderings, no user-supplied well-founded relations.
- The attributes are trusted, not verified.
- Accumulator-passing recursion where the decreasing argument is not the
  structurally-matched one is not recognised.

Next, we'll look at **linear types**.
