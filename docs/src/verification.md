# Verification: Threat Model and Claims Ledger

Living document for the verified-compiler effort (plan:
`plans/bootstrapping/isa-formalization-and-verified-compiler.md`, tracks A
and B). Every later phase files its claims here FIRST, with the strongest
status the system can give them today. Pattern adopted from
`plans/library-ideas/pure-tls-verification.md` §4; threat-model shape
adapted from Rattle's `docs/THREAT_MODEL.md` — inspiration, not imitation
(`plans/research/rattle-comparison.md`).

Status: B0 draft, 2026-12-28. **Honest headline: nothing in this repository
is verified end-to-end today.** Every row below says what backs a claim
right now, and most rows say "nothing yet".

## What a verified build would guarantee

The target shape (Rattle's guarantee list, Monad-native), stated so later
phases have something to be measured against. None of it holds today:

- A program carrying a `Prop`-typed specification meets that specification
  when the bytes the compiler emits are run on the ISA model
  (`motes/isa/`) — the capstone theorem, Rattle `exprc`'s one line.
- `Prop`-typed fields and proof terms are erased at codegen, so proofs cost
  nothing at runtime and cannot change the program's behaviour.
- No undefined behaviour from Monad source: the only raw-memory boundary is
  `#[native]`/`#[extern "c"]`, kept narrow per AGENTS.md "Memory Safety".

We make no claims about time, memory usage, or side channels. A claim about
IO describes the program's syscalls, not what ends up on disk.

## What is trusted (the TCB, enumerated)

1. **The Rust bootstrap host** (`monad-rs`, `rust/`). It compiles rung 1 of
   the self-hosted compiler. It remains in the TCB until B5 shrinks its
   role; Rattle has the same shape (bootstrapped from AnTT).
2. **The self-hosted checker over `Term`** — the intended kernel and trust
   boundary. Today it IS the authority, with no separate re-checkable kernel;
   compiler-core-verification Phase B extracts that kernel. Until then the
   checker's own soundness holes are holes in every claim below.
3. **The elaborator and parser** (`lang/src/`). Untrusted in principle
   (Rattle's frontend caveat); de facto trusted today because no kernel
   re-check exists yet. B2 is what removes this row from the TCB.
4. **Codegen** (`codegen/`, `llvm/`, plus `llc`/`clang`). Untrusted; today
   backed only by differential testing, tomorrow by B4's per-pass refinement
   theorems stated against the ISA model.
5. **The C runtime** (`runtime/src/runtime.c`, Boehm GC) and the native
   implementations (`rust/core/src/core_native.rs`). Trusted. The opaque
   native bitops are the measured reason A0's pure word model exists.
6. **The ISA model itself** (`motes/isa/`, from A0). Its own assumptions:
   our reading of the RISC-V unprivileged spec (no Rattle RISC-V model
   exists to port), and QEMU/real hardware as the differential oracle —
   an oracle agrees with us, it does not prove us right.
7. **The build and distribution chain**: the nightly pin
   (`nix/nightly.nix`), cachix, and the bootstrap-window fallback
   (`bootstrap/nightly-floor.txt`).

Not trusted, because their output is checked: proof automation (when it
comes, B3+) — it returns `Path` terms the kernel re-checks, never a mutable
goal state.

## Claims ledger

Statuses: **proved** (a `Path` term the checker accepts), **differential**
(tested against an oracle), **assumed** (stated, not backed), **blocked**
(cannot be stated or checked today). "Over the spec" means proved about the
pure model, with the refinement to natives still assumed.

| Phase | Claim | Status | Mechanism / blocker |
|---|---|---|---|
| A0 | word-model ops (`U32`/`U64` over `Nat`) match the native bitops | assumed → differential | refinement theorems planned; KAT-style vectors against the natives today |
| A0 | word-model `mul`/`divmod` match the native `U32` ops | differential | LANDED 2026-12-30 (A4.1 prerequisite): `word_mul`/`word_mul_wide`/`word_divmod` in `lib::word` -- shift-and-add and restoring division over the bit lists; differential vectors against `U32.mul`/`U32.div`/`U32.rem` (12+12 vectors, small values: Peano conversions cost O(value)) |
| A1 | RV64 decode is total on well-formed encodings | blocked | captured-motive hole (below) bars the induction |
| A1 | the step function executes RV64I+M per the unprivileged spec | differential | 30 hand-assembled program tests (2026-12-28; M extension 2026-12-30: mul/mulh/mulhsu/mulhu/div/divu/rem/remu over `word_mul`/`word_divmod`, spec edge cases pinned -- zero divisor, minInt/-1 overflow, signed truncation toward zero). The M-extension tests exposed and fixed a decoder bug: shift-immediate checked funct7 (bits 25-31) but RV64 shamt is 6 bits (20-25), so every shamt >= 32 decoded illegal; the decoders now check bits 26-31 (`f6_of`), regression-pinned at shamt 40. QEMU comparison is A2 |
| A2 | model and QEMU agree on the fixture programs | differential | LANDED 2026-12-28, six fixtures as of 2026-12-30: `scripts/check-isa-differential.sh`, agreeing on stdout bytes + exit code (add_chain 13, branch_loop 15, hello 17 bytes + 7, memory 42, mul_div 74 -- the M extension, shift_slt 13); exit code (a0 at the exit ecall) vs the model's low byte of x10 at the same halt; wired into CI skip-clean |
| A3 | step determinism | blocked | captured-motive hole: induction over steps captures the state |
| A3 | small-program correctness (sum 1..n) | blocked | same; needs MoMath vocabulary (on the `momath` branch) |
| A4 | x86-64 emitted-subset model matches hardware | differential -- LANDED 2026-12-30 | A4.1+A4.2 on branch `isa/a4-x86` (draft PR #399): `motes/isa/src/x86.mo` (16 GPRs + CF/ZF/SF/OF + RIP, REX/ModRM/SIB decoder, exec over the measured 48-mnemonic emitted subset) + `X86Process` (write rax=1 / exit rax=60) + `x86_load_elf` (elf_load.mo generalized to a machine-parameterized `load_elf`; RV64 behavior unchanged). `scripts/check-x86-differential.sh` runs 5 fixtures three ways -- qemu-x86_64, the host CPU (high-base link; low-base static ELFs segfault natively past mmap_min_addr=65536, which also validates qemu as oracle), and the model -- comparing stdout BYTES plus exit code: 5/5 agree, hello reproducing "hello from x86\n" (15 bytes) + exit 7 exactly (~4m28s per run, Peano address conversions dominate). 27 unit tests (llvm-mc-verified encodings) + 3 process tests. Trusted boundary: the generated file's `Buf.of_list_own` (native) + motes/elf's parser. Recorded scope: no 16-bit forms, no parity flag, not/neg/mul/cmov/string ops deferred, shift/undefined-flag choices in the module header. A4.3 (Monad-compiled fixtures with runtime-native calls as boundary) NOT yet run |
| A5 | "the bytes print what the interpreter returns" | differential | LANDED 2026-12-29: process model with write/exit syscalls + output channel; harness compares stdout bytes + exit code, five fixtures agree (hello: 17 stdout bytes + exit 7 reproduced exactly) |
| A5 | the ELF loader copies PT_LOAD segments to their vaddrs, zero-fills the memsz tail, and sets pc = entry | differential | LANDED 2026-12-29: `motes/isa/src/elf_load.mo` (`rv64_load_elf`), pure over the parsed `Elf` record + `List U8`; 12 unit tests (handcrafted records: execute-after-load, shared-vaddr overwrite order, bss zero-fill overwrite + stop-at-memsz, 7 refusals); the harness now feeds whole ld.lld ELFs through motes/elf + the loader -- 5/5 fixtures agree, no binutils in the model leg. Trusted boundary moved from llvm-objcopy to the generated file's `Buf.of_list_own` (native) + motes/elf's parser. Scope decisions recorded in the module header: LE ELF64 RISC-V ET_EXEC only; PT_LOAD file ranges disjoint and in increasing offset order (ld.lld's shape); addresses convert through Peano `Nat` (measured ~9s per fixture compiled, dominated by the 0x2000 vaddr) |
| B1 | the interpreter agrees with the small-step semantics on the pinned corpus | blocked | captured-motive hole; semantics defs themselves are A/B1 work |
| B2 | parser round-trip, elaboration soundness | blocked | removes the frontend from the TCB; gated on compiler-core-verification |
| B3 | exprc capstone: model-run bytes equal the interpreter's result | blocked | the template theorem; needs A1-A3 + the hole fix |
| B4 | per-pass refinement Term → IR → bytes | blocked | grows from B3 |
| B5 | self-verification capstone | blocked | the standing self-hosted capstone plus proven compiler properties |

## Known holes

- **Captured-motive eliminator hole (CRITICAL, open).** An eliminator whose
  motive captures a variable skips its arm check — both induction arms can
  be arbitrary and still accepted
  (`plans/implementations/elim-captured-motive-skips-arms.md`, known-bug,
  critical, 2026-12-27). This affects `proofs/` TODAY: no captured-family
  induction is trustworthy until the fix and its mutation pin land. It is
  the reason the ledger's proof rows are "blocked" rather than "planned".
  MoMath Phase 5 refused to ship an `omega` tactic for this reason — a
  tactic returning an unchecked term is a proof-hole generator.
- **Native bitops are opaque.** `U32.and/or/xor` etc. have no bodies, so
  laws about real arithmetic do not reduce (measured in
  pure-tls-verification). A0's pure word model plus refinement theorems is
  the workaround; until the refinement lands, every word-level claim is
  "over the spec".
- **The frontend is trusted** (row 3 above) — Monad inherits Rattle's
  caveat until B2 lands.
- **The Rust host is in the TCB** (row 1) until B5.
- **Previously open, now closed:** ISSUE-20 (`ap`-capture) resolved
  2026-12-27; ISSUE-14 (termination) closed 2026-12-16 via the termination
  checker; ISSUE-19 (`bignat` breaking definitional reduction) fixed
  2026-12-16, pinned by `proofs/src/nat_reduction_props.mo`. Recorded here
  so the ledger shows its history, per the print-every-axiom discipline.

## Maintenance rule

A phase is not done when its code lands; it is done when every claim it
makes has a row in the ledger above with the strongest status the system
can actually give it — and any row that cannot be strengthened says so,
in this document, before the phase's PR is opened.
