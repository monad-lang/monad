/// The `libm` fast tier: `#[extern "c"]` bindings to the elementary functions
/// the C library already provides.
///
/// ## Why a separate module, and why gated
///
/// `math.mo` carries the PURE implementations, which are the reference
/// semantics: they run under `monad eval`, in the interpreter, on every
/// backend, and in a kernel. This module is the FAST tier -- one symbol per
/// function, resolved by the linker against libm -- and it exists because a
/// polynomial approximation of `expf` costs tens of instructions where the
/// library's costs one call, and an LLM forward pass is millions of them.
///
/// It is gated on the `libm` FEATURE rather than being the only
/// implementation, because `#[extern "c"]` is the self-hosted path only (the
/// Rust host ignores the attribute, `motes/ffi_example/src/libc.mo`'s header
/// records that), so an ungated use would make the mote unloadable by the
/// bootstrap host. The pure tier is the default; this is the opt-in.
///
/// ## Why there is no `expf` here, and it is a COMPILER BUG not a choice
///
/// An `#[extern "c"]` def whose declared return type is `F32` is MISCOMPILED:
/// the extern wrapper emits
///
/// ```llvm,ignore
/// %t2  = call float @expf(float %t1)
/// %t3  = bitcast float %t2 to i32
/// %t4  = zext i32 %t3 to i64      ; <-- the BIT PATTERN, zero-extended
/// ret i64 %t4
/// ```
///
/// where the `F64` case correctly does `fpext float %t2 to double` and
/// `bitcast double to i64`. So a caller of `expf` receives the raw f32 bit
/// pattern where the `F64` representation of the value belongs: `expf 1.0f32`
/// evaluated to `5e-315` (the f32 pattern `1076754516` reinterpreted as a
/// double) instead of `2.718281828`. The parameter direction is correct
/// (`trunc` + `bitcast`); only the RETURN is wrong, and only for `f32`.
///
/// Measured 2026-12-05 on the tree at `74d9b3cf`, in a standalone mote with no
/// tensor code involved, so it is general. Filed as
/// `implementations/extern-f32-return-is-not-widened`. Until it is fixed, the
/// single-precision symbols are NOT bound here -- a silent `5e-315` from
/// `softmax` is exactly the class of failure this project exists to make
/// impossible, and a missing name is a build error a reader can act on.
///
/// This costs nothing today: every `Math.*_f32` pure function computes in
/// `F64` and narrows ONCE at the end (see `math.mo`'s header), so the `F64`
/// bindings below are already the right shape for a single-precision caller --
/// call `F64.to_f32` on the result. Binding `expf` would only have saved that
/// one narrowing, at the cost of a different (single-precision) answer.
///
/// ## The `F64` ABI, which is correct
///
/// An `F64` crosses the ABI as a `bitcast` to `i64` in both directions, and the
/// `double` form of each function is exact. Verified 2026-12-05: `exp 1.0`,
/// `sqrt 2.0`, `tanh 1.0` and `log 10.0` all return their correctly-rounded
/// doubles.
// ─── the bindings ────────────────────────────────────────────────────
//
// Pure reads with no out-parameter and no state, so they keep their bare
// return types rather than being `RawIO` (AGENTS.md's IO wrapping rules: a
// pure getter is not an effect).

/// `e^x`, double precision.
#[cfg {feature := "libm"}]
#[extern "c"]
pub def exp (x : F64) : F64

/// `ln x`, double precision.
#[cfg {feature := "libm"}]
#[extern "c"]
pub def log (x : F64) : F64

/// `sqrt x`, double precision.
#[cfg {feature := "libm"}]
#[extern "c"]
pub def sqrt (x : F64) : F64

/// `tanh x`, double precision.
#[cfg {feature := "libm"}]
#[extern "c"]
pub def tanh (x : F64) : F64
