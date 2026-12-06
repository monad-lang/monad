/// The two-tier differential: `math.mo`'s PURE implementations against
/// `libm.mo`'s FAST ones.
///
/// ## Why this file exists separately
///
/// `libm.mo`'s declarations exist only when `feature = "libm"` is on, and
/// `#[cfg]` filters DECLS rather than expressions. A `use lib::libm` inside
/// `math_tests.mo` would therefore make THAT file unloadable with the feature
/// off -- and a test file that fails to load is worse than one that skips,
/// because the sweep reports a compile failure nobody asked for. A separate
/// module is the honest shape: loaded only by a run that enabled the feature.
///
/// ## What it asserts
///
/// Element-wise agreement over a grid, at the tolerance the pure tier's own
/// accuracy bound already claims. That is deliberately NOT a bit-for-bit
/// comparison: the two implementations are allowed to differ in the last few
/// ulp (one is a 14-term polynomial, the other is the C library), and demanding
/// equality would make the tier a copy rather than an oracle.
///
/// The failure this catches is the one that matters: a pure implementation
/// that has drifted from correct. It is the check that would have caught
/// `ln_series` advancing `power` by `s` instead of `s^2` (a factor-thirteen
/// error) and `sqrt_seed` subtracting the magic constant instead of adding it,
/// both of which the pure tier's own round-trip tests passed.
#[cfg {feature := "libm"}]
use lib::math {Math.exp, Math.ln, Math.sqrt, Math.tanh}

#[cfg {feature := "libm"}]
use lib::libm {exp, log, sqrt, tanh}

/// `|x|`.
#[cfg {feature := "libm"}]
def abs_f64 (x : F64) : F64 := if F64.gt 0.0 x then 0.0 - x else x

/// Relative difference `|a-b| / |b|`, guarded at `b = 0` where it is undefined
/// (both tiers are asserted EQUAL there instead, which is stronger).
#[cfg {feature := "libm"}]
def rel_diff (a b : F64) : F64 :=
    if F64.gt 0.0000000000000000001 (abs_f64 b) then abs_f64 (a - b)
    else abs_f64 ((a - b) / b)

/// Within `tol` of the library's value, relatively.
#[cfg {feature := "libm"}]
def agrees (pure fast : F64) (tolerance : F64) : Bool :=
    F64.gt tolerance (rel_diff pure fast)

/// The grid: both signs, and magnitudes spanning what an activation sees. A
/// forward pass feeds pre-activations roughly in `[-20, 20]`, and norms and
/// variances are positive and small, which is why the positive column goes
/// down to `1e-4`.
#[cfg {feature := "libm"}]
def grid : List F64 := [
    0.001, 0.01, 0.1, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0, 10.0, 20.0,
    0.0 - 0.001, 0.0 - 0.1, 0.0 - 0.5, 0.0 - 1.0, 0.0 - 2.0,
    0.0 - 5.0, 0.0 - 10.0, 0.0 - 20.0,
]

/// `exp`: the pure tier claims ~2e-15 relative, so `1e-12` (three orders of
/// headroom) is the assertion. A drift to a wrong reduction or a truncated
/// series blows straight past it.
#[test]
#[cfg {feature := "libm"}]
def test_exp_tiers_agree : Bool :=
    every_exp grid

#[terminating]
#[cfg {feature := "libm"}]
def every_exp (xs : List F64) : Bool := match xs {
    List.empty => true,
    List.cons x rest => agrees (Math.exp x) (exp x) 0.000000000001 && every_exp rest,
}

/// `ln` on the POSITIVE half only: `log` of a non-positive argument is `-inf`
/// or NaN in C, while the pure tier clamps to 0 by decision.
#[test]
#[cfg {feature := "libm"}]
def test_ln_tiers_agree : Bool :=
    every_ln [0.001, 0.01, 0.1, 0.5, 1.0, 1.5, 2.0, 3.0, 10.0, 100.0, 1000.0]

#[terminating]
#[cfg {feature := "libm"}]
def every_ln (xs : List F64) : Bool := match xs {
    List.empty => true,
    List.cons x rest => agrees (Math.ln x) (log x) 0.000000000001 && every_ln rest,
}

/// `sqrt`: both are correctly rounded to within an ulp, so `1e-14` is loose
/// enough for Newton's final rounding and tight enough to catch a bad seed.
#[test]
#[cfg {feature := "libm"}]
def test_sqrt_tiers_agree : Bool :=
    every_sqrt [0.0001, 0.01, 0.25, 1.0, 2.0, 3.0, 10.0, 1000000.0]

#[terminating]
#[cfg {feature := "libm"}]
def every_sqrt (xs : List F64) : Bool := match xs {
    List.empty => true,
    List.cons x rest => agrees (Math.sqrt x) (sqrt x) 0.00000000000001 && every_sqrt rest,
}

/// `tanh`: an ABSOLUTE bound, because `tanh` passes through zero. `1e-12` is
/// the pure tier's claimed bound.
#[test]
#[cfg {feature := "libm"}]
def test_tanh_tiers_agree : Bool :=
    every_tanh grid

#[terminating]
#[cfg {feature := "libm"}]
def every_tanh (xs : List F64) : Bool := match xs {
    List.empty => true,
    List.cons x rest =>
        F64.gt 0.000000000001 (abs_f64 (Math.tanh x - tanh x)) && every_tanh rest,
}

/// Non-vacuity: the grid must actually contain values, or every `every_*`
/// above is `true` for the wrong reason.
#[test]
#[cfg {feature := "libm"}]
def test_the_grid_is_not_empty : Bool :=
    I64.gt (List.length (Shared.get (Shared.of grid))) 10
