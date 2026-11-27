/// The effect interpreter a runtime supplies: given one effect `E` from an
/// `update`, run it in the base monad `N` and optionally produce a message to
/// fold back into the current batch.
///
/// The pure fold never invents an effect; it only ever calls through this.
/// That is what keeps `Program` testable with a mock monad and a mock host
/// (see `src/tests/program_tests.mo`) while a real runtime supplies `N := IO`.

/// A host is one function, wrapped so its type parameters are nameable.
///
/// `N` is the base monad, `E` the effect vocabulary the app's `update` may
/// return, `Msg` the app's message type.
pub type Host (N : Type -> Type) (E : Type) (Msg : Type) {
    host (run_effect : E -> N (Option Msg))
}

/// Run one effect. The accessor exists so a caller never matches on `Host`
/// itself, which keeps the representation free to change.
pub def Host.run_effect {N : Type -> Type} {E : Type} {Msg : Type}
    (h : Host N E Msg) (effect : E) : N (Option Msg) :=
    match h { Host.host f => f effect }

/// A host that performs nothing and never produces a message: the right host
/// for a program whose effects are all inert in a test, and for a headless run
/// that only cares about the model.
pub def Host.ignore [Monad N] {N : Type -> Type} {E : Type} {Msg : Type} : Host N E Msg :=
    Host.host (fn (_effect : E) => Monad.pure Option.none)
