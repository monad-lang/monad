/// The Lean4 verification kernel's library root.
///
/// `use lib::kernel::level` and friends resolve through this file, and
/// `use lean {...}` resolves here. The hub re-exports the PUBLIC surface only
/// (the doctrine `lang/src/lib.mo` states): a caller that wants
/// `Level.norm` names `lean::kernel::level`, and a hub mirroring every module
/// would be a second index that always drifts.
///
/// Layer order, each building on the one above:
///
///   * `kernel::ordering` -- the three-way comparison every layer shares.
///   * `kernel::level`    -- universe levels, normalization, cumulativity.
///   * `kernel::name`     -- hierarchical names.
///   * `kernel::expr`     -- the term language, and the local context.
///   * `kernel::env`      -- declarations: axioms, definitions, inductives,
///                           constructors, recursors.
///   * `kernel::whnf`     -- reduction (beta/delta/iota/zeta/projection).
///   * `kernel::conv`     -- definitional equality, three-valued.
///   * `kernel::infer`    -- bidirectional type inference and checking.
///   * `codec::sexpr`     -- the s-expression reader/writer the exporter uses.
///   * `codec::decl`      -- declarations <-> s-expressions.
///   * `api::kernel`      -- the public entry points, and the CLI's engine.
///
/// The mote depends on `init`, `std` and `parsec` and nothing else; see
/// `mote.toml` for why not depending on `lang` is the point.
pub use lib::kernel::ordering {Ordering}
pub use lib::kernel::level {Level}
pub use lib::kernel::name {Name}
pub use lib::kernel::expr {
    BinderInfo, Literal, Expr, LocalDecl, LocalContext
}
pub use lib::kernel::env {
    ReducibilityHints, ConstantInfo, Environment
}
