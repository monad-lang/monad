//! Bidirectional `infer`/`check` on `CoreTerm` — the second half of Phase 2
//! of `plans/implementations/typechecker-de-bruijn-core.md`.
//!
//! Replaces `core/src/eval/type.rs`'s single `type_check_with_env` (which
//! branches internally on whether `expected_type.is_known()`) with the
//! standard explicit two-mode split: `check` is used wherever an expected
//! type is already known, `infer` at the leaves/heads of an application
//! spine. Built entirely on Phase 0/1's `core_term`/`core_unify` — no new
//! variable-identity machinery here, just the control flow that decides
//! when to call `unify`/`instantiate`/`generalize`.
//!
//! Tested here against hand-built and lowered `CoreTerm` fixtures only
//! (Phases 0/1's style) — running this side by side against real `.mo`
//! files (the plan's parity-testing step) needs `CoreTerm`/the lowering
//! pass to cover `Lit`/`Con`/`Match` first (currently out of scope, see
//! `core_term.rs`'s and `lower_core.rs`'s doc comments), so is deferred to
//! a follow-up increment rather than attempted prematurely here.

use crate::core_term::{
  Atom, AtomTable, CoreConstructor, CoreLit, CoreMatchCase, CoreNative, CoreTerm, DebugName,
  MetaId, close, close_n, open_with, permute_binders,
};
use crate::core_unify::{MetaContext, UnifyError, force, instantiate, open_n, unify, zonk};
use crate::term::{GlobalRef, Identifier, NamePath, NumSuffix, TypeConstraint};
use crate::{AtomPathMap, Map, Set};
use std::sync::Arc;

/// Typing context: which type each currently-open `Free` atom has. Bound
/// variables are never looked up directly — `infer`/`check` always open a
/// binder (assigning it a fresh atom and an entry here) before recursing
/// into its body, so by the time a variable occurrence could need a type
/// lookup, it's always a `Free` with an entry, never a raw `Bound`.
///
/// Structured as a shared, immutable BASE (every globally-registered
/// def/inductive/instance/etc., built up once via `insert` before checking
/// begins) plus a small OVERLAY of locally-opened binders (`Lam` params,
/// match-case field bindings, ...) added via `extend` during checking
/// itself — mirrors `core_value::Env`/`EnvRef`'s own shared-tail,
/// O(1)-extend design (this module's own `core_unify` sibling), adapted
/// for atom-keyed (not de-Bruijn-indexed) lookup instead of a plain
/// index. `extend` never touches `base` at all — one `Arc` refcount bump
/// for the tail, one new overlay-cons allocation — unlike the plain
/// `BTreeMap` this type used to be, whose every binder-open cloned the
/// ENTIRE base (confirmed, on one real corpus file alone: ~9700 such
/// clones of a ~2300-entry map over the course of checking it, ~17.5M
/// total element-clones — the dominant cost behind the checker's
/// real-world runtime, well beyond anything in `try_resolve_class_method`
/// itself). `Atom`s are minted fresh (`Atom::fresh()`) and never reused,
/// so an overlay entry can never collide with a base entry — overlay is
/// simply checked first (fast path for the common case: a just-opened
/// local binder), falling back to `base` (an ordinary `BTreeMap` lookup)
/// for anything registered globally.
#[derive(Debug, Clone)]
pub struct TyCtx {
  base: std::sync::Arc<Map<Atom, CoreTerm>>,
  overlay: TyCtxOverlayRef,
}

#[derive(Debug)]
enum TyCtxOverlay {
  Nil,
  Cons(Atom, CoreTerm, TyCtxOverlayRef),
}

type TyCtxOverlayRef = std::sync::Arc<TyCtxOverlay>;

impl Default for TyCtx {
  fn default() -> Self {
    Self::new()
  }
}

impl TyCtx {
  pub fn new() -> Self {
    Self {
      base: std::sync::Arc::new(Map::new()),
      overlay: std::sync::Arc::new(TyCtxOverlay::Nil),
    }
  }

  pub fn get(&self, atom: &Atom) -> Option<&CoreTerm> {
    let mut cur = &self.overlay;
    loop {
      match cur.as_ref() {
        TyCtxOverlay::Nil => return self.base.get(atom),
        TyCtxOverlay::Cons(a, t, tail) => {
          if a == atom {
            return Some(t);
          }
          cur = tail;
        }
      }
    }
  }

  /// Registration-time insert — copy-on-write into `base` (an O(1) `Arc`
  /// refcount bump if this `TyCtx`'s base isn't currently shared with any
  /// other clone, the common case during the one-time, sequential
  /// "register every def/inductive/instance" phase this is meant for; a
  /// real O(n) copy only the first time after a `.clone()` shared it, not
  /// once per insert). NOT used for per-binder-open during type CHECKING
  /// itself — see `extend` for that, the actual hot path this type
  /// exists to make cheap.
  pub fn insert(&mut self, atom: Atom, typ: CoreTerm) {
    std::sync::Arc::make_mut(&mut self.base).insert(atom, typ);
  }

  /// O(1): the hot path. One `Arc` allocation for the new overlay frame,
  /// `base` just `Arc::clone`d (refcount bump, no copy) — never touches
  /// `base`'s own contents. Returns a NEW `TyCtx` rather than mutating in
  /// place, matching every call site's own "open a binder into a fresh,
  /// scoped ctx2" usage.
  pub fn extend(&self, atom: Atom, typ: CoreTerm) -> Self {
    Self {
      base: self.base.clone(),
      overlay: std::sync::Arc::new(TyCtxOverlay::Cons(atom, typ, self.overlay.clone())),
    }
  }
}

/// Whether a `StructInfo` entry describes an ordinary struct-like inductive
/// or a `class` (registered the same way, one field per method — see
/// `core_check_module.rs`'s `register_inductive`, D1). Lets
/// `is_class_atom` distinguish the two from `structs` alone — the
/// parameter already threaded through every one of `infer`/`check`/
/// `desugar_struct_literals`'s recursive call sites — instead of a
/// separate side table or process-wide registry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructKind {
  Struct,
  Class,
}

/// One registered struct-like inductive or class's field names and
/// (already-elaborated) declared types, in constructor-parameter order.
#[derive(Debug, Clone)]
pub struct StructInfo {
  pub kind: StructKind,
  /// `#[opaque]`: an abstract, native-backed type whose single constructor
  /// is an unreferenceable inhabitation WITNESS (I64…F64, Ptr, Cell, At).
  /// Matching on it is rejected, and so is constructing its witness.
  pub opaque: bool,
  pub fields: Vec<(Identifier, CoreTerm)>,
  /// E5: a struct field's own default value (`h: I64 := 100`), lowered —
  /// keyed separately from `fields` (rather than folded into its tuple
  /// shape) purely so the handful of existing `fields`-only consumers
  /// don't all need updating for a field this specific struct-literal
  /// gap needs. A struct literal omitting a field present here gets the
  /// default filled in instead of an `IncompleteConstructor` error.
  pub defaults: Map<Identifier, CoreTerm>,
}

/// One ordinary (possibly multi-constructor, e.g. `List`/`Option`)
/// inductive's declared param atoms and, per constructor, its field types
/// — still referencing the inductive's OWN param atoms freely (NOT yet
/// substituted with any specific use site's concrete type arguments; see
/// `match_case_field_types`, which does that substitution using
/// `param_atoms` to know which atom is which position). Lets a `match`
/// expression's pattern-bound variables get their real field types (E2)
/// instead of `Hole` — needed for a class-method call inside a match arm
/// on a pattern-bound variable (`cons a tail => ... Foldable.foldr f z
/// tail ...`) to resolve at all, since `Hole` unifies with anything
/// without binding any metavariable.
#[derive(Debug, Clone)]
pub struct ConstructorInfo {
  pub param_atoms: Vec<Atom>,
  pub fields: Vec<CoreTerm>,
  /// The atom each field binder was opened with, in the SAME order as
  /// `fields`. A constructor's parameter list is a dependent telescope
  /// (`mk (fst : A) (snd : B fst)`), so field `k`'s type may mention
  /// fields `0..k` through these atoms. A match arm substitutes its own
  /// pattern binders in through `substitute_field_binders`; without
  /// that, `snd`'s type keeps an atom nothing else can ever name and
  /// prints as `<unknown>`.
  pub field_atoms: Vec<Atom>,
  /// Each field's declared name, in the SAME order as `fields` — added for
  /// `plans/implementations/named-field-construction.md`'s named-call
  /// resolution (`try_desugar_named_call`), which needs to match a
  /// `NAME { field := value, ... }` call's own field names against a
  /// constructor's declared param names; nothing else in this file reads
  /// field NAMES today (`fields`' positional types were always enough for
  /// ordinary positional construction). Kept as a parallel `Vec` rather
  /// than folded into `fields`' own tuple shape for the same reason
  /// `StructInfo.defaults` is kept separate (see its own doc comment) —
  /// so the many existing `fields`-only consumers don't need touching.
  pub field_names: Vec<Identifier>,
  /// This constructor's own declared RETURN type expression — e.g.
  /// `Vec (Nat.succ len) A` for `Vec.cons`, `Eq A a a` for `Eq.refl` —
  /// still expressed over `param_atoms` (the constructor's own
  /// `Forall`-peeled vars, NOT yet substituted with anything). Added for
  /// `plans/implementations/evaluator-recursion-and-eq-rec-followup.md`'s
  /// Fix B: real dependent-index refinement in `Match` checking needs
  /// this to unify against a scrutinee's own concrete type (recovering
  /// each `param_atom`'s correct value by solving, not by naively zipping
  /// `param_atoms` positionally against the scrutinee's own top-level
  /// type args — see `match_case_field_types`'s own doc comment for why
  /// that naive approach is wrong for a genuine GADT constructor, where a
  /// constructor's own params and the inductive's own declared params
  /// aren't the same list in the same order).
  pub return_index_expr: CoreTerm,
}

/// Every known struct-like inductive's (or class's, see `StructKind`)
/// field names and (already-elaborated) declared types, in constructor-
/// parameter order, keyed by the inductive's OWN atom
/// (`global_atom(ind.name().clone())` — the atom a `Point`-typed
/// `expected` type carries, NOT the `Point.mk` constructor's atom) —
/// alongside every ordinary inductive's own per-constructor field types
/// (`constructors`, keyed by `(inductive_atom, constructor_name)`), a
/// second table bundled onto the SAME struct (rather than threaded as a
/// separate parameter) purely so every one of `infer`/`check`/
/// `desugar_struct_literals`'s existing recursive call sites — already
/// passing `structs` straight through — don't need touching just to reach
/// this new information too. Lets `check`'s `Lit(StructLit)` arm resolve a
/// struct literal's fields the same way the real checker does — by
/// reading the struct name off the *expected* type, then looking up its
/// constructor's params — without `core_check.rs` needing any module/
/// `Scope` access of its own: callers (`core_check_module`, which already
/// builds an equivalent per-constructor table for `register_inductive`)
/// build and pass this in explicitly, the same explicit-parameter pattern
/// `ModuleCheckEnv` and `LowerConfig` already use elsewhere in this
/// redesign.
#[derive(Debug, Clone, Default)]
pub struct StructFields {
  pub structs: Map<Atom, StructInfo>,
  pub constructors: Map<(Atom, Identifier), ConstructorInfo>,
  /// Every inductive atom that owns at least one registered constructor.
  /// `constructors` is keyed by `(inductive, name)` and cannot answer "does
  /// this inductive own ANY constructor?" without a full scan, which a
  /// per-`Match` validation must not do. A `match` case is checked for
  /// membership only when its scrutinee's inductive is in here, so an
  /// inductive whose constructors this checker never registered (a type it
  /// lacks metadata for) is never rejected on a false negative.
  pub inductives_with_ctors: Set<Atom>,
  /// Every ORDINARY (non-Class) inductive's own bare-name atom
  /// (`List`/`Option`, as opposed to their constructors' own atoms) mapped
  /// back to its `ModulePath` — deliberately kept SEPARATE from
  /// `known_globals`/`compute_unqualified_aliases`'s own forward-name
  /// table, rather than inserted there directly: an ordinary inductive's
  /// bare name is never itself a VALUE a program references by that name
  /// (only its constructors are), so registering it as a `known_globals`
  /// entry would make it eligible for `open`-based unqualified aliasing
  /// alongside every OTHER known global — surprisingly, this can silently
  /// change which of two same-named-but-different globals wins an
  /// `open`-introduced short-form collision elsewhere in the same file
  /// (confirmed: doing this for `lang/json.mo`'s `Json` type flipped an
  /// unrelated `open Json`-introduced "ParseError" short-form collision
  /// against `lang/parser/core.mo`'s OWN unrelated `ParseError` type,
  /// breaking compilation). This table exists purely so
  /// `try_resolve_class_method`/`resolve_instance_dict_args`/
  /// `try_insert_dict_args` can turn a class param's resolved CONCRETE
  /// type atom (e.g. `Foldable T` unifying `T := Option`) back into a
  /// `ModulePath` to key `known_instances` with — checked as a fallback
  /// after `atom_paths` proper, never feeding into alias computation.
  pub inductive_paths: Map<Atom, GlobalRef>,
  /// A constructor's OWN atom (e.g. `circle`'s, not `Shape`'s) mapped back
  /// to `(inductive_atom, constructor_short_name)` — the reverse direction
  /// of `constructors`' own `(inductive_atom, name)` key. Added for named-
  /// call resolution (`plans/implementations/named-field-construction.md`):
  /// `try_desugar_named_call` only has the CALLEE's bare atom in hand (from
  /// `CoreTerm::Free(atom)`), and needs to find its way back to
  /// `constructors`' entry to recover field names/types. Populated
  /// alongside `constructors` itself in `register_inductive`; deliberately
  /// NOT populated for a class's dictionary "constructor" (see that
  /// function) — a class's dictionary shape is never a realistic named-call
  /// target.
  pub ctor_owner: Map<Atom, (Atom, Identifier)>,
  /// An ordinary `def`'s own atom mapped to its declared parameter names,
  /// in order, each paired with its default value (if any — only ever
  /// `Some` once `plans/implementations/named-field-construction.md`'s own
  /// Phase 3 def-param brace-declaration convenience gives `core/` def
  /// params a working `:=` default mechanism; always `None` before that).
  /// Deliberately carries NO field type here (unlike `ConstructorInfo`):
  /// once a named call is reordered into an ordinary curried `App` chain
  /// (`try_desugar_named_call`'s def-target branch), each argument's type
  /// is re-derived for free by the very same `expect_pi`/`open_with`
  /// machinery `infer`'s ordinary `App` arm already uses on every other
  /// call — correctly threading a dependent Pi chain, which a flat,
  /// pre-lowered copy of each param's type here could not do without
  /// re-deriving that same de-Bruijn-opening logic a second time. Only the
  /// NAMES (to match against a call's field names) and the DEFAULTS (to
  /// fill an uncovered param, which is a genuine VALUE, not something the
  /// re-check can recover on its own) are needed here.
  pub def_params: Map<Atom, Vec<(Identifier, Option<CoreTerm>)>>,
}

impl StructFields {
  pub fn new() -> Self {
    Self::default()
  }
}

/// Whether `atom` names a `class` (as opposed to an ordinary struct-like
/// inductive) — used to recognize a dictionary parameter's type (`BOrd
/// A`, `App(Free(class_atom), _)`) from just its head atom, everywhere
/// `structs` is already available (`instantiate_foralls`'s dict-Pi
/// auto-skip, `try_insert_dict_args`, the `Lam`-arm dictionary-detection
/// in `desugar_struct_literals`).
pub fn is_class_atom(structs: &StructFields, atom: Atom) -> bool {
  structs
    .structs
    .get(&atom)
    .is_some_and(|info| info.kind == StructKind::Class)
}

/// The inductive `Atom` a `Match`/`if` node's scrutinee resolves to, given
/// the scrutinee's own (already-known) type — the same
/// `instantiate_foralls` + `head_atom_of` pair `match_case_field_types`
/// uses internally, factored out so callers can capture it once per
/// `Match` node (Phase 0 of
/// `plans/implementations/core-term-closure-evaluator.md`) instead of
/// only implicitly, per-case, inside that function. Returns `None` under
/// the same conditions `match_case_field_types` would fall back to `Hole`
/// typing for.
pub(crate) fn resolve_match_inductive_atom(
  mctx: &mut MetaContext,
  structs: &StructFields,
  scrutinee_ty: &CoreTerm,
) -> Option<Atom> {
  let forced = instantiate_foralls(mctx, structs, scrutinee_ty);
  let forced = reduce_type_alias(mctx, structs, &forced, ALIAS_REDUCTION_FUEL);
  head_atom_of(mctx, &forced)
}

/// How many `def` aliases deep a type position is unfolded before giving up.
/// A consumer chain is at most two or three (`Command` -> `trunk::Command`);
/// the bound exists to make a self-referential alias terminate, and is not a
/// real nesting limit.
const ALIAS_REDUCTION_FUEL: u32 = 8;

/// A `match` whose cases name NO single inductive's constructors is an error;
/// one whose cases COHERE to a different inductive than the scrutinee's is not.
///
/// This is the reference compiler's actual rule, and it took two wrong versions
/// to find. `lang/src/typecheck/infer.mo`'s `find_inductive_for_cases` uses
/// `validate_cases_against_inductive` to CHOOSE which inductive a match belongs
/// to, not to reject one: on a mismatch it falls through to a constructor-name
/// scan, and only when every path fails does `validate_match_constructors`
/// report `constructor not found in inductive`. Measured against `monad`:
///
///   match xs { Option.none => .., Option.some _ => .. }   xs : List String
///     -> ACCEPTED: every case is Option's, so the cases cohere
///   match x { BB.bb1 => .., AA.aa1 => .. }                x : AA
///     -> rejected: the cases cohere to no single inductive
///   match x { AA.aa1 => .., nosuchctor => .. }            x : AA
///     -> rejected, same reason
///
/// An earlier version tested each case against the SCRUTINEE's inductive and
/// rejected the first line, which `monad` accepts -- a false positive in the
/// host, the wrong direction for a bootstrap checker.
///
/// An INCOHERENT match is the shape the reference rejects and this host used to
/// accept silently: `match_case_field_types` returns `None` for an
/// unregistered `(inductive, name)` pair, so with no inductive owning every
/// case nothing was resolved and the binders were typed `Hole`. Rejecting the
/// shape is the fix; it can only reject what `monad` also rejects, so it is a
/// verdict-parity change, not a new restriction.
///
/// One precision gap is retained deliberately. When the cases cohere to a
/// DIFFERENT inductive, this function only validates them; the field-type
/// lookup still goes through `match_case_field_types`, which keys on the
/// scrutinee's type and therefore still yields `Hole` binders for such a case.
/// Resolving them would mean re-keying that lookup onto the cohering
/// inductive's own declared types, which no compiler-source program needs (a
/// cross-inductive match is a mistake, not a pattern anyone writes on purpose)
/// and whose GADT handling is not obviously right for a carrier the scrutinee
/// never had. `Hole` unifies with anything, so an accepted cross-inductive
/// match stays as permissive here as it was before this check existed.
///
/// A WILDCARD is exempt and proves nothing either way: `_` is not a constructor
/// name (the parser reads it as an ordinary identifier, and `lower_match` in
/// `lower_core_ir.rs` keys the default arm on `"_"`), so it is compatible with
/// any inductive. Testing it against the constructor set rejected every
/// wildcard match in the prelude.
///
/// Gated on a registered constructor for the scrutinee's inductive: with no
/// metadata there is no basis to judge.
pub(crate) fn validate_match_cases(
  structs: &StructFields,
  ind_atom: Atom,
  cases: &[CoreMatchCase],
) -> Result<(), InferError> {
  if !structs.inductives_with_ctors.contains(&ind_atom) {
    return Ok(());
  }
  // Every name still to be satisfied. A field-pattern case is named later by
  // `resolve_field_pattern_case`, and a wildcard is compatible with anything.
  let mut pending: Vec<Identifier> = Vec::new();
  for case in cases {
    if case.field_pattern.is_some() || case.name.as_str().is_empty() {
      continue;
    }
    if case.name.as_str() == "_" {
      continue;
    }
    pending.push(case.name.clone());
  }
  if pending.is_empty() {
    return Ok(());
  }
  // An inductive whose constructors cover EVERY pending name: the scrutinee's
  // own first, then the rest (so cohesion to a different inductive is
  // accepted, which is what the reference does). Cohesion to none is the error.
  let covers = |candidate: Atom| {
    pending.iter().all(|name| {
      structs
        .constructors
        .contains_key(&(candidate, name.clone()))
    })
  };
  if covers(ind_atom) {
    return Ok(());
  }
  let mut others: Vec<Atom> = structs
    .inductives_with_ctors
    .iter()
    .copied()
    .filter(|a| *a != ind_atom)
    .collect();
  others.sort_unstable();
  if others.into_iter().any(covers) {
    return Ok(());
  }
  // No inductive owns all of these names: name the first as the offender.
  Err(InferError::MatchUnknownConstructor {
    inductive: ind_atom,
    name: pending.swap_remove(0),
  })
}

/// See through a `def` TYPE ALIAS in a type position: unfold an applied or
/// bare `Free(atom)` whose `def_bodies` entry is a `Lam` chain (or a plain
/// body) until the head names something `structs` has constructors for, or
/// nothing more can be unfolded. Returns the term unchanged when there is no
/// alias to unfold.
///
/// A consumer writing
///
/// ```text
/// pub def Command (E : Type) (Msg : Type) : Type := trunk::Command E Msg X
/// ```
///
/// spells every scrutinee type as `Command E Msg`, so `head_atom_of` sees the
/// ALIAS atom, not the inductive's. `structs.constructors` has no entry for
/// an alias, so every `match` on such a value fell back to `Hole`-typed field
/// binders -- and a `match` nested on one of those binders
/// (`Command.extension p => match p { ... }`) then never resolved its OWN
/// scrutinee type. That def was captured with no match resolution, skipped at
/// lowering (`UnresolvedMatch`), and failed at eval with `unresolved global`.
///
/// Deliberately narrow: it fires only for an atom `def_bodies` knows (a
/// registered, possibly foreign type alias -- see
/// `register_foreign_type_aliases`) and only when the supplied application
/// matches the alias's `Lam` arity. An ordinary `def` returning a non-type is
/// never in `def_bodies` at all (`body_should_be_unfoldable`), so this cannot
/// unfold a value-level function.
pub(crate) fn reduce_type_alias(
  mctx: &mut MetaContext,
  structs: &StructFields,
  term: &CoreTerm,
  fuel: u32,
) -> CoreTerm {
  if fuel == 0 {
    return term.clone();
  }
  // A type `structs` already knows (an inductive or a class) is the stopping
  // condition, and it is checked FIRST so a registered type always wins over
  // an alias whose name it happens to share.
  if head_atom_of(mctx, term).is_some_and(|a| structs.structs.contains_key(&a)) {
    return term.clone();
  }
  let mut args: Vec<CoreTerm> = Vec::new();
  let mut head = term.clone().into_stripped_ctx();
  loop {
    match head {
      CoreTerm::App { fun, arg } => {
        args.push(*arg);
        head = fun.into_stripped_ctx();
      }
      other => {
        head = other;
        break;
      }
    }
  }
  args.reverse();
  let CoreTerm::Free(atom) = head else {
    return term.clone();
  };
  let Some(body) = mctx.def_body(atom).cloned() else {
    return term.clone();
  };
  let mut reduced = body;
  for arg in &args {
    match reduced.clone().into_stripped_ctx() {
      CoreTerm::Lam { body: inner, .. } => reduced = open_with(&inner, arg),
      // More arguments than the alias takes -- not an alias application.
      _ => return term.clone(),
    }
  }
  reduce_type_alias(mctx, structs, &reduced, fuel - 1)
}

/// E2: the real field types for `case_name`'s pattern variables, given the
/// scrutinee's own (already-known) type — substituting the constructor's
/// declared param atoms with the scrutinee's own concrete type arguments
/// (`List I64`'s `cons` fields, declared over `List`'s own "A", become
/// `I64`-typed once substituted) via `close`+`open_with` (turn each
/// `Free(param_atom)` into a `Bound`, then immediately re-open it with the
/// concrete argument — the standard locally-nameless substitution
/// composition). Returns `None` (falling back to the caller's own `Hole`
/// typing, unchanged) whenever the scrutinee's type isn't a registered,
/// ordinary inductive, `case_name` isn't one of its constructors, or its
/// declared arity doesn't match the number of concrete type arguments the
/// scrutinee's own type actually carries (a genuinely malformed program,
/// or a shape this narrow lookup doesn't cover).
fn match_case_field_types(
  mctx: &mut MetaContext,
  structs: &StructFields,
  scrutinee_ty: &CoreTerm,
  case_name: &Identifier,
) -> Option<Vec<CoreTerm>> {
  // A scrutinee that's itself a still-generic instance's own dictionary
  // value (`project_dict_field` on `instance {A:Type} Append (List A)`,
  // as opposed to a fully concrete/ground instance like `FromListLiteral
  // List`) has a `Forall`-wrapped type (`Forall(A, App(Append, App(List,
  // A)))`) — `head_atom_of` only ever sees `Free`/`App`, so without
  // instantiating any leading `Forall`s (with fresh metas, same as every
  // other auto-instantiation site in this checker) first, it always
  // returns `None` here, silently falling back to `Hole` field types for
  // EVERY field and losing the concrete type entirely the moment a
  // generic instance's own field value (not just a class's own method)
  // gets `infer`red as part of some OUTER expression (e.g. `xs ++ ys`
  // used as an argument to `BEq.beq`, needing the concatenation's own
  // concrete `List I64` result type to pin down `BEq`'s class param).
  let forced = instantiate_foralls(mctx, structs, scrutinee_ty);
  // The scrutinee's type may be spelled through a consumer's `def` alias
  // (`Command E Msg`); the constructors live on the alias's target.
  let forced = reduce_type_alias(mctx, structs, &forced, ALIAS_REDUCTION_FUEL);
  let inductive_atom = head_atom_of(mctx, &forced)?;
  let info = structs
    .constructors
    .get(&(inductive_atom, case_name.clone()))?;
  // Solve each of the constructor's own param_atoms by unifying its
  // declared RETURN type (`return_index_expr`, still expressed over
  // those atoms, with fresh metas standing in for each) against the
  // scrutinee's own concrete type — correct even for a genuine GADT
  // constructor, where the constructor's own params and the scrutinee's
  // own top-level type args aren't the same list in the same order/count
  // (see `ConstructorInfo::return_index_expr`'s doc comment). Replaces
  // the previous naive "zip param_atoms positionally against the
  // scrutinee's own spine args" approach, which was wrong for exactly
  // that case — a real, previously-uncaught bug: `Vec.cons`'s own `tail`
  // field got the WRONG refined type, since `Vec.cons`'s own params
  // (`[A, len]`) and `Vec`'s declared params (`[A]`) aren't the same
  // list, so the naive zip substituted the scrutinee's length INDEX for
  // `A` and vice versa.
  let mut return_expr = info.return_index_expr.clone();
  let metas: Vec<MetaId> = info
    .param_atoms
    .iter()
    .map(|&param_atom| {
      let meta = mctx.fresh_meta(CoreTerm::Hole);
      return_expr = open_with(&close(&return_expr, param_atom), &CoreTerm::Meta(meta));
      meta
    })
    .collect();
  // A genuine GADT mismatch (an arm this scrutinee's own type can never
  // actually take) fails to unify here — treated the same permissive way
  // an arg-count mismatch was treated before (fall back to the caller's
  // own `Hole` typing) rather than a hard error, since deciding a case is
  // PROVABLY impossible is a separate, harder problem this function was
  // never responsible for.
  unify(mctx, &return_expr, &forced).ok()?;
  Some(
    info
      .fields
      .iter()
      .map(|field_ty| {
        let mut substituted = field_ty.clone();
        for (&param_atom, &meta) in info.param_atoms.iter().zip(metas.iter()) {
          substituted = open_with(&close(&substituted, param_atom), &CoreTerm::Meta(meta));
        }
        zonk(mctx, &substituted)
      })
      .collect(),
  )
}

/// Beta/delta/iota normalization for ONE narrow job: reducing a match arm's
/// refined expected type (`Sigma.snd`'s `B (Sigma.fst p)` must become `B a`
/// once the arm refines `p := Sigma.dpair a b`). Deliberately NOT wired into
/// `unify` — the Rust host has no general reducer, and widening this would
/// change every conversion check in the bootstrap compiler. Fuel-bounded;
/// on exhaustion the term is returned stuck, never an error.
///
/// Delta looks in `MetaContext::def_bodies`, which holds bodies declared
/// earlier in the SAME module (`Sigma.fst` precedes `Sigma.snd` in
/// `init/src/prelude.mo` — the only consumer today).
fn whnf_core(mctx: &MetaContext, structs: &StructFields, term: &CoreTerm, fuel: u32) -> CoreTerm {
  let term = term.strip_ctx();
  if fuel == 0 {
    return term.clone();
  }
  match term {
    CoreTerm::App { fun, arg } => {
      let reduced_fun = whnf_core(mctx, structs, fun, fuel - 1);
      match reduced_fun.strip_ctx() {
        CoreTerm::Lam { body, .. } => whnf_core(mctx, structs, &open_with(body, arg), fuel - 1),
        _ => {
          let reduced_arg = whnf_core(mctx, structs, arg, fuel - 1);
          CoreTerm::App {
            fun: Box::new(reduced_fun),
            arg: Box::new(reduced_arg),
          }
        }
      }
    }
    CoreTerm::Free(atom) => match mctx.def_body(*atom) {
      Some(body) => whnf_core(mctx, structs, body, fuel - 1),
      None => term.clone(),
    },
    CoreTerm::Lit(CoreLit::Match { scrutinee, cases }) => {
      let reduced_scrutinee = whnf_core(mctx, structs, scrutinee, fuel - 1);
      match reduced_scrutinee.strip_ctx() {
        CoreTerm::Con(con) => match cases.iter().find(|c| c.name == con.name) {
          Some(case) => {
            let body = substitute_con_args(&case.value, &con.args);
            whnf_core(mctx, structs, &body, fuel - 1)
          }
          None => CoreTerm::Lit(CoreLit::Match {
            scrutinee: Box::new(reduced_scrutinee),
            cases: cases.clone(),
          }),
        },
        _ => CoreTerm::Lit(CoreLit::Match {
          scrutinee: Box::new(reduced_scrutinee),
          cases: cases.clone(),
        }),
      }
    }
    _ => term.clone(),
  }
}

/// Bind a match case's pattern variables to a constructor application's
/// actual arguments. `open_n` opens `n` binders at once and returns the
/// opened atoms INNERMOST-FIRST; `Con.args` is in DECLARED (outermost-first)
/// order, so pair the lists by reversing one of them.
fn substitute_con_args(case_body: &CoreTerm, args: &[Option<CoreTerm>]) -> CoreTerm {
  let (atoms, opened) = open_n(case_body, 0, args.len() as u32);
  let mut out = opened;
  for (innermost, atom) in atoms.iter().enumerate() {
    let declared = args.len() - 1 - innermost;
    if let Some(Some(arg)) = args.get(declared) {
      out = open_with(&close(&out, *atom), arg);
    }
  }
  out
}

/// Whether a checked def body is worth remembering for `whnf_core`'s delta
/// step: a lambda chain ending in a `match`. Storing EVERY body would
/// retain a whole module's terms in `MetaContext`; the refinement only ever
/// unfolds projection/eliminator defs (`Sigma.fst`, `Nat.add`, ...), so the
/// narrow shape test also bounds the memory the table adds.
pub(crate) fn body_is_reducible_eliminator(body: &CoreTerm) -> bool {
  match body.strip_ctx() {
    CoreTerm::Lam { body, .. } => body_is_reducible_eliminator(body),
    CoreTerm::Lit(CoreLit::Match { .. }) => true,
    _ => false,
  }
}

/// Is this DECLARED TYPE a type-level one — the signature of a `def` alias
/// (`def Alias (E : Type) (M : Type) : Type := ...`)?
///
/// The test has to be the declared type, never the body's shape. Every
/// ordinary function's body is a `Lam` chain too, and registering one lets
/// `unify` unfold a call into its body, which rewrites the wrong question
/// (`type mismatch: `forall (A : Type1), (Option A)` vs. `(Option _)``,
/// measured on `motes/http/src/body.mo`).
///
/// A surface `: Type` lowers to `Free(atom)` for the "Type" keyword rather
/// than a raw `Sort { level: 1 }`, so both spellings count — mirroring
/// `core_unify::known_sort_keyword_level`, which recognizes the same three
/// keyword atoms on the value side.
pub(crate) fn declared_type_is_a_sort(declared: &CoreTerm, atoms: &AtomTable) -> bool {
  let mut cur = declared.strip_ctx();
  loop {
    match cur {
      CoreTerm::Forall { body, .. } => cur = body.strip_ctx(),
      CoreTerm::Pi { ret, .. } => cur = ret.strip_ctx(),
      _ => break,
    }
  }
  match cur {
    CoreTerm::Sort { .. } => true,
    CoreTerm::Free(atom) => matches!(
      atoms
        .path_of(*atom)
        .and_then(|p| p.to_flat_name_path().as_str().map(str::to_owned))
        .as_deref(),
      Some("Type" | "Prop" | "Pred")
    ),
    _ => false,
  }
}

/// Should this def's body be remembered in `MetaContext::def_bodies`, so a
/// delta step can unfold the atom? True for the two shapes `unify`/`whnf_core`
/// are asked to reduce: an ELIMINATOR (a `Lam` chain ending in a `match`) and
/// a TYPE ALIAS (`declared_type_is_a_sort`).
///
/// What stays out is a plain value (`def answer : I64 := 42`) and an ordinary
/// function (`def f (x : I64) : I64 := x + 1`) — unfolding those is not a
/// type-level step.
pub(crate) fn body_should_be_unfoldable(
  body: &CoreTerm,
  declared: &CoreTerm,
  atoms: &AtomTable,
) -> bool {
  body_is_reducible_eliminator(body) || declared_type_is_a_sort(declared, atoms)
}

/// Refine a match arm's EXPECTED type with the constructor the arm binds:
/// `match p { Sigma.dpair a b => ... }` seen against `B (Sigma.fst p)` must
/// check the body against `B (Sigma.fst (Sigma.dpair a b))`, then normalize
/// that to `B a`. Returns `None` when the scrutinee is not a plain local, or
/// the case does not resolve to a registered constructor — callers then use
/// the unrefined expected type exactly as before.
fn refine_match_expected(
  mctx: &mut MetaContext,
  structs: &StructFields,
  scrutinee: &CoreTerm,
  scrutinee_ty: &CoreTerm,
  case_name: &Identifier,
  binders: &[Atom],
  expected: &CoreTerm,
) -> Option<CoreTerm> {
  let ind_atom = resolve_match_inductive_atom(mctx, structs, scrutinee_ty)?;
  structs.constructors.get(&(ind_atom, case_name.clone()))?;
  let ind_path = structs.inductive_paths.get(&ind_atom)?.clone();
  let scrutinee_atom = match scrutinee.strip_ctx() {
    CoreTerm::Free(atom) => *atom,
    _ => return None,
  };
  let con = CoreTerm::Con(CoreConstructor {
    name: case_name.clone(),
    typ_name: ind_path,
    num_args: binders.len(),
    args: binders
      .iter()
      .map(|atom| Some(CoreTerm::Free(*atom)))
      .collect(),
  });
  let refined = open_with(&close(expected.strip_ctx(), scrutinee_atom), &con);
  Some(whnf_core(mctx, structs, &refined, 1000))
}

/// The atoms a constructor's own field telescope binds, in field order
/// — the ones `match_case_field_types`' returned types still mention for
/// earlier fields. Looked up the same way that function does.
fn constructor_field_atoms(
  mctx: &mut MetaContext,
  structs: &StructFields,
  scrutinee_ty: &CoreTerm,
  case_name: &Identifier,
) -> Option<Vec<Atom>> {
  let forced = instantiate_foralls(mctx, structs, scrutinee_ty);
  let inductive_atom = head_atom_of(mctx, &forced)?;
  Some(
    structs
      .constructors
      .get(&(inductive_atom, case_name.clone()))?
      .field_atoms
      .clone(),
  )
}

/// Point each field type's references to earlier fields at the match
/// arm's OWN pattern binders.
///
/// A constructor's parameter list is a dependent telescope, so
/// `Dep.mk (t : Type) (v : t)` gives `v` the declared type `t` — where
/// `t` is the atom the telescope bound, which no arm can name. Left
/// alone it prints as `<unknown>` and unifies with nothing, so even a
/// correct `match d { Dep.mk t v => Dep.mk t v }` was rejected.
///
/// `binders` is in DECLARED field order (the arm's own atom list runs
/// innermost-first, so callers reverse it). Substituting every field
/// atom rather than only the earlier ones is harmless: field `k`'s type
/// can only mention fields before it.
fn substitute_field_binders(
  field_tys: Vec<CoreTerm>,
  field_atoms: &[Atom],
  binders: &[Atom],
) -> Vec<CoreTerm> {
  field_tys
    .into_iter()
    .map(|ty| {
      let mut out = ty;
      for (j, &field_atom) in field_atoms.iter().enumerate() {
        if let Some(&binder) = binders.get(j) {
          out = open_with(&close(&out, field_atom), &CoreTerm::Free(binder));
        }
      }
      out
    })
    .collect()
}

/// Resolved shape of a field-pattern match case (`plans/implementations/
/// struct-field-destructuring.md`), computed once per case and reused by
/// both `infer`/`check` (read-only — just need each WRITTEN-order
/// pattern binder's real field TYPE, to type-check the case body
/// correctly) and `desugar_struct_literals` (which additionally rebuilds
/// the case itself onto declared order, via `core_term::permute_binders`
/// — see that function's own doc comment for why the body's binder order
/// needs retargeting at all, not just its types).
struct ResolvedFieldPattern {
  /// The real constructor name — for a bare (`{ .. }`) case this is NEVER
  /// `case.name` (the parser's `id("")` placeholder): `lower_core_ir.rs`'s
  /// tag dispatch and `MetaContext::record_match_resolution`'s own name
  /// list both need the real name to route/find this case correctly.
  resolved_name: Identifier,
  /// Declared-order field names, parallel to `declared_field_tys`.
  declared_field_names: Vec<Identifier>,
  /// Declared-order field types, already substituted for the scrutinee's
  /// own concrete type args (same shape `match_case_field_types` itself
  /// returns) — `None` under the same rare condition that function
  /// returns `None` for (the inductive's own type-param arity doesn't
  /// match what's on hand); callers fall back to `Hole` per field, same
  /// as the pre-existing positional-case path already does.
  declared_field_tys: Option<Vec<CoreTerm>>,
  /// `written_to_declared[w]` = the declared-order position that WRITTEN
  /// pattern position `w` (`case.field_pattern.unwrap().fields[w]`) fills.
  written_to_declared: Vec<usize>,
}

/// Resolve `case` (`case.field_pattern` must be `Some`) against
/// `scrutinee_ty`: pick the target constructor (the scrutinee's sole
/// constructor for a bare pattern, `case.name` directly for a named one),
/// require every one of its params to be named, and match the pattern's
/// written fields against the constructor's declared ones — unknown
/// field, duplicate field, and (without a trailing `..`) uncovered field
/// are all real errors here, not soft failures, matching every other
/// `InferError` this checker already raises for a malformed program.
fn resolve_field_pattern_case(
  mctx: &mut MetaContext,
  structs: &StructFields,
  scrutinee_ty: &CoreTerm,
  case: &CoreMatchCase,
) -> Result<ResolvedFieldPattern, InferError> {
  let fp = case
    .field_pattern
    .as_ref()
    .expect("resolve_field_pattern_case: caller must check field_pattern.is_some() first");
  let forced = instantiate_foralls(mctx, structs, scrutinee_ty);
  let forced = reduce_type_alias(mctx, structs, &forced, ALIAS_REDUCTION_FUEL);
  let inductive_atom =
    head_atom_of(mctx, &forced).ok_or(InferError::FieldPatternUnresolvedScrutinee)?;
  let (resolved_name, info): (Identifier, &ConstructorInfo) = if case.name.as_str().is_empty() {
    let mut candidates = structs
      .constructors
      .iter()
      .filter(|((atom, _), _)| *atom == inductive_atom);
    let first = candidates.next();
    let second = candidates.next();
    match (first, second) {
      (Some(((_, name), info)), None) => (name.clone(), info),
      _ => {
        let mut names: Vec<Identifier> = structs
          .constructors
          .iter()
          .filter(|((atom, _), _)| *atom == inductive_atom)
          .map(|((_, name), _)| name.clone())
          .collect();
        names.sort();
        return Err(InferError::FieldPatternAmbiguousConstructor {
          inductive: inductive_atom,
          candidates: names,
        });
      }
    }
  } else {
    let info = structs
      .constructors
      .get(&(inductive_atom, case.name.clone()))
      .ok_or_else(|| InferError::FieldPatternUnknownConstructor {
        inductive: inductive_atom,
        name: case.name.clone(),
      })?;
    (case.name.clone(), info)
  };
  if info.field_names.iter().any(|n| n.as_str().is_empty()) {
    return Err(InferError::FieldPatternConstructorNotAllNamed {
      constructor: resolved_name,
    });
  }
  let arity = info.field_names.len();
  let mut written_to_declared: Vec<usize> = Vec::with_capacity(fp.fields.len());
  let mut covered = vec![false; arity];
  for (field_name, _binder) in &fp.fields {
    let d = info
      .field_names
      .iter()
      .position(|n| n == field_name)
      .ok_or_else(|| InferError::FieldPatternUnknownField {
        constructor: resolved_name.clone(),
        field: field_name.clone(),
      })?;
    if covered[d] {
      return Err(InferError::FieldPatternDuplicateField {
        constructor: resolved_name.clone(),
        field: field_name.clone(),
      });
    }
    covered[d] = true;
    written_to_declared.push(d);
  }
  if !fp.rest {
    let missing: Vec<Identifier> = info
      .field_names
      .iter()
      .zip(covered.iter())
      .filter(|(_, c)| !**c)
      .map(|(n, _)| n.clone())
      .collect();
    if !missing.is_empty() {
      return Err(InferError::FieldPatternMissingFields {
        constructor: resolved_name,
        fields: missing,
      });
    }
  }
  let declared_field_tys = match_case_field_types(mctx, structs, scrutinee_ty, &resolved_name);
  Ok(ResolvedFieldPattern {
    resolved_name,
    declared_field_names: info.field_names.clone(),
    declared_field_tys,
    written_to_declared,
  })
}

/// What a class method's own atom needs, to resolve a call site to a
/// concrete instance: which class it belongs to, the (single, for now —
/// see `desugar_struct_literals`'s class-method arm) class-level type
/// parameter's name (so the right `Forall` layer of the method's own
/// already-elaborated signature can be identified when instantiating it
/// with metas), and the method's own bare name (the last segment used to
/// build a concrete instance's mangled method path,
/// `instance.name().extend(method_name)` — the same convention
/// `term/module.rs`'s `resolve_class_method_instance`/`eval.rs`'s own
/// runtime dispatch already use).
#[derive(Debug, Clone)]
pub struct ClassMethodInfo {
  pub class_path: GlobalRef,
  pub class_param_name: Identifier,
  /// ALL the class's param names, in declaration order (`class HMul A B
  /// C`'s `[A, B, C]`) — `try_resolve_class_method` zips these with the
  /// chosen instance's declared type arguments to unify each with the
  /// call's own metas. `class_param_name` above stays the single first
  /// param (the dispatch key); this is the full positional list.
  pub class_param_names: Vec<Identifier>,
  pub method_name: Identifier,
  /// The class param's own declared default (`class FromListLiteral (L :
  /// Type -> Type := List) {...}`'s `List`), if any — used by
  /// `try_resolve_class_method` as a last-resort fallback when the class
  /// param is still a bare, unresolved meta after checking every spine
  /// arg (e.g. `[1, 2, 3]`, desugared to `FromListLiteral.cons`/`.empty`,
  /// checked with no surrounding annotation to pin `L` down to a concrete
  /// type any other way).
  pub default_type: Option<GlobalRef>,
}

/// Every class method's atom, keyed the same way `register_inductive`
/// mints it (`global_atom(class_path.extend(method_name))`) — built once
/// per file from every loaded module's classes plus the file's own (see
/// `core_check_module::collect_known_class_methods`).
pub type KnownClassMethods = Map<Atom, ClassMethodInfo>;

/// `(class_path, concrete_type_path) -> instance_name_prefix` — e.g.
/// `(Foldable, List) -> instance-Foldable-List`, from which a concrete
/// method's mangled path is `instance_name_prefix.extend(method_name)`.
/// An instance's own mangled name (`instance-BEq-List`), plus its OWN
/// `type_constraints` (`[BEq A]` in `instance [BEq A] BEq (List A) {...}`)
/// — an instance is a def which is a value instance of the class, so a
/// still-generic instance's dictionary methods need one leading argument
/// per instance-level constraint, resolved at each call site the same way
/// D3/D4 resolve an ordinary constrained def's own dictionary parameters
/// (see `try_resolve_class_method`'s use of this).
#[derive(Debug, Clone)]
pub struct KnownInstanceInfo {
  pub prefix: GlobalRef,
  /// The instance's declared type arguments, in declaration order
  /// (`instance HMul I64 I64 I64`'s `[I64, I64, I64]`), as raw source
  /// `Term`s. `try_resolve_class_method` unifies the PATH-HEADED ones
  /// with the call's own class-param metas when it selects this
  /// instance — the call's other params (`HMul`'s `B`/`C`) are never
  /// tied to the chosen instance by anything else, which is how a
  /// multi-param class call whose first argument is itself a
  /// not-yet-resolved class-method call used to abort with its class
  /// meta still bare (see
  /// `eval_core_program_left_nested_operator_chain_resolves_outer_class_call`).
  pub args: Vec<crate::term::Term>,
  /// Every constraint declared on the `instance` line, regardless of
  /// whether any given method actually needs a dictionary for it — kept
  /// around for callers that want the instance's own declared constraint
  /// set as a whole; `try_resolve_class_method` uses `method_constraints`
  /// below instead, not this.
  pub constraints: Vec<TypeConstraint>,
  /// Per-method subset of `constraints` — the ones that become the
  /// method's leading dict `Pi`s: every dictionary-carrying constraint
  /// (`core_check_module::class_carries_dictionary`) of a method with a
  /// real body, the same rule `elaborate_constrained_type` applies to a
  /// def. A body-less method takes none. Falls back to an empty
  /// `Vec` (via `Map::get`'s `None` -> caller-side default) for a method
  /// name that isn't in this map at all, matching "this method needs no
  /// dict args" rather than erroring.
  pub method_constraints: Map<Identifier, Vec<TypeConstraint>>,
  /// Each instance-level constraint's own variable mapped to the 0-based
  /// position it occupies in the instance's declared type argument's
  /// application spine — `instance [Monad M] Monad (TuiT M I I)` stores
  /// `M -> 0`, because at a call site resolving the concrete type
  /// `TuiT MockM Raw Raw` the `M` constraint's dictionary must be
  /// resolved for the spine's argument 0 (`MockM`), not the outermost
  /// one the counts-don't-line-up fallback would otherwise guess. Computed
  /// at registration from the instance's OWN declaration (where the
  /// constraint variable and the type argument's spelling share one
  /// scope, so name equality is reliable) — see
  /// `core_check_module::collect_known_instances`.
  pub constraint_positions: Map<Identifier, usize>,
  /// Each declared type argument's instance-variable name, when this is
  /// a SYMMETRIC BRIDGE: every argument a bare variable of the instance's
  /// own (`instance [Add A] HAdd A A A` stores `[A, A, A]`). Empty for
  /// every ordinary instance. A bridge has no concrete head to key on,
  /// so it is registered under `bridge_instance_key()` instead and
  /// consulted only when the direct `(class, head)` lookup misses — see
  /// `select_bridge_instance`.
  pub bridge_vars: Vec<Identifier>,
}

/// The `KnownInstances` type key a symmetric bridge
/// (`KnownInstanceInfo::bridge_vars`) is registered under. Not a
/// spelling any type can have, so it never collides with a real type
/// head or with a def's same-named type variable (the collision that
/// keeps other variable-headed instances out of the table).
pub fn bridge_instance_key() -> GlobalRef {
  GlobalRef::Local(NamePath::top("<symmetric bridge>"))
}

/// Built once per file from every loaded module's `instance` declarations
/// plus the file's own (see `core_check_module::collect_known_instances`).
/// Deliberately narrower than the real `InstanceKey`/`find_instance`
/// matching (`term/module.rs`): keyed on just the instance's *first* type
/// argument's own head path, not general structural unification — covers
/// ordinary single-param classes (`Foldable`, `BEq`, `Show`, ...)
/// instantiated at a plain named type (`List`, `String`, ...), not
/// multi-param classes or instances matched via nested/constrained type
/// shapes. A documented, narrower stepping stone toward real dictionary
/// passing, not a competing design — see this module's sibling
/// `desugar_struct_literals` doc comment and
/// `plans/implementations/dictionary-passing-instance-resolution.md`.
pub type KnownInstances = Map<(GlobalRef, GlobalRef), KnownInstanceInfo>;

#[derive(Debug, Clone, PartialEq)]
pub enum InferError {
  Unify(UnifyError),
  UnboundVariable(Atom),
  UnknownMeta(crate::core_term::MetaId),
  /// A raw `Bound` reached `infer`/`check` directly — every caller must
  /// open a binder before recursing into its body, so this indicates a
  /// bug in the checker itself, not a user-facing type error.
  UnexpectedBound(u32),
  /// `infer` was called on a `Hole` — a hole carries no information to
  /// infer a type *from*; it must be checked against a known expected
  /// type instead (`check` handles `Hole` directly, trivially).
  CannotInferHole,
  ExpectedFunctionType(CoreTerm),
  /// `infer` was asked for the type of a term that genuinely can't be
  /// inferred without module/global metadata this increment doesn't have
  /// wired in yet (a struct literal's declared type, or a native
  /// operation's signature) — a real limitation of this phase, not a bug;
  /// see `infer`'s `Lit`/`Ntv` handling. Needs the module/`Scope` system
  /// integration the plan's Phase 3/4 (real-file parity testing) already
  /// calls for.
  CannotInfer(CoreTerm),
  /// `plans/implementations/named-field-construction.md`'s named-call
  /// resolution (`try_desugar_named_call`) matched `field` against a
  /// literal field name that isn't among `target`'s own declared param
  /// names. Per that plan's Rules step 3: once a call's SHAPE resolves to
  /// a real constructor/def (i.e. this error fires at all), it's surfaced
  /// directly rather than falling back to the ordinary `App` error the
  /// caller would otherwise report.
  NamedCallUnknownField {
    target: Atom,
    field: Identifier,
  },
  /// Mirrors `NamedCallUnknownField`, for the opposite direction: a param
  /// `target` declares that the call's braces never covered and that has
  /// no default to fall back on.
  NamedCallMissingField {
    target: Atom,
    field: Identifier,
  },
  /// A bare (default-suffixed, hence retaggable) integer literal whose
  /// value exceeds the concrete numeric primitive it was checked
  /// against — `def a : U8 := 300`. The retag to the expected width is
  /// range-validated precisely so a literal can never become a silently
  /// masked, non-canonical payload (`int_fits_suffix`'s own invariant);
  /// this is that gate firing at the retag instead. `lit` is the
  /// original (location-carrying) literal term, for the diagnostic.
  LiteralOutOfRange {
    lit: CoreTerm,
    target: Identifier,
  },
  /// A bare negative integer literal checked against `Nat`, which has
  /// no negative values — `-3 : Nat`. Distinct from
  /// `LiteralOutOfRange` for the clearer message (the value is not
  /// "too large", it is negative).
  LiteralNegativeNat {
    lit: CoreTerm,
  },
  /// `plans/implementations/struct-field-destructuring.md`: a bare `{
  /// .. }` match-case/parameter pattern's scrutinee type doesn't resolve
  /// to a registered inductive at all (an ordinary type-error case would
  /// normally already have been caught elsewhere; this is the fallback
  /// when resolution genuinely can't identify ANY candidate).
  FieldPatternUnresolvedScrutinee,
  /// A bare `{ .. }` pattern's scrutinee inductive has zero or more than
  /// one constructor — `candidates` lists every constructor found (empty
  /// only if the inductive itself has none, which shouldn't happen for a
  /// well-formed registration).
  FieldPatternAmbiguousConstructor {
    inductive: Atom,
    candidates: Vec<Identifier>,
  },
  /// A named `ConsName { .. }` pattern's `ConsName` isn't a real
  /// constructor of the scrutinee's resolved inductive.
  FieldPatternUnknownConstructor {
    inductive: Atom,
    name: Identifier,
  },
  /// A `match` case names a constructor that isn't one of the scrutinee's
  /// resolved inductive's. The self-hosted checker rejects this
  /// (`validate_cases_against_inductive` in the type checker), so the host
  /// must too -- and for a stronger reason than parity: without it, a case
  /// naming a constructor of some OTHER inductive is silently accepted and
  /// typed with `Hole` field types, because `match_case_field_types`
  /// returns `None` when the `(inductive, name)` pair isn't registered.
  /// That is how a genuine type error (`match rest { Option.none => .. }`
  /// where `rest : List String`) passes this checker and then fails only
  /// under the self-hosted compiler.
  ///
  /// Deliberately NOT raised when the scrutinee's inductive is unknown
  /// (`resolve_match_inductive_atom` returned `None`), and not when that
  /// inductive has NO registered constructors at all: both are cases where
  /// this checker lacks the metadata, and inventing a rejection there would
  /// refuse programs the reference accepts.
  MatchUnknownConstructor {
    inductive: Atom,
    name: Identifier,
  },
  /// The resolved constructor has at least one anonymous (unnamed) param
  /// — `{ .. }` patterns require every param to be named; use the
  /// existing positional pattern instead.
  FieldPatternConstructorNotAllNamed {
    constructor: Identifier,
  },
  /// A `{ field, .. }` pattern named a field that isn't among the
  /// resolved constructor's declared params.
  FieldPatternUnknownField {
    constructor: Identifier,
    field: Identifier,
  },
  /// The same field name appeared more than once in one pattern.
  FieldPatternDuplicateField {
    constructor: Identifier,
    field: Identifier,
  },
  /// Without a trailing `..`, every declared field of the resolved
  /// constructor must be listed — `fields` names the ones that weren't.
  FieldPatternMissingFields {
    constructor: Identifier,
    fields: Vec<Identifier>,
  },
  /// A match on an `#[opaque]` type. Its single constructor is the
  /// unreferenceable inhabitation witness, and its values (I64, Ptr, Cell,
  /// ...) have a native representation with no constructor tag to dispatch
  /// on.
  OpaqueMatch(Atom),
  /// A source reference to an `#[opaque]` type's witness constructor.
  OpaqueConstructor(Identifier),
}

impl From<UnifyError> for InferError {
  fn from(e: UnifyError) -> Self {
    InferError::Unify(e)
  }
}

fn open_ctx(ctx: &TyCtx, atom: Atom, typ: CoreTerm) -> TyCtx {
  ctx.extend(atom, typ)
}

/// Instantiate every leading `Forall` of `typ` with a fresh metavariable
/// (`core_unify::instantiate`), stopping at the first non-`Forall` layer —
/// PLUS every leading dictionary `Pi` right after (a constrained def's
/// elaborated type is `Forall A . Pi(dict: BOrd A) . Pi(x: A) . ...`, see
/// `core_check_module.rs`'s `check_one_def_new`/D3 doc comment): a `Pi`
/// whose argument type's head atom is a known class (`is_class_atom`, not
/// an ordinary explicit parameter) is auto-instantiated with a fresh meta
/// too, exactly like a `Forall`. This is the auto-instantiation step at
/// every use of a polymorphic (or constrained) value — the direct
/// replacement for the old checker's `pi_of_forall_types_with_mult` merge
/// trick, now applied uniformly wherever a type needs to be "used" rather
/// than "checked against literally."
///
/// Doing this here means `check`/`infer`'s ordinary `App`/`expect_pi`
/// handling never has to know dictionaries exist at all — a call site
/// simply "sees" a def's constrained parameters vanish from its Pi-chain,
/// the same way it already never sees a `Forall`. Type-checking a call
/// this way alone is *not* enough on its own for the resulting term to
/// evaluate correctly though — the term itself still has no argument
/// applied at the dictionary's position; a separate pass
/// (`insert_dict_args`) rewrites the checked term afterward to actually
/// supply it, mirroring how `try_resolve_class_method`/
/// `desugar_struct_literals` already handle class-method call sites.
pub fn instantiate_foralls(
  mctx: &mut MetaContext,
  structs: &StructFields,
  typ: &CoreTerm,
) -> CoreTerm {
  let mut current = force(mctx, typ.clone()).into_stripped_ctx();
  loop {
    current = match current {
      CoreTerm::Forall {
        typ: inner_typ,
        body,
        ..
      } => {
        let instantiated = instantiate(mctx, &inner_typ, &body);
        force(mctx, instantiated).into_stripped_ctx()
      }
      CoreTerm::Pi { arg, ret, .. }
        if head_atom_of(mctx, &arg).is_some_and(|a| is_class_atom(structs, a)) =>
      {
        let m = mctx.fresh_meta(*arg);
        force(mctx, open_with(&ret, &CoreTerm::Meta(m))).into_stripped_ctx()
      }
      other => return other,
    };
  }
}

/// E7: applying an explicit argument to a term whose type is *entirely*
/// `Forall`-quantified (no `Pi` at all once every leading `Forall` is
/// peeled) — e.g. `Eq.refl : {A : Sort 1} -> {a : A} -> Eq A a a`, an
/// indexed constructor with only implicit params. `Eq.refl 1` isn't
/// ordinary function application (there's no `Pi` for `1` to fill) —
/// it's providing one of the implicit params EXPLICITLY, exactly as the
/// old checker's own `match_resolve_type`-based "the explicit argument
/// was absorbed by one of the Foralls" mechanism did (`eval/type.rs`'s
/// `type_check_with_env`'s `App` arm, `fun_vars.is_empty()` branch).
///
/// Only ever tried as a FALLBACK, after the ordinary `instantiate_foralls`
/// and `expect_pi` path already failed with `ExpectedFunctionType` — never
/// changes behavior for a normal `Pi`-typed application (the loop below
/// returns `None` the moment it hits a `Pi`, before absorbing anything).
///
/// Peels every leading `Forall` with a fresh meta (same as
/// `instantiate_foralls`, just tracking each one), then — since the
/// result isn't a `Pi` — tries each peeled meta, MOST-recently-peeled
/// first (the one "closest" to where a real argument position would be),
/// unifying `arg`'s own inferred type against that meta's declared type;
/// the first one that unifies gets bound directly to `arg` itself (not
/// just its type — `unify` handles solving a meta to an arbitrary term
/// uniformly). Returns the (now more-resolved) instantiated type with
/// that binding applied, or `None` if no peeled meta matches (a genuine
/// type error — the caller should surface the original `ExpectedFunctionType`).
fn try_absorb_into_forall(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  fun_ty: &CoreTerm,
  arg: &CoreTerm,
) -> Option<CoreTerm> {
  let mut current = force(mctx, fun_ty.clone()).into_stripped_ctx();
  let mut peeled: Vec<MetaId> = Vec::new();
  loop {
    current = match current {
      CoreTerm::Forall {
        typ: inner_typ,
        body,
        ..
      } => {
        let m = mctx.fresh_meta((*inner_typ).clone());
        peeled.push(m);
        force(mctx, open_with(&body, &CoreTerm::Meta(m))).into_stripped_ctx()
      }
      CoreTerm::Pi { .. } => return None,
      _ => break,
    };
  }
  if peeled.is_empty() {
    return None;
  }
  let arg_ty = infer(mctx, ctx, structs, arg).ok()?;
  for &m in peeled.iter().rev() {
    let declared = mctx.meta_type(m)?.clone();
    if unify(mctx, &arg_ty, &declared).is_ok() && unify(mctx, &CoreTerm::Meta(m), arg).is_ok() {
      return Some(current);
    }
  }
  None
}

/// Resolve `expected` (forcing through any solved metavariable chain) to a
/// `Pi` shape, synthesizing one via fresh metavariables and binding it if
/// `expected` is itself still an unresolved metavariable — needed to check
/// a lambda against a not-yet-known type (e.g. an unannotated `let`).
///
/// Known simplification: when synthesizing from a bare metavariable, the
/// return type is modeled as a *non-dependent* fresh meta (a meta that
/// cannot itself mention the bound parameter) — a fully general "unknown
/// dependent Pi" would need a higher-order metavariable (a meta standing
/// for a function of the bound variable), which is the Miller-pattern
/// extension point the plan explicitly defers, not implemented here.
fn expect_pi(
  mctx: &mut MetaContext,
  expected: &CoreTerm,
) -> Result<(CoreTerm, CoreTerm), InferError> {
  // `.into_stripped_ctx()`: this match's final arm is a wildcard
  // (`other => Err(InferError::ExpectedFunctionType(other))`), which the
  // compiler can't flag as missing a `Ctx` case — without stripping, a
  // `Ctx`-wrapped `Pi` would be spuriously reported as "not a function
  // type" instead of being recognized.
  match force(mctx, expected.clone()).into_stripped_ctx() {
    CoreTerm::Pi { arg, ret, .. } => Ok((*arg, *ret)),
    CoreTerm::Meta(m) => {
      let arg_meta = mctx.fresh_meta(CoreTerm::Sort { level: 1 });
      let ret_meta = mctx.fresh_meta(CoreTerm::Sort { level: 1 });
      let arg = CoreTerm::Meta(arg_meta);
      let ret = CoreTerm::Meta(ret_meta);
      let synthesized = CoreTerm::Pi {
        dbg: DebugName::Anonymous,
        arg: Box::new(arg.clone()),
        ret: Box::new(ret.clone()),
      };
      unify(mctx, &CoreTerm::Meta(m), &synthesized)?;
      Ok((arg, ret))
    }
    // A pattern-bound variable (`Lit::Match`'s "Known simplification":
    // its real per-field type isn't tracked, so it's typed `Hole`) being
    // *applied* as a function — there's no metavariable to bind here
    // (unlike the `Meta` case above), but `Hole` is already treated as
    // "unknown, accept anything" everywhere else in this checker (see
    // `check`'s own `Hole` short-circuits), so synthesizing a fresh,
    // unconstrained Pi shape — with nothing to unify it against — is the
    // same move, just without a meta on the left to bind.
    CoreTerm::Hole => {
      let arg_meta = mctx.fresh_meta(CoreTerm::Sort { level: 1 });
      let ret_meta = mctx.fresh_meta(CoreTerm::Sort { level: 1 });
      Ok((CoreTerm::Meta(arg_meta), CoreTerm::Meta(ret_meta)))
    }
    other => Err(InferError::ExpectedFunctionType(other)),
  }
}

/// The universe level of a term that is known to be a type, for the
/// `Pi`/`Forall` universe rule in `infer` below. A term that is not a sort
/// contributes `1` — the flat level those two arms answered before, so a
/// component outside the sort hierarchy keeps its old contribution.
fn sort_level_or_default(t: &CoreTerm) -> u64 {
  match t {
    CoreTerm::Sort { level } => *level,
    _ => 1,
  }
}

/// Infer `term`'s type from its own structure, with no ambient
/// expectation — used at the leaves/heads of an application spine
/// (`Free`/`Meta` occurrences, `App`'s function position, `Sort`,
/// `Forall`/`Pi` as type-formers, and `Lam` since our `CoreTerm::Lam`
/// always carries an explicit parameter type).
pub fn infer(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  term: &CoreTerm,
) -> Result<CoreTerm, InferError> {
  match term {
    // Transparent: strip the location wrapper and re-dispatch on the
    // real shape. `infer`'s own signature has no location to attribute
    // an error to yet (that's threaded in by callers via `Ctx`'s own
    // presence further up the term, not by `infer` itself), so this is a
    // pure pass-through for now.
    CoreTerm::Ctx { term, .. } => infer(mctx, ctx, structs, term),
    CoreTerm::Bound(i) => Err(InferError::UnexpectedBound(*i)),
    CoreTerm::Hole => Err(InferError::CannotInferHole),

    CoreTerm::Free(a) => ctx.get(a).cloned().ok_or(InferError::UnboundVariable(*a)),
    CoreTerm::Meta(m) => mctx
      .meta_type(*m)
      .cloned()
      .ok_or(InferError::UnknownMeta(*m)),

    // Universe rule kept deliberately simple (no stratified/predicative
    // universe hierarchy enforcement) — matches this codebase's existing
    // pervasive single-`Type`-sort usage; not the concern this redesign
    // is about, and out of scope to overhaul here.
    CoreTerm::Sort { level } => Ok(CoreTerm::Sort { level: level + 1 }),

    // Universe rule for the type-formers: the sort of `Forall typ body` is
    // the `max` of the sorts of `typ` and `body` — the standard rule, and a
    // deliberate exception to the "deliberately simple" note above, which
    // returned only `infer(body)`: with that in place `Forall (Sort 5) Bool`
    // infers `Sort 1`, silently discarding the domain's level. The rest of
    // the hierarchy is still unenforced (nothing here stratifies levels or
    // rejects Type-in-Type), so this corrects the one rule that was outright
    // wrong rather than being the overhaul that note puts out of scope.
    //
    // Returning a `Sort` rather than the body's inferred type also closes a
    // hole: the body is inferred under a freshly opened atom, so a body that
    // IS that variable inferred to `Free(atom)` and the old arm returned a
    // type mentioning an atom that escapes this call. A sort is always
    // closed.
    CoreTerm::Forall { typ, body, .. } => {
      let typ_sort = sort_level_or_default(&infer(mctx, ctx, structs, typ)?);
      let atom = Atom::fresh();
      let ctx2 = open_ctx(ctx, atom, (**typ).clone());
      let opened_body = open_with(body, &CoreTerm::Free(atom));
      let body_sort = sort_level_or_default(&infer(mctx, &ctx2, structs, &opened_body)?);
      Ok(CoreTerm::Sort {
        level: typ_sort.max(body_sort),
      })
    }
    CoreTerm::Pi { arg, ret, .. } => {
      let arg_sort = sort_level_or_default(&infer(mctx, ctx, structs, arg)?);
      let atom = Atom::fresh();
      let ctx2 = open_ctx(ctx, atom, (**arg).clone());
      let opened_ret = open_with(ret, &CoreTerm::Free(atom));
      let ret_sort = sort_level_or_default(&infer(mctx, &ctx2, structs, &opened_ret)?);
      Ok(CoreTerm::Sort {
        level: arg_sort.max(ret_sort),
      })
    }

    CoreTerm::Lam {
      dbg,
      param_typ,
      body,
    } => {
      let atom = Atom::fresh();
      let ctx2 = open_ctx(ctx, atom, (**param_typ).clone());
      let opened_body = open_with(body, &CoreTerm::Free(atom));
      let body_ty = infer(mctx, &ctx2, structs, &opened_body)?;
      let ret = close(&body_ty, atom);
      Ok(CoreTerm::Pi {
        dbg: dbg.clone(),
        arg: param_typ.clone(),
        ret: Box::new(ret),
      })
    }

    // `let x := value in body` desugars (see `term::lets`/`let_term`) to
    // `App(Lam{param_typ: <declared type, or Hole>, body}, value)`. When
    // unannotated, `param_typ` is `Hole` — a plain `infer` on the `Lam`
    // would trust that `Hole` as-is (nothing corrects it), and
    // `expect_pi` can't turn a `Hole` into a function type the way it can
    // a `Meta`, so applying it always failed with `ExpectedFunctionType`.
    // Handle this shape directly, the way a `let` should be inferred:
    // infer `value`'s own type and use *that* as the bound variable's
    // type when inferring `body`, rather than routing through
    // `expect_pi`/`unify` at all.
    // `.strip_ctx()` on both the function position and its param type: a
    // `Ctx`-wrapped `Lam`/`Hole` here would otherwise silently miss this
    // guard (falling through to the generic `App` arm below) and hit
    // `expect_pi`'s known `Hole`-can't-become-a-function-type failure
    // this arm exists specifically to avoid.
    CoreTerm::App { fun, arg } if matches!(fun.as_ref().strip_ctx(), CoreTerm::Lam { param_typ, .. } if matches!(param_typ.as_ref().strip_ctx(), CoreTerm::Hole)) =>
    {
      let CoreTerm::Lam { body, .. } = fun.as_ref().strip_ctx() else {
        unreachable!()
      };
      let arg_ty = infer(mctx, ctx, structs, arg)?;
      let atom = Atom::fresh();
      let ctx2 = open_ctx(ctx, atom, arg_ty);
      let opened_body = open_with(body, &CoreTerm::Free(atom));
      infer(mctx, &ctx2, structs, &opened_body)
    }

    CoreTerm::App { fun, arg } => {
      let fun_ty_raw = infer(mctx, ctx, structs, fun)?;
      let fun_ty = instantiate_foralls(mctx, structs, &fun_ty_raw);
      match expect_pi(mctx, &fun_ty) {
        Ok((arg_ty, ret_ty)) => {
          let ordinary_result = check(mctx, ctx, structs, arg, &arg_ty);
          match ordinary_result {
            // See `struct_literal_arg_matches_expected`'s own doc comment
            // for why an `Ok` isn't trusted outright here.
            Ok(()) if struct_literal_arg_matches_expected(mctx, structs, arg, &arg_ty) => {
              Ok(open_with(&ret_ty, arg))
            }
            // Named-call fallback (`plans/implementations/
            // named-field-construction.md`) -- only reached once the
            // ordinary single-argument interpretation is already a hard
            // error (or a vacuous, non-matching `Ok`, per the guard just
            // above), per that plan's Rules. `Ok(None)`: the shape
            // doesn't apply at all, fall back to the ORIGINAL check's own
            // verdict (an `Ok` here means the pre-existing laxness case,
            // preserved exactly as before this plan); `Err`: the shape
            // applies but resolution itself failed, surface THAT error
            // directly instead (Rules step 3).
            ordinary_result => match try_desugar_named_call(mctx, ctx, structs, fun, arg)? {
              // `desugared_ty` is already fully validated by
              // `check_named_call_fields` -- used as-is, never re-
              // inferred (see `try_desugar_named_call`'s own doc comment
              // for why re-running `infer` on the assembled term here
              // would fail).
              Some((_desugared, desugared_ty)) => Ok(desugared_ty),
              None => ordinary_result.map(|()| open_with(&ret_ty, arg)),
            },
          }
        }
        // E7: not an ordinary Pi-application at all — `fun`'s type may be
        // entirely `Forall`-quantified (an indexed constructor like
        // `Eq.refl`, only implicit params), with `arg` explicitly
        // providing one of those implicits instead of filling a real Pi
        // argument. See `try_absorb_into_forall`'s own doc comment.
        Err(e) => try_absorb_into_forall(mctx, ctx, structs, &fun_ty_raw, arg).ok_or(e),
      }
    }

    CoreTerm::Lit(lit) => infer_lit(mctx, ctx, structs, lit),

    // E2b: when this constructor is registered (`structs.constructors`,
    // built alongside E2's own match-pattern field types), recover its
    // type argument(s) — instead of the bare, parameter-less approximation
    // below — by instantiating its own declared params with fresh metas
    // and unifying each present arg's own inferred type against the
    // correspondingly-substituted declared field type (the mirror image
    // of `match_case_field_types`'s SUBSTITUTE-then-compare: here it's
    // INFER-then-unify, recovering the param instead of consuming it).
    // `List.cons 1 (List.cons 2 List.empty)`'s "1" pins the element-type
    // meta to `I64` this way, so `BEq.beq [1,2,3] [1,2,3]`'s own class
    // param can resolve to the concrete `List I64` — without this, EVERY
    // list literal's inferred type was just a bare `Free(List)`, with no
    // way to recover the element type from the literal itself at all.
    // Still just an approximation: a zero-arg case (`List.empty`) has
    // nothing to unify against, so its own type argument stays an
    // unresolved meta — exactly the pre-existing "bare Free" limitation,
    // just for one case fewer than before.
    CoreTerm::Con(c) => {
      let inductive_atom = mctx.intern(c.typ_name.clone());
      if structs
        .structs
        .get(&inductive_atom)
        .is_some_and(|info| info.opaque)
      {
        return Err(InferError::OpaqueConstructor(c.name.clone()));
      }
      if let Some(info) = structs.constructors.get(&(inductive_atom, c.name.clone())) {
        let param_metas: Vec<MetaId> = info
          .param_atoms
          .iter()
          .map(|_| mctx.fresh_meta(CoreTerm::Sort { level: 1 }))
          .collect();
        for (i, arg) in c.args.iter().enumerate() {
          let Some(arg) = arg else { continue };
          let arg_ty = infer(mctx, ctx, structs, arg)?;
          if let Some(field_ty) = info.fields.get(i) {
            let mut expected_field_ty = field_ty.clone();
            for (param_atom, meta_id) in info.param_atoms.iter().zip(param_metas.iter()) {
              expected_field_ty = open_with(
                &close(&expected_field_ty, *param_atom),
                &CoreTerm::Meta(*meta_id),
              );
            }
            let _ = unify(mctx, &arg_ty, &expected_field_ty);
          }
        }
        let mut result_ty = CoreTerm::Free(inductive_atom);
        for meta_id in &param_metas {
          result_ty = CoreTerm::App {
            fun: Box::new(result_ty),
            arg: Box::new(CoreTerm::Meta(*meta_id)),
          };
        }
        return Ok(result_ty);
      }
      // Known simplification (needs the module/`Scope` system integration
      // that real-file parity testing, Phase 3/4, already calls for): an
      // unregistered constructor's actual declared (possibly
      // `Forall`-quantified) type isn't available here, so its inferred
      // type is approximated as a bare reference to its inductive type's
      // global atom, ignoring any type parameters. Each present argument
      // is still individually inferred, so ill-typed arguments are still
      // caught.
      for arg in c.args.iter().flatten() {
        infer(mctx, ctx, structs, arg)?;
      }
      Ok(CoreTerm::Free(primitive_type(
        mctx,
        &c.typ_name.to_string(),
      )))
    }

    // Mirrors the real checker's OWN native-op handling exactly (see
    // `eval/type.rs`'s `type_check_with_env`, the `Ntv` arm:
    // `Ntv { native: _ } => Ok(typed_term(term.clone(),
    // expected_type.clone()))`) — natives are opaque to the type checker
    // by design, entirely deferring to whatever type is expected at the
    // use site (there is no native-signature registry to consult, even
    // in the real checker). `Hole` here plays the same role
    // `expected_type` plays there when it's itself unknown: `unify`'s
    // `(Hole, _) | (_, Hole) => Ok(())` case means a `Hole` always
    // succeeds against whatever `check`'s fallback (`infer` +
    // `instantiate_foralls` + `unify`) compares it against, so this
    // isn't a special case elsewhere — just an honest "no information"
    // inferred type, not a guess.
    CoreTerm::Ntv(_) => Ok(CoreTerm::Hole),
  }
}

fn primitive_type(mctx: &mut MetaContext, name: &str) -> Atom {
  mctx.intern(GlobalRef::Local(NamePath::top(name)))
}

/// What a bare (default-suffixed) numeric literal elaborates to when
/// its expected type is concrete: one of the ten primitive widths (a
/// pure retag — the same payload, re-tagged, range-gated), or `Nat` (a
/// term-level rewrite through the `Nat.of_i64` builder). `None` for
/// every other expected type (a meta still bare, an applied type, a
/// non-numeric name): a bare literal stays I64/F64-tagged exactly as
/// the parser tagged it.
enum LitTarget {
  Width(NumSuffix),
  Nat,
}

/// The retag decision for an expected type — `Some` only when
/// `expected` forces to a concrete single-segment `Free` naming one of
/// the ten numeric primitives or `Nat` (the same ambient spelling
/// `primitive_type` interns, so a module-shadowed name of a different
/// arity/path never matches).
fn literal_retag_target(mctx: &mut MetaContext, expected: &CoreTerm) -> Option<LitTarget> {
  let forced = force(mctx, expected.clone()).into_stripped_ctx();
  let CoreTerm::Free(atom) = forced else {
    return None;
  };
  let GlobalRef::Local(path) = mctx.atoms().path_of(atom)?.clone() else {
    return None;
  };
  let segments = path.segments();
  if segments.len() != 1 {
    return None;
  }
  match segments[0].as_str() {
    "I8" => Some(LitTarget::Width(NumSuffix::I8)),
    "I16" => Some(LitTarget::Width(NumSuffix::I16)),
    "I32" => Some(LitTarget::Width(NumSuffix::I32)),
    "I64" => Some(LitTarget::Width(NumSuffix::I64)),
    "U8" => Some(LitTarget::Width(NumSuffix::U8)),
    "U16" => Some(LitTarget::Width(NumSuffix::U16)),
    "U32" => Some(LitTarget::Width(NumSuffix::U32)),
    "U64" => Some(LitTarget::Width(NumSuffix::U64)),
    "F32" => Some(LitTarget::Width(NumSuffix::F32)),
    "F64" => Some(LitTarget::Width(NumSuffix::F64)),
    "Nat" => Some(LitTarget::Nat),
    _ => None,
  }
}

/// The width-retagged form of a bare default-suffixed literal — the
/// same payload re-tagged to `target`, preserving the canonical-
/// payload invariant (range gate for integer targets, `round_f32` for
/// `F32`). `None` when the value does not fit the target: the check
/// arm turns that into `LiteralOutOfRange`, and the walk leaves the
/// literal unchanged so the width-correct native does the masking,
/// exactly as it did before the retag existed. `Nat` is not a width
/// (its rewrite is term-level, `Nat.of_i64`) and a float literal never
/// retags to an integer width — both stay `None` here.
fn retagged_numeric_lit(lit: &CoreLit, target: LitTarget) -> Option<CoreLit> {
  match (lit, target) {
    (
      CoreLit::Num {
        value,
        suffix: NumSuffix::I64,
      },
      LitTarget::Width(w),
    ) if w.is_int() => {
      if crate::parser::int_fits_suffix(*value, w) {
        Some(CoreLit::Num {
          value: *value,
          suffix: w,
        })
      } else {
        None
      }
    }
    (
      CoreLit::Num {
        value,
        suffix: NumSuffix::I64,
      },
      LitTarget::Width(w),
    ) => Some(CoreLit::Float {
      value: crate::term::F64Wrap(if w == NumSuffix::F32 {
        crate::parser::round_f32(*value as f64, w)
      } else {
        *value as f64
      }),
      suffix: w,
    }),
    (
      CoreLit::Float {
        value,
        suffix: NumSuffix::F64,
      },
      LitTarget::Width(w),
    ) if w.is_float() => Some(CoreLit::Float {
      value: crate::term::F64Wrap(crate::parser::round_f32(value.0, w)),
      suffix: w,
    }),
    _ => None,
  }
}

/// The `Nat.of_i64` builder's atom — the short ambient path a written
/// `Nat.of_i64` reference resolves to (init is ambient and the program
/// indexes the def under this path too), so the synthesized rewrite
/// `3 : Nat` → `Nat.of_i64 3` checks, lowers and evaluates exactly
/// like the written form.
fn nat_of_i64_atom(mctx: &mut MetaContext) -> Atom {
  mctx.intern(GlobalRef::Local(
    NamePath::top("Nat").extend_borrowed(&NamePath::top("of_i64")),
  ))
}

fn infer_lit(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  lit: &CoreLit,
) -> Result<CoreTerm, InferError> {
  match lit {
    CoreLit::Str { .. } => Ok(CoreTerm::Free(primitive_type(mctx, "String"))),
    CoreLit::Char { .. } => Ok(CoreTerm::Free(primitive_type(mctx, "Char"))),
    CoreLit::Num { suffix, .. } => Ok(CoreTerm::Free(primitive_type(mctx, suffix.type_name()))),
    CoreLit::Float { suffix, .. } => Ok(CoreTerm::Free(primitive_type(mctx, suffix.type_name()))),

    CoreLit::If { cond, then, els } => {
      let bool_ty = CoreTerm::Free(primitive_type(mctx, "Bool"));
      check(mctx, ctx, structs, cond, &bool_ty)?;
      let then_ty = infer(mctx, ctx, structs, then)?;
      let els_ty = infer(mctx, ctx, structs, els)?;
      unify(mctx, &then_ty, &els_ty)?;
      Ok(then_ty)
    }

    // An explicit `{ ... : StructType }` annotation (lowered to
    // `type_name`, see `term::Literal::StructLit`/`lower_core.rs`) makes
    // a struct literal inferable on its own, without needing an ambient
    // expected type — check its fields against `structs`' registered
    // field types (same helper `check`'s dedicated `StructLit` arm uses)
    // and return the struct's own type. With no annotation there's
    // genuinely nothing to infer *from* (field names alone don't
    // determine a unique struct — several structs can share field
    // names) — report the gap rather than guess; `check`ing a bare
    // struct literal against an already-known expected type still works
    // via `check`'s own dedicated arm below.
    CoreLit::StructLit { fields, type_name } => match type_name {
      Some(atom) => {
        check_struct_fields(mctx, ctx, structs, *atom, fields, lit)?;
        Ok(CoreTerm::Free(*atom))
      }
      None => Err(InferError::CannotInfer(CoreTerm::Lit(lit.clone()))),
    },

    // `base`'s type IS knowable (it's an ordinary variable/term), so the
    // struct-update's overall type is approximated as base's type
    // unchanged; field values are still individually inferred (to catch
    // ill-typed updates) even though they aren't checked against the
    // specific field's declared type (same missing-registry limitation
    // `StructLit` without an annotation has).
    CoreLit::StructUpdate { base, fields } => {
      let base_ty = infer(mctx, ctx, structs, base)?;
      // An override that names no declared field used to be dropped on the
      // floor (only `fields.values()` was walked): `{ p with nosuch := 3 }`
      // checked clean in both compilers. Reject it whenever the base's type
      // resolves to a registered struct; an unresolvable base keeps the
      // long-standing best-effort behaviour.
      if let CoreTerm::Free(atom) = force(mctx, base_ty.clone()).into_stripped_ctx()
        && let Some(info) = structs.structs.get(&atom)
      {
        for name in fields.keys() {
          if !info.fields.iter().any(|(declared, _)| declared == name) {
            return Err(InferError::NamedCallUnknownField {
              target: atom,
              field: name.clone(),
            });
          }
        }
      }
      for v in fields.values() {
        infer(mctx, ctx, structs, v)?;
      }
      Ok(base_ty)
    }

    // E2: pattern-bound variables get their real field types (via
    // `match_case_field_types`, substituting the scrutinee's own concrete
    // type arguments into the matched constructor's declared field types)
    // whenever the scrutinee's type is a registered ordinary inductive and
    // its arity matches — falling back to `Hole` (as before) whenever it
    // isn't: a struct/class field type this checker doesn't have
    // constructor metadata for, or a scrutinee whose type isn't known
    // this precisely. Still catches most real errors (e.g. branches
    // disagreeing on result type) either way.
    CoreLit::Match { scrutinee, cases } => {
      let scrutinee_ty = infer(mctx, ctx, structs, scrutinee)?;
      if let Some(ind_atom) = resolve_match_inductive_atom(mctx, structs, &scrutinee_ty) {
        if structs
          .structs
          .get(&ind_atom)
          .is_some_and(|info| info.opaque)
        {
          return Err(InferError::OpaqueMatch(ind_atom));
        }
        // Every case must name one of THIS inductive's constructors. The
        // self-hosted checker enforces this (`validate_cases_against_inductive`)
        // and this one did not, so a case naming another inductive's
        // constructor was silently typed with `Hole` fields instead of being
        // rejected -- `match rest { Option.none => .. }` with
        // `rest : List String` passed `monad-rs check` and failed only under
        // the reference compiler. Gated on the inductive actually owning a
        // registered constructor, so an unknown-metadata inductive is left
        // alone rather than rejected on incomplete information.
        validate_match_cases(structs, ind_atom, cases)?;
      }
      // Phase 0 capture happens in `desugar_struct_literals`'s own
      // `Match` arm, not here — see that function's doc comment on why:
      // it's the pass that produces the FINAL term structure (including
      // dictionary-projection `Match` nodes it injects via
      // `project_dict_field`), so its traversal order is what actually
      // needs to line up with a lowering pass's, not `check`/`infer`'s
      // (which run on the PRE-desugar term and would record resolutions
      // in the wrong relative order once desugar-injected nodes are
      // interleaved in).
      let mut common_ty: Option<CoreTerm> = None;
      for case in cases {
        let arity = case.dbgs.len() as u32;
        let (atoms, opened_value) = crate::core_unify::open_n(&case.value, 0, arity);
        // A field-pattern case's `dbgs`/`atoms` are still in WRITTEN
        // order at this point (`desugar_struct_literals` is what
        // retargets them onto declared order — see
        // `CoreMatchCase.field_pattern`'s own doc comment) — reindex
        // `resolved.declared_field_tys` (declared order) into that same
        // written order before the per-atom lookup below, which assumes
        // `field_tys[i]` lines up with `atoms[i]`/`case.dbgs[i]`.
        let field_tys: Option<Vec<CoreTerm>> = match &case.field_pattern {
          Some(_) => {
            let resolved = resolve_field_pattern_case(mctx, structs, &scrutinee_ty, case)?;
            resolved.declared_field_tys.map(|declared| {
              resolved
                .written_to_declared
                .iter()
                .map(|&d| declared[d].clone())
                .collect()
            })
          }
          None => match_case_field_types(mctx, structs, &scrutinee_ty, &case.name),
        };
        // `atoms` runs innermost-first; the telescope is in declared
        // order.
        let declared_binders: Vec<Atom> = atoms.iter().rev().copied().collect();
        let field_tys = match (
          field_tys,
          constructor_field_atoms(mctx, structs, &scrutinee_ty, &case.name),
        ) {
          (Some(tys), Some(field_atoms)) => Some(substitute_field_binders(
            tys,
            &field_atoms,
            &declared_binders,
          )),
          (other, _) => other,
        };
        let mut ctx2 = ctx.clone();
        for (i, atom) in atoms.iter().enumerate() {
          let field_ty = field_tys
            .as_ref()
            .and_then(|f| f.get(atoms.len() - 1 - i))
            .cloned()
            .unwrap_or(CoreTerm::Hole);
          ctx2 = ctx2.extend(*atom, field_ty);
        }
        let case_ty = infer(mctx, &ctx2, structs, &opened_value)?;
        match &common_ty {
          Some(t) => unify(mctx, t, &case_ty)?,
          None => common_ty = Some(case_ty),
        }
      }
      common_ty.ok_or_else(|| InferError::CannotInfer(CoreTerm::Lit(lit.clone())))
    }
  }
}

/// Check a struct literal's FIELD SET and its present fields' types.
///
/// The whole rule, not just the type half: a written name that is not a
/// declared field is `NamedCallUnknownField`, and a declared field the
/// literal omits is `NamedCallMissingField` unless the struct declares a
/// `:=` default for it. Defaults fill the omission before this point
/// (`desugar_struct_literals` substitutes `StructInfo.defaults`;
/// self-hosted, `struct_lit_build_args` falls back to `Param.default`). Both
/// halves used to be accepted silently — the walk only ever
/// visited the struct's OWN declared names, so an unmatched written name
/// was never the subject of a question and an uncovered field was a
/// legitimate `Option::none` slot. Measured 2026-10-05: both compilers
/// reported 0 errors for `{ x := 1, y := 2, nosuch := 3 }` and for
/// `{ x := 1 }`, and the compiled self-hosted driver died with exit -1 on
/// the hole left by the missing field. The self-hosted checker applies
/// the identical rule (`field_set_*`, `lang/src/typecheck/infer.mo`), so
/// the two compilers agree rather than diverging in a new direction.
///
/// Errors with `CannotInfer` if `struct_atom` isn't a registered struct
/// at all (an unannotated/unknown expected type reached this point, or the
/// annotation named something that isn't a struct).
fn check_struct_fields(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  struct_atom: Atom,
  fields: &Map<Identifier, CoreTerm>,
  lit: &CoreLit,
) -> Result<(), InferError> {
  let info = structs
    .structs
    .get(&struct_atom)
    .ok_or_else(|| InferError::CannotInfer(CoreTerm::Lit(lit.clone())))?;
  for name in fields.keys() {
    if !info.fields.iter().any(|(declared, _)| declared == name) {
      return Err(InferError::NamedCallUnknownField {
        target: struct_atom,
        field: name.clone(),
      });
    }
  }
  for (name, field_ty) in &info.fields {
    if let Some(value) = fields.get(name) {
      check(mctx, ctx, structs, value, field_ty)?;
    } else if !info.defaults.contains_key(name) {
      return Err(InferError::NamedCallMissingField {
        target: struct_atom,
        field: name.clone(),
      });
    }
  }
  Ok(())
}

/// Constructor-target branch of `try_desugar_named_call`'s field
/// validation (`plans/implementations/named-field-construction.md`,
/// Phase 1) -- checks each GIVEN field's value with `check` against its
/// declared field type (never `infer`), then fills any uncovered param
/// from `inductive_atom`'s own defaults (only ever present when this
/// constructor is a single-constructor "struct" -- see `StructFields`'
/// doc comment; an ordinary multi-constructor `type`'s fields are always
/// required). Builds the final `args: Vec<Option<CoreTerm>>` in
/// `info.field_names`' declared order, not the order written in the
/// call's braces, PLUS the constructed term's own overall result type
/// (`inductive_atom` applied to a fresh meta per declared type param) --
/// mirrors `infer`'s own `Con(c)` arm's meta-instantiation/substitution
/// exactly (same reason: a generic inductive's field types reference its
/// OWN declared params, e.g. `Box A`'s `value: A`, which must be
/// unified with a fresh meta per use, not left as a dangling free
/// reference to the DECLARATION's own param atom).
///
/// Deliberately NOT a reuse of `check_struct_fields` just above (that one
/// is keyed to `structs.structs`, single-constructor-struct only -- this
/// needs to work for ANY constructor of ANY inductive) and deliberately
/// NOT relying on `infer`'s own `Con` arm to (re)validate the assembled
/// term afterward either: that arm only UNIFIES each field's already-
/// INFERRED type against the declared one, which fails outright for an
/// unannotated nested struct-literal field value (`infer_lit`'s
/// `StructLit` arm returns `CannotInfer` with no `expected` to fall back
/// on) -- `check`ing each field directly against its declared (meta-
/// substituted) type here avoids that gap; returning the already-known
/// result type lets callers skip re-inferring/re-checking the assembled
/// term's TOP level entirely (confirmed necessary by a real `cannot infer
/// the type of { .. }` failure when a caller instead called plain
/// `check`/`infer` on the assembled `Con`, which re-hit this exact
/// infer-vs-check gap one level up).
fn check_named_call_fields(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  ctor_atom: Atom,
  inductive_atom: Atom,
  info: &ConstructorInfo,
  fields: &Map<Identifier, CoreTerm>,
) -> Result<(Vec<Option<CoreTerm>>, CoreTerm), InferError> {
  for name in fields.keys() {
    if !info.field_names.contains(name) {
      return Err(InferError::NamedCallUnknownField {
        target: ctor_atom,
        field: name.clone(),
      });
    }
  }
  let param_metas: Vec<MetaId> = info
    .param_atoms
    .iter()
    .map(|_| mctx.fresh_meta(CoreTerm::Sort { level: 1 }))
    .collect();
  let substitute_params = |field_ty: &CoreTerm| -> CoreTerm {
    let mut substituted = field_ty.clone();
    for (param_atom, meta_id) in info.param_atoms.iter().zip(param_metas.iter()) {
      substituted = open_with(&close(&substituted, *param_atom), &CoreTerm::Meta(*meta_id));
    }
    substituted
  };
  let defaults = structs.structs.get(&inductive_atom).map(|s| &s.defaults);
  let mut args = Vec::with_capacity(info.field_names.len());
  for (name, field_ty) in info.field_names.iter().zip(info.fields.iter()) {
    match fields.get(name) {
      Some(value) => {
        let expected_field_ty = substitute_params(field_ty);
        check(mctx, ctx, structs, value, &expected_field_ty)?;
        args.push(Some(value.clone()));
      }
      None => match defaults.and_then(|d| d.get(name)) {
        Some(default_value) => args.push(Some(default_value.clone())),
        None => {
          return Err(InferError::NamedCallMissingField {
            target: ctor_atom,
            field: name.clone(),
          });
        }
      },
    }
  }
  let mut result_ty = CoreTerm::Free(inductive_atom);
  for meta_id in &param_metas {
    result_ty = CoreTerm::App {
      fun: Box::new(result_ty),
      arg: Box::new(CoreTerm::Meta(*meta_id)),
    };
  }
  Ok((args, result_ty))
}

/// Whether an ALREADY-successfully-`check`ed `arg` genuinely belongs to
/// `arg_ty`'s own struct shape, rather than merely surviving
/// `check_struct_fields`'s existing laxness (present fields checked,
/// MISSING/EXTRA fields never validated -- see that function's own doc
/// comment) vacuously. Only matters for the one shape `check_struct_
/// fields` is lax about: an unannotated struct literal, checked against a
/// registered single-constructor struct's own atom -- a literal whose
/// field names don't even overlap `arg_ty`'s OWN declared fields still
/// spuriously `check`s fine against it (the loop over declared fields
/// simply never finds any of them present, so nothing is ever compared).
/// Every other already-`Ok` case (an ordinary value, an EXPLICITLY
/// annotated struct literal, `arg_ty` not a registered struct at all) is
/// trusted as-is -- `check`'s own verdict is already precise there.
///
/// Used only to decide whether `check`'s `Ok` should PREEMPT a named-call
/// attempt (Rules step 1): a literal whose fields don't overlap the
/// target struct's own is exactly the shape a genuine named-call spread
/// produces (e.g. `Outer.mk { inner := ... }` against `Outer.mk`'s sole
/// `Inner`-typed param, if `Inner`'s own fields are unrelated to
/// `inner`/`tag`/whatever this call's OTHER fields are named) -- treating
/// that as "the ordinary interpretation already succeeded" would silently
/// steal every such call away from named-call resolution, confirmed by a
/// real runtime `expected N constructor fields, got 0` failure before
/// this check was added (the vacuously-"checked" literal desugared into a
/// struct-literal-as-a-single-argument `Con` with every field `None`,
/// instead of the real named-call spread).
fn struct_literal_arg_matches_expected(
  mctx: &mut MetaContext,
  structs: &StructFields,
  arg: &CoreTerm,
  arg_ty: &CoreTerm,
) -> bool {
  let CoreTerm::Lit(CoreLit::StructLit {
    fields,
    type_name: None,
  }) = arg.strip_ctx()
  else {
    return true;
  };
  let CoreTerm::Free(atom) = force(mctx, arg_ty.clone()).into_stripped_ctx() else {
    return true;
  };
  let Some(info) = structs.structs.get(&atom) else {
    return true;
  };
  fields
    .keys()
    .all(|name| info.fields.iter().any(|(n, _)| n == name))
}

/// Def-target branch of `try_desugar_named_call`'s field validation
/// (Phase 2) -- mirrors `check_named_call_fields`'s name/default
/// resolution exactly (unknown field / missing field with no default are
/// still errors), but does NOT check each value against a declared field
/// type here: unlike a constructor's `Con`, the assembled curried `App`
/// chain this builds gets its per-argument types re-derived for free by
/// `infer`'s own ordinary `App` arm (`expect_pi` + `check(arg, arg_ty)`
/// at each layer) once `try_desugar_named_call` hands the WHOLE chain to
/// `infer` -- no analogous check-vs-infer gap exists for a plain `App`
/// spine the way `infer`'s `Con(c)` arm has (see `check_named_call_
/// fields`'s own doc comment), so re-deriving is both correct and avoids
/// duplicating a dependent Pi-chain's own substitution logic here.
fn named_call_def_args(
  target: Atom,
  params: &[(Identifier, Option<CoreTerm>)],
  fields: &Map<Identifier, CoreTerm>,
) -> Result<Vec<CoreTerm>, InferError> {
  for name in fields.keys() {
    if !params.iter().any(|(n, _)| n == name) {
      return Err(InferError::NamedCallUnknownField {
        target,
        field: name.clone(),
      });
    }
  }
  let mut args = Vec::with_capacity(params.len());
  for (name, default) in params {
    match fields.get(name).or(default.as_ref()) {
      Some(value) => args.push(value.clone()),
      None => {
        return Err(InferError::NamedCallMissingField {
          target,
          field: name.clone(),
        });
      }
    }
  }
  Ok(args)
}

/// Fallback interpretation of `App { fun, arg }`, tried only once the
/// ordinary single-argument application check has already failed -- see
/// `plans/implementations/named-field-construction.md`'s Rules:
/// `NAME { field := value, ... }`, order-independent keyword arguments,
/// matched against `NAME`'s own declared constructor params, or (Phase 2)
/// an ordinary `def`'s own declared params when `fun` isn't a known
/// constructor. Never fires for a curried chain's LATER argument -- `fun`
/// must be a bare global reference, not itself an `App`.
///
/// Returns `Ok(None)` when the SHAPE doesn't even apply (`fun` isn't a
/// bare global reference, `arg` isn't an unannotated struct literal, or
/// the bare name isn't a known constructor) -- callers fall back to the
/// ORIGINAL `App`-checking error in that case, per Rules step 1/3.
/// Returns `Err` once the shape DOES apply but resolution/field-checking
/// itself fails (unknown field, missing field, a field value's own type
/// mismatch) -- callers surface that error DIRECTLY instead, per Rules
/// step 3's refinement over the original 2026-08-10 doc. On success,
/// returns BOTH the desugared term and its own already-known result type
/// -- callers must use the type as-is (never re-`infer`/`check` the
/// term's own top level) since every field was already checked directly
/// against its correct declared type inside `check_named_call_fields`
/// (see that function's own doc comment for why re-checking the
/// assembled term would fail).
fn try_desugar_named_call(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  fun: &CoreTerm,
  arg: &CoreTerm,
) -> Result<Option<(CoreTerm, CoreTerm)>, InferError> {
  let CoreTerm::Free(atom) = fun.strip_ctx() else {
    return Ok(None);
  };
  let CoreTerm::Lit(CoreLit::StructLit {
    fields,
    type_name: None,
  }) = arg.strip_ctx()
  else {
    return Ok(None);
  };
  if let Some((inductive_atom, ctor_name)) = structs.ctor_owner.get(atom).cloned() {
    let Some(info) = structs
      .constructors
      .get(&(inductive_atom, ctor_name.clone()))
    else {
      return Ok(None);
    };
    // Always present alongside a `ctor_owner`/`constructors` entry -- both
    // are populated in the SAME `register_inductive` pass (see that
    // function's non-`Class` branch) -- but looked up defensively rather
    // than assumed, per this codebase's "stop rather than assume" style: a
    // missing entry here falls back to the ORIGINAL error instead of
    // fabricating a plausibly-wrong `ModulePath`.
    let Some(typ_name) = structs.inductive_paths.get(&inductive_atom).cloned() else {
      return Ok(None);
    };
    let (args, result_ty) =
      check_named_call_fields(mctx, ctx, structs, *atom, inductive_atom, info, fields)?;
    let con = CoreTerm::Con(CoreConstructor {
      name: ctor_name,
      typ_name,
      num_args: info.field_names.len(),
      args,
    });
    return Ok(Some((con, result_ty)));
  }
  // Phase 2: `atom` isn't a known constructor -- try an ordinary `def`'s
  // own declared params instead (`StructFields::def_params`'s doc
  // comment).
  if let Some(params) = structs.def_params.get(atom) {
    let args = named_call_def_args(*atom, params, fields)?;
    let chain = args
      .into_iter()
      .fold(CoreTerm::Free(*atom), |acc, value| CoreTerm::App {
        fun: Box::new(acc),
        arg: Box::new(value),
      });
    let chain_ty = infer(mctx, ctx, structs, &chain)?;
    return Ok(Some((chain, chain_ty)));
  }
  Ok(None)
}

/// Check `term` against `expected`. Handles `Hole` (either side) and
/// polymorphic (`Forall`-wrapped) expected types directly; falls back to
/// `infer` + `unify` (after auto-instantiating any leading `Forall`s on
/// the inferred side) for everything else — the standard bidirectional
/// split (Pierce & Turner).
pub fn check(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  term: &CoreTerm,
  expected: &CoreTerm,
) -> Result<(), InferError> {
  // Keep the un-stripped `term` around for the generic fallback below: a
  // `UnifyError::Mismatch` compares TYPES (`term`'s inferred type vs.
  // `expected`), and a type is almost always synthesized/looked-up
  // (`ctx.get(atom)`, a class registry, ...) rather than parsed at this
  // position — so it essentially never carries a `Ctx` location of its
  // own, even though `term` (the actual written expression) usually
  // does. Attaching `term`'s location to a location-less `Mismatch`
  // there is what makes "type mismatch" diagnostics point at the
  // expression that's actually wrong instead of falling back to the
  // enclosing def's start line.
  let original_term = term;
  // Strip once, up front, and shadow both parameters for everything
  // else — `check` is a long chain of `if let CoreTerm::X = term`/
  // `expected` special cases (not a single top-level `match`), so
  // patching each individually is exactly the kind of "333 sites, easy
  // to miss one" situation the `Ctx` design is meant to avoid.
  // `strip_ctx` is a zero-cost reference walk (no clone), so shadowing
  // costs nothing and every check below sees the real shape regardless
  // of how many `Ctx` layers wrapped it.
  let term = term.strip_ctx();
  let expected = expected.strip_ctx();
  if matches!(term, CoreTerm::Hole) {
    return Ok(());
  }
  if matches!(expected, CoreTerm::Hole) {
    infer(mctx, ctx, structs, term)?;
    return Ok(());
  }

  // Checking against a universally-quantified expected type: open with a
  // RIGID (Free, not Meta) atom. The term must be well-typed for an
  // arbitrary instantiation of the quantified variable, not merely
  // solvable for *one* — using a metavariable here (as `infer`'s
  // auto-instantiation does for *using* a polymorphic value) would be
  // wrong in the opposite direction.
  if let CoreTerm::Forall { typ, body, .. } = expected {
    let atom = Atom::fresh();
    let ctx2 = open_ctx(ctx, atom, (**typ).clone());
    let opened_expected = open_with(body, &CoreTerm::Free(atom));
    return check(mctx, &ctx2, structs, term, &opened_expected);
  }

  if let CoreTerm::Lam {
    param_typ, body, ..
  } = term
  {
    let (exp_arg, exp_ret) = expect_pi(mctx, expected)?;
    unify(mctx, param_typ, &exp_arg)?;
    let atom = Atom::fresh();
    let ctx2 = open_ctx(ctx, atom, exp_arg);
    let opened_body = open_with(body, &CoreTerm::Free(atom));
    let opened_ret = open_with(&exp_ret, &CoreTerm::Free(atom));
    return check(mctx, &ctx2, structs, &opened_body, &opened_ret);
  }

  // `let x := value in body` desugars to `App(Lam{param_typ, body},
  // value)` (see `term::lets`/`let_term`, and the identical comment on
  // `infer`'s own let-desugaring arm above). `check` had NO special
  // handling for `App` at all before this — the generic fallback below
  // would `infer` the whole `App` (which, per `infer`'s own `Lam` arm,
  // always INFERS the body's type from scratch) and only `unify` against
  // `expected` afterward, so `expected` never reaches anything inside
  // `body` that itself needs an expected type to be checkable at all
  // (the motivating case, once again: an unannotated struct literal as a
  // `let`'s final expression). Handle it directly: check/infer `value`
  // against/from `param_typ` as appropriate, then CHECK `body` against
  // `expected` — not infer it. This subsumes both the annotated-`let`
  // and unannotated-`let` cases (unlike `infer`'s arm above, which only
  // needed to handle the unannotated/`Hole` case, since infer-mode's
  // generic `App` arm already handles a known `param_typ` correctly).
  if let CoreTerm::App { fun, arg } = term
    && let CoreTerm::Lam {
      param_typ, body, ..
    } = fun.as_ref().strip_ctx()
  {
    let arg_ty = if matches!(param_typ.as_ref().strip_ctx(), CoreTerm::Hole) {
      infer(mctx, ctx, structs, arg)?
    } else {
      check(mctx, ctx, structs, arg, param_typ)?;
      (**param_typ).clone()
    };
    let atom = Atom::fresh();
    let ctx2 = open_ctx(ctx, atom, arg_ty);
    let opened_body = open_with(body, &CoreTerm::Free(atom));
    return check(mctx, &ctx2, structs, &opened_body, expected);
  }

  // `if`/`match` need to push `expected` DOWN into their branches/cases
  // rather than `infer` each one and `unify` afterward (the generic
  // fallback below) — otherwise a branch that itself needs an expected
  // type to be checkable at all (the motivating case: an unannotated
  // struct literal, `CannotInfer` in `infer` mode but perfectly checkable
  // once `expected` reaches it) never gets one, even though the
  // surrounding `if`/`match` DOES already know what type the whole
  // expression must have. This mirrors `Lam`'s special-casing just above
  // — both are "this shape needs `expected` threaded inward, not used
  // only after the fact."
  if let CoreTerm::Lit(CoreLit::If { cond, then, els }) = term {
    let bool_ty = CoreTerm::Free(primitive_type(mctx, "Bool"));
    check(mctx, ctx, structs, cond, &bool_ty)?;
    check(mctx, ctx, structs, then, expected)?;
    check(mctx, ctx, structs, els, expected)?;
    return Ok(());
  }

  if let CoreTerm::Lit(CoreLit::Match { scrutinee, cases }) = term {
    let scrutinee_ty = infer(mctx, ctx, structs, scrutinee)?;
    if let Some(ind_atom) = resolve_match_inductive_atom(mctx, structs, &scrutinee_ty) {
      if structs
        .structs
        .get(&ind_atom)
        .is_some_and(|info| info.opaque)
      {
        return Err(InferError::OpaqueMatch(ind_atom));
      }
      // Same rule as `infer_lit`'s arm -- `check` has its own copy of the
      // `Match` handling, so both need it (`check` is the path a def body
      // annotated with a return type takes, which is most of them).
      validate_match_cases(structs, ind_atom, cases)?;
    }
    // Phase 0 capture happens in `desugar_struct_literals`'s own `Match`
    // arm, not here — see `infer`'s own `Match` arm for the rationale.
    for case in cases {
      let arity = case.dbgs.len() as u32;
      let (atoms, opened_value) = crate::core_unify::open_n(&case.value, 0, arity);
      // E2: see `infer`'s own `Match` arm for the full rationale — same
      // real-field-types-instead-of-`Hole` substitution here too. Same
      // written-order reindexing for a field-pattern case too — see
      // `infer`'s own `Match` arm for why.
      let field_tys: Option<Vec<CoreTerm>> = match &case.field_pattern {
        Some(_) => {
          let resolved = resolve_field_pattern_case(mctx, structs, &scrutinee_ty, case)?;
          resolved.declared_field_tys.map(|declared| {
            resolved
              .written_to_declared
              .iter()
              .map(|&d| declared[d].clone())
              .collect()
          })
        }
        None => match_case_field_types(mctx, structs, &scrutinee_ty, &case.name),
      };
      // `atoms` runs innermost-first; the telescope is in declared
      // order.
      let declared_binders: Vec<Atom> = atoms.iter().rev().copied().collect();
      let field_tys = match (
        field_tys,
        constructor_field_atoms(mctx, structs, &scrutinee_ty, &case.name),
      ) {
        (Some(tys), Some(field_atoms)) => Some(substitute_field_binders(
          tys,
          &field_atoms,
          &declared_binders,
        )),
        (other, _) => other,
      };
      let mut ctx2 = ctx.clone();
      for (i, atom) in atoms.iter().enumerate() {
        let field_ty = field_tys
          .as_ref()
          .and_then(|f| f.get(atoms.len() - 1 - i))
          .cloned()
          .unwrap_or(CoreTerm::Hole);
        ctx2 = ctx2.extend(*atom, field_ty);
      }
      let arm_expected = refine_match_expected(
        mctx,
        structs,
        scrutinee,
        &scrutinee_ty,
        &case.name,
        &declared_binders,
        expected,
      )
      .unwrap_or_else(|| expected.clone());
      check(mctx, &ctx2, structs, &opened_value, &arm_expected)?;
    }
    return Ok(());
  }

  // A struct literal with NO explicit `: StructType` annotation (an
  // annotated one is already fully handled by `infer_lit`'s `StructLit`
  // arm, reached via the fallback below) resolves its struct name from
  // `expected` instead — the same "read the struct name off the expected
  // type" approach the real checker (`eval/type.rs`'s `Lit`/`StructLit`
  // arm) uses, and the whole reason this is a dedicated `check`-only
  // arm rather than something `infer` could ever handle unaided.
  if let CoreTerm::Lit(CoreLit::StructLit {
    fields,
    type_name: None,
  }) = term.strip_ctx()
    && let CoreTerm::Free(atom) = force(mctx, expected.clone()).into_stripped_ctx()
  {
    return check_struct_fields(
      mctx,
      ctx,
      structs,
      atom,
      fields,
      &CoreLit::StructLit {
        fields: fields.clone(),
        type_name: None,
      },
    );
  }

  // FORCED-BARENESS LITERAL RETAG (the number plan's context-first
  // literal typing): a bare literal is I64/F64-tagged by the parser
  // (there is no "no suffix" spelling left to preserve — the forced-
  // bareness rule), so when the expected type is a CONCRETE numeric
  // primitive the literal elaborates to that width instead. `check`
  // VALIDATES here (the range gate: a retag may never produce a
  // silently masked, non-canonical payload); the REWRITE itself
  // happens in `desugar_struct_literals`'s own `Lit` arm, which runs
  // right after this check at the def level and threads the same
  // expected type into every argument position. A bare literal
  // expected at a still-abstract meta (an unannotated position, or a
  // class param not yet pinned by anything) never takes this arm and
  // stays I64/F64 exactly as written — that is the "default" half of
  // the rule. Non-default-suffixed literals (`42u8`, `3.14f32`) fall
  // through every arm below to the ordinary mismatch, so a written
  // suffix still wins over the context.
  if let CoreTerm::Lit(CoreLit::Num { .. } | CoreLit::Float { .. }) = term
    && let Some(target) = literal_retag_target(mctx, expected)
  {
    match (term, target) {
      (
        CoreTerm::Lit(CoreLit::Num {
          value,
          suffix: NumSuffix::I64,
        }),
        LitTarget::Width(w),
      ) => {
        if w.is_int() && !crate::parser::int_fits_suffix(*value, w) {
          return Err(InferError::LiteralOutOfRange {
            lit: original_term.clone(),
            target: Identifier::new(w.type_name().to_string()),
          });
        }
        return Ok(());
      }
      (
        CoreTerm::Lit(CoreLit::Num {
          value,
          suffix: NumSuffix::I64,
        }),
        LitTarget::Nat,
      ) => {
        if *value < 0 {
          return Err(InferError::LiteralNegativeNat {
            lit: original_term.clone(),
          });
        }
        // Validate the rewrite the walk performs by checking it
        // directly: `Nat.of_i64 3` against `Nat` (the builder is an
        // ambient init def, always loaded). If the builder is somehow
        // not resolvable here, fall through to the ordinary
        // I64-vs-Nat mismatch below rather than reporting the
        // synthesis's own error.
        let rewritten = CoreTerm::App {
          fun: Box::new(CoreTerm::Free(nat_of_i64_atom(mctx))),
          arg: Box::new(CoreTerm::Lit(CoreLit::Num {
            value: *value,
            suffix: NumSuffix::I64,
          })),
        };
        if check(mctx, ctx, structs, &rewritten, expected).is_ok() {
          return Ok(());
        }
      }
      (CoreTerm::Lit(CoreLit::Float { .. }), LitTarget::Width(w)) if w.is_float() => return Ok(()),
      _ => {}
    }
  }

  // A generic application (`fun` not itself a `Lam` — that shape is
  // handled above) whose `fun` is still polymorphic, e.g. calling a
  // generic constructor like `ok : {E A} -> A -> Result E A` with the
  // caller already knowing the desired result type. The plain fallback
  // below would `infer(App)`, which checks `arg` against `fun`'s
  // still-unresolved argument type (a bare `Meta`, since nothing has
  // pinned `A` down yet) BEFORE ever consulting `expected` — so an
  // argument that itself needs a known expected type to be checkable
  // (once again, the recurring case: an unannotated struct literal, e.g.
  // `ok ({ term := ..., typ := ... })` where `expected = Result E
  // TypedTerm` already determines `A = TypedTerm`) fails even though the
  // caller's `expected` would have resolved it immediately. Try
  // unifying the *return* type against `expected` first — this can only
  // pin down `fun`'s own leading metavariables (`A`/`E` here), it cannot
  // spuriously succeed by "guessing" `arg`'s value, since `arg` hasn't
  // been substituted into `ret_ty` yet (any `Bound(0)` in `ret_ty` from a
  // genuinely dependent Pi stays an inert index, never unified against
  // `arg` itself) — best-effort and silently ignored on failure (e.g. a
  // genuinely dependent Pi, where this doesn't apply) since the ordinary
  // `check(arg, arg_ty)` below plus the final `unify` still catch any
  // real mismatch on their own, exactly as the fallback already would.
  if let CoreTerm::App { fun, arg } = term {
    let fun_ty_raw = infer(mctx, ctx, structs, fun)?;
    let fun_ty = instantiate_foralls(mctx, structs, &fun_ty_raw);
    let (arg_ty, ret_ty) = match expect_pi(mctx, &fun_ty) {
      Ok(triple) => triple,
      // E7: see `try_absorb_into_forall`'s own doc comment — `arg` may be
      // explicitly providing one of `fun`'s own implicit params (e.g.
      // `Eq.refl 1`), not filling a real Pi argument at all.
      Err(e) => {
        let result_ty = try_absorb_into_forall(mctx, ctx, structs, &fun_ty_raw, arg).ok_or(e)?;
        unify(mctx, &result_ty, expected)?;
        return Ok(());
      }
    };
    // This speculative, best-effort/silently-ignored unify exists to
    // recover a still-polymorphic `fun`'s own type-level metas EARLY
    // (e.g. `ok({term := .., typ := ..})`: `ok`'s `A` is a bare meta
    // right after `expect_pi`, and `ret_ty = Result Meta(E) Meta(A)`
    // unified against `expected = Result TypeError TypedTerm` pins `A`
    // down BEFORE `check`ing the struct-literal argument below needs it
    // resolved). Only safe when `ret_ty` is genuinely the FINAL result
    // type, though -- when it's STILL a `Pi`/`Forall` (more curried args
    // remain after this one), it does NOT represent "the type of this
    // whole `App`" at all, and named-call resolution (just below) may be
    // about to reinterpret this SAME single-argument `App` as a spread
    // across `fun`'s OWN multiple params, whose real result type has
    // nothing to do with this naive one-Pi-layer peel. Unifying it
    // against `expected` anyway silently binds `expected`'s own meta to
    // the WRONG (partially-applied-looking) type, causing an otherwise
    // sound named-call to fail downstream with a confusing mismatch
    // against that stale binding -- confirmed by a real repro
    // (`scale { p := 4, factor := 3 } == 12`, where `expected` here is
    // `==`'s own still-open class-method meta) before this guard was
    // added.
    if !matches!(
      force(mctx, ret_ty.clone()).into_stripped_ctx(),
      CoreTerm::Pi { .. } | CoreTerm::Forall { .. }
    ) {
      let _ = unify(mctx, &ret_ty, expected);
    }
    // Named-call fallback -- same rationale as `infer`'s own `App` arm
    // just above (see its comment, and `struct_literal_arg_matches_
    // expected`'s own, for why an `Ok` from `check` isn't trusted
    // outright); the only difference here is that a successfully-
    // desugared call is `check`ed against `expected` rather than
    // `infer`red, matching this whole block's own check-mode discipline.
    let ordinary_result = check(mctx, ctx, structs, arg, &arg_ty);
    let ordinary_applies = matches!(&ordinary_result, Ok(()))
      && struct_literal_arg_matches_expected(mctx, structs, arg, &arg_ty);
    if !ordinary_applies {
      return match try_desugar_named_call(mctx, ctx, structs, fun, arg)? {
        // `desugared_ty` is already fully validated -- unify it against
        // `expected` directly rather than re-`check`ing the assembled
        // term's own top level (see `try_desugar_named_call`'s doc
        // comment for why that would fail).
        Some((_desugared, desugared_ty)) => {
          unify(mctx, &desugared_ty, expected).map_err(InferError::from)
        }
        None => ordinary_result,
      };
    }
    let final_ty = open_with(&ret_ty, arg);
    unify(mctx, &final_ty, expected)?;
    return Ok(());
  }

  let inferred = infer(mctx, ctx, structs, term)?;
  let inferred = instantiate_foralls(mctx, structs, &inferred);
  unify(mctx, &inferred, expected)
    .map_err(|e| attach_location(InferError::Unify(e), original_term))?;
  Ok(())
}

/// If `e` is a `Mismatch`/`UnsupportedPattern` whose sides have no
/// location of their own (the common case — see `check`'s generic
/// fallback, which is this function's only caller), attach `term`'s own
/// location (the actual written expression `check` was called on) to its
/// `left` side, so the eventual `Diagnostic` points at the expression
/// that's wrong instead of falling back to the enclosing def's start
/// line. A no-op if `term` itself has no location, or if the error
/// already does (e.g. a nested unify failure inside `left`/`right`'s own
/// structure that already found a more specific position).
fn attach_location(e: InferError, term: &CoreTerm) -> InferError {
  let Some(loc) = term.strip_ctx_loc().1 else {
    return e;
  };
  let wrap = |t: Arc<CoreTerm>| -> Arc<CoreTerm> {
    if t.strip_ctx_loc().1.is_some() {
      t
    } else {
      Arc::new(CoreTerm::Ctx {
        loc: loc.clone(),
        term: Box::new(Arc::unwrap_or_clone(t)),
      })
    }
  };
  match e {
    InferError::Unify(UnifyError::Mismatch { left, right }) => {
      InferError::Unify(UnifyError::Mismatch {
        left: wrap(left),
        right,
      })
    }
    InferError::Unify(UnifyError::UnsupportedPattern { left, right }) => {
      InferError::Unify(UnifyError::UnsupportedPattern {
        left: wrap(left),
        right,
      })
    }
    other => other,
  }
}

/// Peel `App(App(App(head, a0), a1), a2)` into `(head, [a0, a1, a2])` —
/// application order, outermost `App`'s `arg` last.
fn spine_of(term: &CoreTerm) -> (&CoreTerm, Vec<&CoreTerm>) {
  let mut args = Vec::new();
  let mut current = term.strip_ctx();
  while let CoreTerm::App { fun, arg } = current {
    args.push(arg.as_ref());
    current = fun.as_ref().strip_ctx();
  }
  args.reverse();
  (current, args)
}

/// Recognizes a fully-applied class-method/struct-field-projection call
/// spine — the exact shape `project_dict_field` produces and
/// `lower_core_ir.rs`'s own `dict_projection_spine` recognizes on the
/// lowering side: unwind `term`'s `App` spine and check whether the base
/// is a single-case `Match` (a dictionary projection, not an ordinary
/// user-written match, which `check`/`infer`'s generic `Match`-arm has no
/// special handling for — see this function's one call site, in
/// `try_resolve_class_method`'s own arg loop, for the bug this detects).
fn is_dict_projection_spine(term: &CoreTerm) -> bool {
  let (head, _) = spine_of(term);
  matches!(
    head,
    CoreTerm::Lit(CoreLit::Match { cases, .. }) if cases.len() == 1
  )
}

/// Force `term` and extract the **head** atom of whatever it resolved to —
/// a bare `Free(atom)` directly, or (unlike a plain `let CoreTerm::Free(a)
/// = force(...) else { ... }` match) the head of an **applied** type like
/// `List I64` (`App(Free(List), Free(I64))`), walking down `fun` to its
/// own `Free`. A class's own type parameter unifies against the *whole*
/// concrete type at a call site (e.g. `BEq A` used at `List I64` binds
/// `A := List I64`, not just `List`) — so resolving `A` to a concrete
/// instance needs the type's own *head* (`List`), the same way
/// `core_check_module.rs`'s `term_head_path` already extracts a head from
/// an instance's own declared type argument on the registration side.
/// Returns `None` if `term` doesn't resolve to a `Free`/`App`-of-`Free`
/// shape at all (still a `Meta`, a `Pi`, etc.).
pub(crate) fn head_atom_of(mctx: &mut MetaContext, term: &CoreTerm) -> Option<Atom> {
  match force(mctx, term.clone()).into_stripped_ctx() {
    CoreTerm::Free(atom) => Some(atom),
    CoreTerm::App { fun, .. } => head_atom_of(mctx, &fun),
    _ => None,
  }
}

/// Like `instantiate_foralls`, but also returns which fresh `MetaId` each
/// *named* `Forall` layer got instantiated with — needed to later ask
/// "what did the class's own declared type parameter resolve to?" by
/// name, not just get back an opaque instantiated type with no way to
/// tell which meta was which.
fn instantiate_foralls_tracked(
  mctx: &mut MetaContext,
  typ: &CoreTerm,
) -> (CoreTerm, Map<Identifier, MetaId>) {
  let mut named = Map::new();
  let mut current = force(mctx, typ.clone()).into_stripped_ctx();
  while let CoreTerm::Forall {
    dbg,
    typ: inner_typ,
    body,
  } = current
  {
    let m = mctx.fresh_meta((*inner_typ).clone());
    if let DebugName::Named(name) = &dbg {
      named.insert(name.clone(), m);
    }
    current = force(mctx, open_with(&body, &CoreTerm::Meta(m))).into_stripped_ctx();
  }
  (current, named)
}

/// The RESULT-POSITION analogue of `select_instance_for_call` (below):
/// the pre-argument peek has pinned the method's result — itself a
/// BARE CLASS-PARAM meta (`HAdd.add : A -> B -> C`'s `C`) — to a
/// concrete type, which is stronger instance evidence than any
/// argument can provide and must be consumed BEFORE the meta-pinning
/// pre-pass: a bare-literal operand's own `check` pins its param to
/// the literal's default width (`A := I64`), the first-arg-keyed early
/// selection then aborts against the peek's pin (`HAdd I64 I64 I64`'s
/// `C := I64` vs `C := F64`), and the unresolved call falls to the
/// evaluator's runtime dispatch, which picks the instance by the FIRST
/// ARGUMENT's runtime type — `42 + 0.5 : F64` evaluated
/// `i64_add(42, 0.5)` and crashed extracting the float (the all-bare-
/// int `250 + 10 : U8` shape "passed" only because I64 add/sub masked
/// at the U8 boundary coincides with true U8 arithmetic for in-range
/// operands). Instead: scan the class's known instances for the ones
/// whose declared argument at `result_idx` (the result param's own
/// position in `class_param_names`) matches the pinned result, and
/// when exactly ONE survives, tie every class-param meta to that
/// instance's arguments — the same unification
/// `select_instance_for_call` performs, so the pre-pass and the
/// desugar loop see every param concrete and the bare literals retag
/// to the instance's width (`check`'s own literal-retag validation,
/// `desugar_struct_literals`'s rewrite). `None` — defer to the ordinary
/// first-arg selection, whose semantics are unchanged — whenever the
/// candidates don't agree on exactly one instance (none matched, or
/// the result alone genuinely cannot decide between them), or tying a
/// param fails (a param already pinned to something contradictory,
/// which only a caller running this AFTER other pins can hit; the
/// peek-time call site never does).
#[allow(clippy::too_many_arguments)]
fn select_instance_by_result_position(
  mctx: &mut MetaContext,
  atom_paths: &AtomPathMap,
  structs: &StructFields,
  known_instances: &KnownInstances,
  info: &ClassMethodInfo,
  named_metas: &Map<Identifier, crate::core_term::MetaId>,
  result_idx: usize,
  result_path: &crate::term::GlobalRef,
  result_atom: Atom,
) -> Option<(KnownInstanceInfo, Atom)> {
  let mut matching: Vec<KnownInstanceInfo> = Vec::new();
  for ((class_path, _), instance_info) in known_instances.iter() {
    if *class_path != info.class_path || !instance_info.bridge_vars.is_empty() {
      continue;
    }
    let Some(instance_arg) = instance_info.args.get(result_idx) else {
      continue;
    };
    let Some(arg_core) = instance_arg_path_term(instance_arg, mctx) else {
      continue;
    };
    let CoreTerm::Free(arg_atom) = arg_core else {
      continue;
    };
    let Some(arg_path) = atom_paths
      .get(&arg_atom)
      .or_else(|| structs.inductive_paths.get(&arg_atom))
    else {
      continue;
    };
    if arg_path != result_path {
      continue;
    }
    matching.push(instance_info.clone());
  }
  if matching.is_empty() {
    return select_bridge_by_result_position(
      mctx,
      atom_paths,
      structs,
      known_instances,
      info,
      named_metas,
      result_idx,
      result_atom,
    );
  }
  if matching.len() != 1 {
    return None;
  }
  let instance_info = matching.pop()?;
  for (param_name, instance_arg) in info.class_param_names.iter().zip(instance_info.args.iter()) {
    let Some(&param_meta) = named_metas.get(param_name) else {
      continue;
    };
    let Some(arg_core) = instance_arg_path_term(instance_arg, mctx) else {
      continue;
    };
    if unify(mctx, &CoreTerm::Meta(param_meta), &arg_core).is_err() {
      return None;
    }
  }
  let instance_atom = mctx.intern(instance_info.prefix.clone());
  Some((instance_info, instance_atom))
}

/// `select_instance_by_result_position`'s fallback when no direct
/// instance names the pinned result: the class's bridge answers it when
/// the result type has a registered instance of every constraint on the
/// bridge variable at the result position (`C := U8` and `Add U8`
/// exists, so `HAdd A A A` with `A := U8`). The bridge's variable pattern
/// then pins every tied param to the result (`250 + 10 : U8` -> both
/// operands `U8`, which is what lets their bare literals retag). `None`
/// when there is no bridge, a constraint has no instance for the result,
/// or a param is already pinned to something else.
#[allow(clippy::too_many_arguments)]
fn select_bridge_by_result_position(
  mctx: &mut MetaContext,
  atom_paths: &AtomPathMap,
  structs: &StructFields,
  known_instances: &KnownInstances,
  info: &ClassMethodInfo,
  named_metas: &Map<Identifier, crate::core_term::MetaId>,
  result_idx: usize,
  result_atom: Atom,
) -> Option<(KnownInstanceInfo, Atom)> {
  let instance_info = known_instances
    .get(&(info.class_path.clone(), bridge_instance_key()))?
    .clone();
  let result_var = instance_info.bridge_vars.get(result_idx)?;
  let result_path = atom_paths
    .get(&result_atom)
    .or_else(|| structs.inductive_paths.get(&result_atom))?;
  for constraint in &instance_info.constraints {
    if constraint.vars().iter().any(|v| v == result_var)
      && !known_instances.contains_key(&(
        GlobalRef::Local(constraint.class().clone()),
        result_path.clone(),
      ))
    {
      return None;
    }
  }
  tie_bridge_params(mctx, info, named_metas, &instance_info.bridge_vars).ok()?;
  let result_param = info.class_param_names.get(result_idx)?;
  let &result_meta = named_metas.get(result_param)?;
  unify(
    mctx,
    &CoreTerm::Meta(result_meta),
    &CoreTerm::Free(result_atom),
  )
  .ok()?;
  let instance_atom = mctx.intern(instance_info.prefix.clone());
  Some((instance_info, instance_atom))
}

/// Select the concrete instance for a (resolved) class-param meta and tie
/// its declared type arguments to the call's own class-param metas —
/// the exact selection + type-arg unification
/// `try_resolve_class_method_inner` performs after its argument loop,
/// extracted so it can ALSO run mid-loop, as soon as an argument pins
/// the class param (see the loop's own early-selection block): a bare
/// literal in a LATER argument can only retag to the instance's width
/// if the instance's other param metas are pinned BEFORE that argument
/// is desugared (`x + 1` with x : U8 — arg 0 pins the class param, this
/// pins `B := U8`, and arg 1's desugar then sees the concrete `U8`).
///
/// - `Ok(Some((info, atom)))`: an instance was selected and its
///   path-headed type arguments unified with the call's metas.
/// - `Ok(None)`: the class param is not (yet) a concrete head, its
///   path has no registered instance, or the instance's own type
///   arguments aren't path-headed (a `List A`-style spine — those pin
///   through the constraint machinery instead, unchanged). Defers to
///   the post-loop handling (the D5 bound-dictionary branch, or the
///   ordinary no-instance abort).
/// - `Err(())`: a type-arg unification failed — the single-slot
///   instance table handed out an instance this call cannot use. The
///   same failure the post-loop unification would report, just
///   earlier; unification is monotone, so no later argument could
///   have repaired it — the caller aborts the whole resolution.
fn select_instance_for_call(
  mctx: &mut MetaContext,
  atom_paths: &AtomPathMap,
  structs: &StructFields,
  known_instances: &KnownInstances,
  info: &ClassMethodInfo,
  named_metas: &Map<Identifier, crate::core_term::MetaId>,
  class_meta: crate::core_term::MetaId,
) -> Result<Option<(KnownInstanceInfo, Atom)>, ()> {
  let forced = force(mctx, CoreTerm::Meta(class_meta)).into_stripped_ctx();
  let Some(concrete_atom) = head_atom_of(mctx, &forced) else {
    return Ok(None);
  };
  // A head with no registered path is a still-abstract type variable
  // (`A` inside `def f [Add A] ...`): only a bridge can answer it, with
  // its constraint's dictionary coming from the caller's own scope.
  let direct = atom_paths
    .get(&concrete_atom)
    .or_else(|| structs.inductive_paths.get(&concrete_atom))
    .and_then(|concrete_path| {
      known_instances.get(&(info.class_path.clone(), concrete_path.clone()))
    })
    .cloned();
  let Some(instance_info) = direct else {
    return select_bridge_instance(mctx, known_instances, info, named_metas);
  };
  for (param_name, instance_arg) in info.class_param_names.iter().zip(instance_info.args.iter()) {
    let Some(&param_meta) = named_metas.get(param_name) else {
      continue;
    };
    let Some(arg_core) = instance_arg_path_term(instance_arg, mctx) else {
      continue;
    };
    unify(mctx, &CoreTerm::Meta(param_meta), &arg_core).map_err(|_| ())?;
  }
  let instance_atom = mctx.intern(instance_info.prefix.clone());
  Ok(Some((instance_info, instance_atom)))
}

/// The class's SYMMETRIC BRIDGE (`instance [Add A] HAdd A A A`), when it
/// has one — the fallback `select_instance_for_call` takes once the direct
/// `(class, head)` lookup misses. Ties the call's class-param metas
/// together the way the bridge's own variables do (`A A A`: all three
/// params become one type), which is what lets a bare literal in a later
/// argument retag to the first argument's width exactly as a per-type
/// instance would have. Same `Ok(None)`/`Err(())` contract as
/// `select_instance_for_call`: no bridge defers, a param already pinned
/// to something the pattern contradicts (`HAdd I64 U8 _`) aborts. The
/// bridge's own constraint dictionaries are resolved afterwards, by
/// `resolve_bridge_dict_args`.
fn select_bridge_instance(
  mctx: &mut MetaContext,
  known_instances: &KnownInstances,
  info: &ClassMethodInfo,
  named_metas: &Map<Identifier, crate::core_term::MetaId>,
) -> Result<Option<(KnownInstanceInfo, Atom)>, ()> {
  let Some(instance_info) = known_instances
    .get(&(info.class_path.clone(), bridge_instance_key()))
    .cloned()
  else {
    return Ok(None);
  };
  tie_bridge_params(mctx, info, named_metas, &instance_info.bridge_vars)?;
  let instance_atom = mctx.intern(instance_info.prefix.clone());
  Ok(Some((instance_info, instance_atom)))
}

/// Unify every pair of the call's class-param metas whose bridge
/// variables coincide (`HAdd A A A`: `B := A`, `C := A`).
fn tie_bridge_params(
  mctx: &mut MetaContext,
  info: &ClassMethodInfo,
  named_metas: &Map<Identifier, crate::core_term::MetaId>,
  bridge_vars: &[Identifier],
) -> Result<(), ()> {
  let mut first_meta: Map<Identifier, crate::core_term::MetaId> = Map::new();
  for (param_name, var) in info.class_param_names.iter().zip(bridge_vars.iter()) {
    let Some(&param_meta) = named_metas.get(param_name) else {
      continue;
    };
    match first_meta.get(var) {
      Some(&first) => {
        unify(mctx, &CoreTerm::Meta(param_meta), &CoreTerm::Meta(first)).map_err(|_| ())?;
      }
      None => {
        first_meta.insert(var.clone(), param_meta);
      }
    }
  }
  Ok(())
}

/// The dictionaries a selected bridge's method takes — one per
/// constraint its body uses (`[Add A]` for `HAdd A A A`'s `add`). Each
/// constraint's variable names a position in the bridge's arguments; the
/// call's class param at that position is the type the dictionary is
/// for. A REGISTERED instance for that type wins (`Add U8`); only a type
/// with none — a still-abstract variable of the enclosing def — takes
/// the caller's bound dictionary (`def f [Add A]`'s own). The order
/// matters: `resolve_constraint_dict` would hand a bound `[Add A]`
/// dictionary to an `I64` addition inside that same def. `None` when any
/// constraint resolves neither way; the call is then left unresolved,
/// exactly as when no instance matched at all.
#[allow(clippy::too_many_arguments)]
fn resolve_bridge_dict_args(
  mctx: &mut MetaContext,
  structs: &StructFields,
  atom_paths: &AtomPathMap,
  known_instances: &KnownInstances,
  dict_scope: &DictScope,
  constraints: &[TypeConstraint],
  info: &ClassMethodInfo,
  instance_info: &KnownInstanceInfo,
  named_metas: &Map<Identifier, crate::core_term::MetaId>,
) -> Option<Vec<CoreTerm>> {
  let mut dicts = Vec::with_capacity(constraints.len());
  for constraint in constraints {
    let [var] = constraint.vars().as_slice() else {
      return None;
    };
    let pos = instance_info.bridge_vars.iter().position(|v| v == var)?;
    let param_meta = *named_metas.get(info.class_param_names.get(pos)?)?;
    let ty = force(mctx, CoreTerm::Meta(param_meta)).into_stripped_ctx();
    let class = GlobalRef::Local(constraint.class().clone());
    let registered = head_atom_of(mctx, &ty)
      .and_then(|atom| {
        atom_paths
          .get(&atom)
          .or_else(|| structs.inductive_paths.get(&atom))
      })
      .and_then(|path| known_instances.get(&(class.clone(), path.clone())));
    let dict = match registered {
      // A constrained instance (`Add (Vec A)`) would need its own
      // dictionaries threaded through; none of the symmetric instances
      // the bridges serve has one, so that shape stays unresolved
      // rather than guessed.
      Some(instance) if instance.constraints.is_empty() => {
        CoreTerm::Free(mctx.intern(instance.prefix.clone()))
      }
      Some(_) => return None,
      None => CoreTerm::Free(*dict_scope.get(&class)?),
    };
    dicts.push(dict);
  }
  Some(dicts)
}

/// Resolve one class-method call to a concrete dictionary projection —
/// the transactional wrapper around `try_resolve_class_method_inner`.
/// A resolution that aborts (`None`) may have already recorded match
/// resolutions of its own (a redone speculative arg's splice, a later
/// arg's captures, its own dictionary projection); the caller discards
/// the resolution's rewritten TERM on the same abort, so those queue
/// entries would be left with no corresponding term nodes and a later
/// lowering would pop one at the wrong node
/// (`MatchTraversalMismatch` — the leak behind
/// `eval_core_program_left_nested_operator_chain_resolves_outer_class_call`).
/// Truncating the queue back to its entry length on every abort makes
/// the whole resolution all-or-nothing.
#[allow(clippy::too_many_arguments)]
fn try_resolve_class_method(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  atom_paths: &mut AtomPathMap,
  known_class_methods: &KnownClassMethods,
  known_instances: &KnownInstances,
  dict_scope: &DictScope,
  info: &ClassMethodInfo,
  method_typ: &CoreTerm,
  spine_args: &[&CoreTerm],
  expected: Option<&CoreTerm>,
) -> Option<CoreTerm> {
  let queue_len_at_entry = mctx.match_resolutions_len();
  let out = try_resolve_class_method_inner(
    mctx,
    ctx,
    structs,
    atom_paths,
    known_class_methods,
    known_instances,
    dict_scope,
    info,
    method_typ,
    spine_args,
    expected,
  );
  if out.is_none() {
    mctx.truncate_match_resolutions(queue_len_at_entry);
  }
  out
}

/// A raw instance type argument (`instance HMul I64 I64 I64`'s `I64`)
/// as a concrete `CoreTerm`, for unifying with a call's class-param
/// meta — ONLY when the argument is path-headed (a bare name path:
/// every per-type instance's shape), mirroring `term_head_path`'s own
/// `Var` cases. An application spine (`List A` in `instance [Show A]
/// Show (List A)`) or any other spelling returns `None`: those
/// instances pin their params through the constraint machinery
/// (`resolve_instance_dict_args`) instead, and translating their
/// instance-local variables would need the instance's own scope, which
/// the call site doesn't have.
fn instance_arg_path_term(t: &crate::term::Term, mctx: &mut MetaContext) -> Option<CoreTerm> {
  let crate::term::Term::Var { name } = t else {
    return None;
  };
  let path = match name {
    crate::term::NameRef::Qn(qn) => GlobalRef::Qualified((**qn).clone()),
    crate::term::NameRef::Id(id) => GlobalRef::Local(NamePath::single(id.clone())),
    crate::term::NameRef::Np(np) => GlobalRef::Local(np.clone()),
    _ => return None,
  };
  Some(CoreTerm::Free(mctx.intern(path)))
}

/// Attempt to resolve a class-method call site (`head`'s spine,
/// `spine_args` in application order) to a concrete instance — the
/// `CoreTerm`-level analogue of the OLD checker's own
/// `Scope::resolve_class_method_with_constraints`
/// (`term/module.rs`), minus its full `InstanceKey` structural matching
/// (see `KnownInstances`'s doc comment for the narrower scope this
/// covers). Manually instantiates the method's own (already-elaborated)
/// `Forall`-wrapped signature with fresh metas (tracking which meta
/// belongs to the class's own declared type parameter via
/// `instantiate_foralls_tracked`), then `check`s each spine argument
/// against its corresponding `Pi`-arg type in turn — binding metas,
/// including the class-param one, exactly as real application checking
/// would (this is genuinely redundant work — `check_one_def_new` already
/// checked this whole term once — but the metas that binding produced
/// were never persisted anywhere this pass can read, so redoing it is
/// the only way to recover which concrete type the call resolved to).
/// Once every argument's consumed, reads back what the class-param meta
/// resolved to and looks up the matching instance.
///
/// After the last spine argument is consumed, if the class-param meta is
/// STILL unbound, this also tries unifying whatever's left of the
/// method's own (possibly further-instantiated) type against `expected`
/// — needed for a class method with NO explicit parameters at all (e.g.
/// `Map.empty : M K V`, a bare value, not a function) where the
/// constraint is only ever determined by the ambient expected type (a
/// `let x : HashMap I64 String := Map.empty in ...`'s own annotation),
/// never by any argument.
///
/// Returns `None` (leaving the call site unresolved, exactly as if this
/// pass didn't exist) whenever: fewer arguments are applied here than
/// the method's own arity (nothing to read the class param off yet —
/// `eval.rs`'s own runtime dispatch may still resolve it once more
/// arguments are supplied, or it's genuinely a still-polymorphic use
/// needing a real runtime dictionary, out of scope here); the class-param
/// meta stays unbound even after that (same reason); or `known_instances`
/// has no matching entry (no known instance for the concrete type, or its
/// narrower single-arg-head matching didn't cover this instance's own
/// shape).
#[allow(clippy::too_many_arguments)]
fn try_resolve_class_method_inner(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  atom_paths: &mut AtomPathMap,
  known_class_methods: &KnownClassMethods,
  known_instances: &KnownInstances,
  dict_scope: &DictScope,
  info: &ClassMethodInfo,
  method_typ: &CoreTerm,
  spine_args: &[&CoreTerm],
  expected: Option<&CoreTerm>,
) -> Option<CoreTerm> {
  // Recorded before ANY of this call's own processing -- the position
  // this call's own captures (both directly-captured non-speculative
  // args and the redone-speculative-prefix splice below) belong
  // relative to, regardless of how much a preceding SIBLING call (e.g.
  // another class-method call earlier in the same `let` chain) already
  // added to the very same live queue. See `splice_match_resolutions`'s
  // own doc comment for the bug this fixes.
  let queue_len_at_entry = mctx.match_resolutions_len();
  let (mut residual, named_metas) = instantiate_foralls_tracked(mctx, method_typ);
  let class_meta = *named_metas.get(&info.class_param_name)?;
  // The instance selected EARLY — as soon as an argument pins the
  // class param (always BEFORE any argument is desugared; see the
  // pre-pass loop below for where the selection runs), or up front by
  // the result-position pre-selection inside the peek below — carried
  // through to the post-loop dictionary projection so the selection
  // runs at most once per resolution.
  let mut early_instance: Option<(KnownInstanceInfo, Atom)> = None;
  // Peek at the method's final return type (peeling exactly `spine_args.len()`
  // Pi layers with placeholder metas, NOT the real args — class methods'
  // types are non-dependent on their term arguments, only on the type-level
  // metas already fixed above, so this is safe) and unify it against
  // `expected` (when known) BEFORE processing any args below. This mirrors
  // ordinary bidirectional checking pushing an expected type in from the
  // return type first: for `op_table : List OpEntry := [e1, ..., en]`,
  // `expected` (`List OpEntry`) pins `class_meta` (`FromListLiteral`'s `L`)
  // to `List` immediately, so EVERY arg below sees an already-resolved
  // `class_meta` and the "was it unresolved when this arg was desugared"
  // check further down correctly finds nothing left to redo. Without this,
  // `class_meta` would only ever get pinned from `expected` AFTER the loop
  // (see below) — always "too late" from every arg's own point of view —
  // forcing a full, unconditional re-desugar of every arg regardless of
  // whether anything actually changed (the O(2^n) list-literal blowup this
  // function's `arg_ds` cache exists to avoid).
  if let Some(expected) = expected {
    let mut peek = residual.clone().into_stripped_ctx();
    for _ in spine_args {
      let CoreTerm::Pi { ret, .. } = peek else {
        break;
      };
      let placeholder = mctx.fresh_meta(CoreTerm::Hole);
      peek = force(mctx, open_with(&ret, &CoreTerm::Meta(placeholder))).into_stripped_ctx();
    }
    let _ = unify(mctx, &peek, expected);
    // RESULT-POSITION PRE-SELECTION (see
    // `select_instance_by_result_position`'s own doc comment for the
    // full rationale): when the peek's result is itself a bare
    // class-param meta AND the unify just pinned it to a concrete
    // path-headed type, select the instance by that result position
    // right now — before the pre-pass below pins anything from the
    // arguments' own defaults. `peek` (pre-unify) identifies WHICH
    // class param the result is; forcing it AFTER the unify reads the
    // pin back. A result that isn't a bare meta (an applied type like
    // `Monad.bind`'s `M B`, a concrete `Free` like `Show.show`'s
    // `String`, or a dependent result mentioning a peel placeholder)
    // skips this entirely and keeps the ordinary first-arg flow.
    if let CoreTerm::Meta(result_meta) = peek.clone().into_stripped_ctx()
      && let Some((result_param, _)) = named_metas.iter().find(|&(_, &meta)| meta == result_meta)
      && let Some(result_idx) = info
        .class_param_names
        .iter()
        .position(|param| param == result_param)
      && let CoreTerm::Free(result_atom) = force(mctx, peek.clone()).into_stripped_ctx()
      && let Some(result_path) = atom_paths
        .get(&result_atom)
        .or_else(|| structs.inductive_paths.get(&result_atom))
      && let Some(pair) = select_instance_by_result_position(
        mctx,
        atom_paths,
        structs,
        known_instances,
        info,
        &named_metas,
        result_idx,
        result_path,
        result_atom,
      )
    {
      early_instance = Some(pair);
    }
  }
  // META-PINNING PRE-PASS: check every RAW, undesugared arg against its
  // param type — best-effort, never fatal — BEFORE the desugar loop
  // below, so that every meta an ARG'S OWN type can pin is pinned
  // before ANY arg is desugared. Peel the method's Pi chain the same
  // way the peek above does (safe for the reason its doc comment
  // states: class methods' types are non-dependent on their term
  // arguments, so no param type ever mentions a term binder of a Pi
  // peeled before it); the param types keep the SAME meta atoms as
  // `residual`'s own chain (cloning a `Meta` keeps its atom id), so a
  // pin made here is a pin the loop below would make anyway — just
  // earlier and in a better order.
  //
  // Why the order matters: the loop below desugars NON-speculative
  // args (class meta already resolved, e.g. by the peek) exactly once
  // and never redoes them. If a LATER arg is what pins a method type
  // param — `Comonad.extend (fn a => Id.run a + 1) (Id.id 41)`, where
  // the lambda (arg 0) desugars while the method's `A` is still bare
  // and only `Id.id 41` (arg 1) pins it to `I64` — then a
  // class-method call nested in the EARLIER arg (`HAdd.add` in the
  // lambda body, now that `+` is a heterogeneous dispatch) resolves
  // with `A` unresolved, finds no instance, and survives as a bare
  // global reference to the evaluator: `unresolved global: HAdd.add`.
  // (`HMul` had the identical latent failure; the retarget merely
  // exposed it.) Checking the args here first pins `A` (and any other
  // later-pinned param meta) before arg 0's one-and-only desugar, so
  // the nested call resolves against `I64`. `check` is the cheap path
  // the loop itself already trusts for pinning — it never re-enters
  // this resolution machinery, so this pre-pass cannot recurse; a
  // failed `check` here is ignored, leaving the loop below to fail on
  // the same arg exactly as it would have without the pre-pass.
  {
    let mut peek = residual.clone().into_stripped_ctx();
    let mut param_tys: Vec<CoreTerm> = Vec::with_capacity(spine_args.len());
    for _ in spine_args {
      let CoreTerm::Pi { arg, ret, .. } = peek else {
        break;
      };
      param_tys.push((*arg).clone());
      let placeholder = mctx.fresh_meta(CoreTerm::Hole);
      peek = force(mctx, open_with(&ret, &CoreTerm::Meta(placeholder))).into_stripped_ctx();
    }
    for (i, &arg) in spine_args.iter().enumerate() {
      if let Some(param_ty) = param_tys.get(i) {
        let _ = check(mctx, ctx, structs, arg, param_ty);
      }
      // EARLY INSTANCE SELECTION, interleaved with the pre-pass's own
      // arg checks: the moment an argument's check has pinned the
      // class param, select the instance and tie its declared type
      // arguments to this call's metas — BEFORE any LATER argument's
      // check runs, let alone any desugar. This ordering is the whole
      // point: a later bare literal's own check would pin its param
      // meta to the default `I64` (`x + 1` with x : U8 pins `B := I64`
      // without this), which then contradicts the chosen homogeneous
      // instance's `B := U8` and aborts the resolution — the
      // pre-retag pipeline's silent fall-through to a partial
      // resolution. With the instance's pins in place first, the
      // literal's check sees the CONCRETE `U8` and the literal-retag
      // validation fires (`check`'s own `Lit` arm); the desugar loop
      // below then retags it for real. A selection failure (`Err`) is
      // the same type-arg mismatch the post-loop unification would
      // report (monotone unification — no later arg repairs it);
      // `Ok(None)` defers to the loop's own early-selection fallback
      // (the class meta may resolve mid-loop via a speculative arg)
      // and ultimately the post-loop handling.
      if early_instance.is_none() && head_atom_of(mctx, &CoreTerm::Meta(class_meta)).is_some() {
        match select_instance_for_call(
          mctx,
          atom_paths,
          structs,
          known_instances,
          info,
          &named_metas,
          class_meta,
        ) {
          Ok(Some(pair)) => early_instance = Some(pair),
          Ok(None) => {}
          Err(()) => return None,
        }
      }
    }
  }
  let mut arg_tys: Vec<CoreTerm> = Vec::with_capacity(spine_args.len());
  let mut arg_ds: Vec<CoreTerm> = Vec::with_capacity(spine_args.len());
  // Indices of args processed while `class_meta` was still unresolved —
  // desugared below with capture SUPPRESSED (a dry run, for type
  // information only; see the loop) and redone for real, in order,
  // once `class_meta` is as resolved as it'll ever be (right after this
  // loop). Always a PREFIX of `0..spine_args.len()`: unification only
  // ever moves a meta from unresolved to resolved, never back, so once
  // some arg's own `check` pins `class_meta`, every later arg sees it
  // already resolved — never captured normally.
  //
  // Why a dry run at all, rather than just doing every arg for real
  // once and living with a possibly-stale result: for `Default.default
  // == 0i64` (`BEq.beq Default.default 0i64`), `class_meta` (`BEq`'s
  // `A`) is still bare while `Default.default` (arg 1) is desugared —
  // nothing pins it down until `0i64` (arg 2) is checked a moment
  // later. Only arg 2's processing gives `class_meta` a concrete value;
  // re-desugaring arg 1 with that now-known type is what lets
  // `Default.default` resolve to `Default I64`, not a bare, unresolved
  // dictionary reference. Suppressing capture during the dry run (via
  // `without_match_capture`) rather than just letting it capture
  // normally matters because a dry-run arg can itself be a nested
  // class-method call (a list literal's own `cons`/`cons`/.../`empty`
  // chain, or — the concrete bug this fixes — `fn acc x => acc + x`'s
  // own `HAdd.add`) whose resolution would otherwise land in the queue
  // at the WRONG point (and, if the redo below re-captured it too, a
  // second time) — see `speculative`'s own redo-and-splice, right after
  // this loop, for where the REAL capture happens instead.
  let mut speculative: Vec<usize> = Vec::new();
  for (i, &arg) in spine_args.iter().enumerate() {
    // EARLY INSTANCE SELECTION: the moment an earlier argument has
    // pinned the class param, select the instance and tie its
    // declared type arguments to this call's metas — BEFORE the
    // remaining arguments are desugared. This is what lets a bare
    // literal in a later argument retag to the instance's width
    // (`x + 1` with x : U8: arg 0 pins the class param, this pins
    // `B := U8`, and arg 1's desugar then retags `1` to `U8`); without
    // it, arg 1's own check pins `B := I64` first, the post-loop
    // unification aborts the resolution, and the generic fallback
    // resolves only the partial application — leaving the literal
    // I64-tagged in a U8 slot forever (the silent-wrap t6 shape).
    // Purely an ordering change: the pinned values are exactly the
    // ones the post-loop unification would pin anyway, and a failure
    // here (`Err`) is the same failure that unification would report
    // after the loop — unification is monotone, no later argument
    // could repair it. A defer (`Ok(None)`) leaves the post-loop
    // handling (D5 bound dict, or the ordinary abort) in charge.
    if early_instance.is_none() && head_atom_of(mctx, &CoreTerm::Meta(class_meta)).is_some() {
      match select_instance_for_call(
        mctx,
        atom_paths,
        structs,
        known_instances,
        info,
        &named_metas,
        class_meta,
      ) {
        Ok(Some(pair)) => early_instance = Some(pair),
        Ok(None) => {}
        Err(()) => return None,
      }
    }
    let CoreTerm::Pi {
      arg: arg_ty, ret, ..
    } = residual.into_stripped_ctx()
    else {
      return None;
    };
    let class_meta_unresolved_before = head_atom_of(mctx, &CoreTerm::Meta(class_meta)).is_none();
    // Two-tier: try the cheap path first (just `check` the RAW,
    // undesugared `arg` — sufficient to pin `class_meta` whenever `arg`
    // is already a concretely-typed value with no nested class-method
    // call of its own needing resolution, the overwhelmingly common case
    // for an ordinary chain like `Show.show`/`Append.append`). Only fall
    // back to the full recursive `desugar_struct_literals` dry run when
    // that's NOT enough — this is what avoids the O(2^depth) blowup a
    // previous version of this function had (recursively, redundantly
    // re-desugaring every nested class-method call inside every
    // speculative argument, purely to throw the result away): `check`
    // alone costs O(|arg|) and, critically, never re-enters this whole
    // class-method-resolution machinery the way a full desugar does.
    //
    // The fallback exists because `check` (which never resolves class
    // methods, only `desugar_struct_literals` does) can leave `arg`'s
    // inferred type built from a still-bare, never-defaulted meta when
    // `arg` itself contains a nested, still-unresolved class-method call
    // — e.g. `[1, 2, 3]` parses straight to `FromListLiteral.cons`/
    // `.empty` (`parser.rs`'s list-literal grammar), and `FromListLiteral`'s
    // own type param (`L`, defaulting to `List`) only gets defaulted via
    // `try_resolve_class_method`'s own "last resort" step below, which
    // only runs when `desugar_struct_literals` actually visits that call.
    // Skipping the fallback entirely for such cases would leave `class_meta`
    // bound to a type containing that live, unresolved nested meta instead
    // of a concrete one (`List I64` rather than `Meta(L) I64`) — the exact
    // bug behind `BEq.beq [1, 2, 3] [1, 2, 3]` needing this fallback path
    // to reach the real `List` instance rather than the evaluator's
    // runtime dispatch fallback.
    let arg_d = if class_meta_unresolved_before {
      speculative.push(i);
      check(mctx, ctx, structs, arg, &arg_ty).ok()?;
      if head_atom_of(mctx, &CoreTerm::Meta(class_meta)).is_none() {
        // Cheap path didn't pin `class_meta` — fall back to the full
        // recursive desugar (captures still suppressed: this is still a
        // dry run whose VALUE gets thrown away, overwritten by the real
        // redo below once `class_meta` is resolved).
        mctx.without_match_capture(|mctx| {
          desugar_struct_literals(
            mctx,
            ctx,
            structs,
            atom_paths,
            known_class_methods,
            known_instances,
            dict_scope,
            arg,
            Some(&arg_ty),
          )
        })
      } else {
        // Inert placeholder — unconditionally overwritten by the redo
        // below for every index in `speculative`; only used in the
        // meantime for `open_with(&ret, &arg_d)` just below, which is
        // safe since no class method actually declared in this codebase
        // has a return type depending on an earlier argument's runtime
        // VALUE, only on type-level metas (see this function's own doc
        // comment).
        (*arg).clone()
      }
    } else {
      let arg_d = desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        arg,
        Some(&arg_ty),
      );
      // `check`'s own generic Match-arm (built for ordinary, user-written
      // matches, not `project_dict_field`'s synthesized single-case
      // dictionary-projection `Match`) doesn't substitute a projected
      // field's type correctly for one of these, and can misinfer the
      // class atom itself (`Show`) as the projected value's type instead
      // of the field's real type (`A -> String`) — a real, previously-
      // uncaught bug that turned an already-correctly-resolved `arg_d`
      // into a spurious `Err`, which used to unconditionally abort this
      // WHOLE call (`.ok()?`) and force `desugar_struct_literals`'s own
      // caller down the generic fun-then-arg `App` fallback instead of the
      // class-method-call-site arm just above it — which re-resolves (and
      // re-records) the SAME call a second time in the WRONG order (self
      // before its own arg, rather than args-before-self), desyncing
      // `lower_core_ir.rs`'s later traversal (`MatchTraversalMismatch`).
      // Confirmed via live tracing on `lang/module.mo`'s
      // `show_loaded_modules`. Narrowly ignore `check`'s verdict ONLY for
      // this one shape (`arg_d` is itself such a projection spine) —
      // unconditionally ignoring it regressed 70+ other corpus tests, so
      // `check`'s failure genuinely does catch real problems for every
      // OTHER shape and must stay fatal there.
      // A bare `Free` arg this desugar just rewrote through D4's
      // bare-`Free` arm comes back with its dictionaries explicitly
      // APPLIED (`App(def, dict, ...)`), a shape `check` cannot type:
      // `instantiate_foralls` auto-instantiates leading dictionary
      // `Pi`s (the checker's model is that dictionaries are invisible
      // at call sites), so the explicitly-applied dict reads as one
      // argument too many and `expect_pi` fails on the def's RESULT
      // type (`ExpectedFunctionType`). Check the RAW bare `Free`
      // instead — same head, its type instantiates the same way — and
      // keep `arg_d` (dict applied) as the result term: D4's own
      // peek-unify and dictionary resolution already validated the
      // dict choice against this very `arg_ty` (`expected`), so the
      // types are sound; only the term needed the rewrite. Every other
      // shape (spines, lambdas, literals) still checks `arg_d` first —
      // the desugaring changed the term there, and `check`'s verdict on
      // the rewritten form is load-bearing (see the projection-spine
      // case below) — but falls back to the raw arg when that check
      // fails: the same invisible-dict model makes `check` unable to
      // type ANY explicitly-applied dictionary the desugar inserted
      // (D4's rewrite inside a lambda body, or a nested class-method
      // call resolved with its own per-method dict args — e.g. the
      // `fn sz => Monad.pure sz` continuation of a do-block over
      // `Monad (TuiT M I I)`), so an arg_d failure there is the
      // checker's model showing, not a bad rewrite. The raw arg is the
      // exact term the original module check already validated and
      // pins the same metas; the rewrite's own types were validated by
      // the resolution itself (the peek-unify against `expected` above,
      // and every dict chosen from metas pinned by these very args).
      // Only when the raw arg ALSO fails — a genuinely ill-typed
      // argument — does resolution bail. Checking arg_d first (rather
      // than raw always) still matters: a wrong-instance rewrite that
      // checks ill keeps resolution from completing on garbage.
      let to_check = if matches!(arg.strip_ctx(), CoreTerm::Free(_)) {
        arg
      } else {
        &arg_d
      };
      if is_dict_projection_spine(&arg_d) {
        let _ = check(mctx, ctx, structs, to_check, &arg_ty);
      } else if check(mctx, ctx, structs, to_check, &arg_ty).is_err() {
        if check(mctx, ctx, structs, arg, &arg_ty).is_err() {
          return None;
        }
      }
      arg_d
    };
    residual = force(mctx, open_with(&ret, &arg_d)).into_stripped_ctx();
    arg_tys.push(*arg_ty);
    arg_ds.push(arg_d);
  }
  if head_atom_of(mctx, &CoreTerm::Meta(class_meta)).is_none()
    && let Some(expected) = expected
  {
    let _ = unify(mctx, &residual, expected);
  }
  // Last resort: the class param is still a bare, unresolved meta (no
  // argument's own inferred type pinned it down, and no surrounding
  // `expected` did either — the common shape for `[1, 2, 3]`, desugared
  // to `FromListLiteral.cons`/`.empty` with nothing around it annotating
  // which `L` to use) — fall back to the class's own declared default
  // (`class FromListLiteral (L : Type -> Type := List)`), exactly as an
  // unspecified generic parameter with a default is meant to resolve.
  if head_atom_of(mctx, &CoreTerm::Meta(class_meta)).is_none()
    && let Some(default_path) = info.default_type.clone()
  {
    let default_atom = mctx.intern(default_path);
    let _ = unify(
      mctx,
      &CoreTerm::Meta(class_meta),
      &CoreTerm::Free(default_atom),
    );
  }
  // Redo every speculatively-desugared (dry-run, capture-suppressed) arg
  // for real, now that `class_meta` is as resolved as it'll ever be —
  // capturing into a scratch buffer rather than the live queue directly,
  // since these captures belong BEFORE this call's own dictionary
  // projection (captured below, via `project_dict_field`) and before
  // any later, already-resolved sibling arg's own (already correctly
  // positioned) captures — appending them to the live queue here, after
  // the fact, would put them in exactly the wrong place. Spliced at
  // `queue_len_at_entry`, not the queue's front — a PRECEDING sibling
  // class-method call (e.g. an earlier `let`-bound call in the same
  // chain) may already have added its own, correctly-positioned entries
  // before this call ever started; splicing at 0 would incorrectly shove
  // this call's own entries ahead of that unrelated, already-settled
  // work. See `splice_match_resolutions`'s own doc comment.
  if !speculative.is_empty() {
    let (redone, buffer) = mctx.capture_match_resolutions_into_buffer(|mctx| {
      speculative
        .iter()
        .map(|&i| {
          desugar_struct_literals(
            mctx,
            ctx,
            structs,
            atom_paths,
            known_class_methods,
            known_instances,
            dict_scope,
            spine_args[i],
            Some(&arg_tys[i]),
          )
        })
        .collect::<Vec<_>>()
    });
    for (&i, arg_d) in speculative.iter().zip(redone) {
      arg_ds[i] = arg_d;
    }
    mctx.splice_match_resolutions(queue_len_at_entry, buffer);
  }
  let forced_class_meta = force(mctx, CoreTerm::Meta(class_meta)).into_stripped_ctx();
  // A class-method reference no longer gets rewritten to a different
  // global (`instance-BEq-List.beq`, resolved through the OLD, entirely
  // separate `Module::get_def_refs` per-instance-method registration,
  // which never runs through this checker's own `Con`-based dictionaries
  // at all) — it resolves via ordinary struct-field projection on a
  // dictionary `Con` instead: either one already bound in scope (D5 —
  // ONLY when the class param resolved to a still-abstract, BARE type
  // variable, e.g. `BEq A` inside `BEq (List A)`'s own `beq` — a bare
  // `Free` never has instance-level constraints of its own to thread, so
  // `dict_scope`'s entry is used as-is), or one resolved to a concrete
  // instance (below — when the class param resolved to a CONCRETE or
  // APPLIED type, e.g. `BEq (List I64)` at a monomorphic call site, or
  // `BEq (List A)` recursing into itself from inside its own `beq`, where
  // `A` is bare but the class param here is `List A`, not `A` itself —
  // critically NOT the same shape as `BEq A` even though both mention
  // "A", so it must NOT reuse `beq`'s own bound dictionary — that bug is
  // exactly why this distinguishes "class param is a bare Free" from
  // "class param is anything else" instead of keying purely on class
  // name the way an earlier, incorrect version of this function did).
  let mut result = if let CoreTerm::Free(_) = forced_class_meta
    && let Some(&dict_atom) = dict_scope.get(&info.class_path)
  {
    project_dict_field(
      mctx,
      structs,
      &info.class_path,
      &info.method_name,
      dict_atom,
    )?
  } else {
    // The instance selection + type-arg unification this branch used to
    // inline — now shared with the loop's EARLY selection (see the
    // loop's own block for why it runs mid-loop at all): if the loop
    // already selected (the class param resolved before the last
    // argument was consumed), reuse it; otherwise this is the
    // ordinary post-loop selection, identical to the old inline code.
    // Every `Ok(None)`/`Err` defer-or-abort case here matches an
    // abort this branch has always performed (`?` on
    // `head_atom_of`/the path lookups/`looked_up`, and the
    // unification failure — see `select_instance_for_call`).
    let (instance_info, instance_atom) = match early_instance {
      Some(pair) => pair,
      None => match select_instance_for_call(
        mctx,
        atom_paths,
        structs,
        known_instances,
        info,
        &named_metas,
        class_meta,
      ) {
        Ok(Some(pair)) => pair,
        _ => return None,
      },
    };
    // This method's OWN subset of the instance's constraints (not the
    // flat `instance_info.constraints`, every one of the instance's own
    // declared constraints regardless of whether THIS method's body
    // actually uses it) -- see `KnownInstanceInfo::method_constraints`'s
    // doc comment. A method with no recorded entry (shouldn't normally
    // happen -- every instance method gets one via `collect_known_
    // instances`) needs none, matching an empty constraint list.
    let method_constraints = instance_info
      .method_constraints
      .get(&info.method_name)
      .map(Vec::as_slice)
      .unwrap_or(&[]);
    let dict_args = if instance_info.bridge_vars.is_empty() {
      resolve_instance_dict_args(
        mctx,
        structs,
        atom_paths,
        known_instances,
        dict_scope,
        method_constraints,
        &forced_class_meta,
        &named_metas,
        class_meta,
        &instance_info.constraint_positions,
      )?
    } else {
      resolve_bridge_dict_args(
        mctx,
        structs,
        atom_paths,
        known_instances,
        dict_scope,
        method_constraints,
        info,
        &instance_info,
        &named_metas,
      )?
    };
    let mut result = project_dict_field(
      mctx,
      structs,
      &info.class_path,
      &info.method_name,
      instance_atom,
    )?;
    for dict_arg in dict_args {
      result = CoreTerm::App {
        fun: Box::new(result),
        arg: Box::new(dict_arg),
      };
    }
    result
  };
  // Every arg's final, correctly-captured desugared form is already
  // settled (either captured directly in the main loop, or redone and
  // spliced in above) — just apply them, in order.
  for arg_d in arg_ds {
    result = CoreTerm::App {
      fun: Box::new(result),
      arg: Box::new(arg_d),
    };
  }
  Some(result)
}

/// Whether an instance's own value starts with leading dictionary `Pi`s —
/// D3 elaborates the instance def itself (not just its methods) only when
/// the instance's body references the class, so a constrained instance's
/// registered `constraints` say which dictionaries MIGHT apply, while
/// this says whether the instance VALUE actually takes them. Guards
/// `try_insert_dict_args`'s instance-constraint application: applying
/// dict args to an instance that doesn't take them would mis-arity the
/// value (its methods get their own per-method dict args at their call
/// sites instead — `try_resolve_class_method`'s `method_constraints`).
fn instance_value_takes_dicts(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  instance_atom: Atom,
) -> bool {
  let Some(instance_typ) = ctx.get(&instance_atom) else {
    return false;
  };
  let residual = instantiate_foralls_only(mctx, &instance_typ);
  let CoreTerm::Pi { arg, .. } = residual else {
    return false;
  };
  head_atom_of(mctx, &arg).is_some_and(|class_atom| is_class_atom(structs, class_atom))
}

/// D4: call-site dictionary auto-insertion — the `CoreTerm`-level analogue
/// of `try_resolve_class_method`, but for an ordinary constrained def
/// (`def foo [BOrd A] (x y z : A) : Bool := ...`) rather than a class
/// method reference. `instantiate_foralls` (this file) already knows how
/// to auto-skip `head_atom`'s leading dictionary `Pi`(s) — inserted by
/// `core_check_module.rs`'s D3 elaboration — with fresh metas so
/// type-checking succeeds without the caller supplying them; this
/// function does the OTHER half: recover which concrete instance each
/// skipped dict meta should have resolved to (redoing the instantiate+
/// check-args work, same justification as `try_resolve_class_method` —
/// the metas `check` bound while originally checking this call site were
/// never persisted anywhere this pass can read back) and REWRITE the
/// term, inserting a real `Free(instance_atom)` argument at each
/// dictionary's position — `foo x y z` becomes `foo dict x y z`, an
/// ordinary curried application the evaluator can run as-is; nothing
/// downstream needs to know dictionaries are a distinct kind of
/// parameter.
///
/// Returns `None` (leaving the call site unresolved, exactly as if this
/// pass didn't exist) whenever: `head_atom`'s own type has no leading
/// dictionary `Pi` at all (an ordinary, unconstrained def — the common
/// case); fewer arguments are applied here than needed to pin down a
/// dictionary's own class-param meta (a partial/point-free use — the
/// evaluator's own runtime dispatch has no fallback for this case either,
/// unlike a class method's OLD-checker runtime dispatch, so this is a
/// real, documented gap, not a shortcut); or `known_instances` has no
/// matching entry for the concrete type this call resolved to.
#[allow(clippy::too_many_arguments)]
fn try_insert_dict_args(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  atom_paths: &mut AtomPathMap,
  known_class_methods: &KnownClassMethods,
  known_instances: &KnownInstances,
  dict_scope: &DictScope,
  head_atom: Atom,
  head_typ: &CoreTerm,
  spine_args: &[&CoreTerm],
  expected: Option<&CoreTerm>,
) -> Option<CoreTerm> {
  let mut residual = instantiate_foralls_only(mctx, head_typ);
  let mut dict_slots: Vec<(GlobalRef, CoreTerm)> = Vec::new();
  loop {
    let CoreTerm::Pi { arg, ret, .. } = residual.clone() else {
      break;
    };
    let Some(class_atom) = head_atom_of(mctx, &arg) else {
      break;
    };
    if !is_class_atom(structs, class_atom) {
      break;
    }
    let class_path = atom_paths.get(&class_atom)?.clone();
    dict_slots.push((class_path, *arg.clone()));
    let placeholder = mctx.fresh_meta(*arg);
    residual = force(mctx, open_with(&ret, &CoreTerm::Meta(placeholder))).into_stripped_ctx();
  }
  if dict_slots.is_empty() {
    return None;
  }
  // Mirror `try_resolve_class_method`'s own pre-arg step: peek at the
  // residual return type (peeling exactly `spine_args.len()` `Pi` layers
  // with placeholder metas — the spine's term arguments can't be used
  // here, they haven't been checked yet) and unify it against `expected`
  // (when known) BEFORE the arg loop below. This is what lets a
  // PARTIAL application — zero args at all, a bare `Free` reference to a
  // constrained def whose leading parameters are all dictionaries (see
  // `desugar_struct_literals`'s bare-`Free` arm) — still pin the dict
  // slot's class parameter through its expected type, the only source
  // of type information that shape has.
  if let Some(expected) = expected {
    let mut peek = residual.clone().into_stripped_ctx();
    for _ in spine_args {
      let CoreTerm::Pi { ret, .. } = peek else {
        break;
      };
      let placeholder = mctx.fresh_meta(CoreTerm::Hole);
      peek = force(mctx, open_with(&ret, &CoreTerm::Meta(placeholder))).into_stripped_ctx();
    }
    let _ = unify(mctx, &peek, expected);
  }
  let mut arg_tys: Vec<CoreTerm> = Vec::with_capacity(spine_args.len());
  for &arg in spine_args {
    let CoreTerm::Pi {
      arg: arg_ty, ret, ..
    } = residual.into_stripped_ctx()
    else {
      return None;
    };
    check(mctx, ctx, structs, arg, &arg_ty).ok()?;
    residual = force(mctx, open_with(&ret, arg)).into_stripped_ctx();
    arg_tys.push(*arg_ty);
  }
  let mut result = CoreTerm::Free(head_atom);
  for (class_path, dict_arg_typ) in &dict_slots {
    // D5: a still-polymorphic caller (itself constrained on this SAME
    // class) already has its own bound dictionary in scope — thread that
    // through unchanged rather than trying (and failing) to resolve a
    // concrete instance for a type that's still abstract here. Only when
    // nothing's bound does this fall back to D4's own "resolve the now-
    // concrete type to a registered instance" path.
    let dict_value = match dict_scope.get(class_path) {
      Some(&bound) => CoreTerm::Free(bound),
      None => {
        // The dict slot's own type is the CLASS applied to its (now
        // resolved) parameter — `App(Free(Monad), <M's instantiation>)`.
        // The type an instance is registered under is that PARAMETER
        // (`MockM` — `term_head_path` of the instance's own declared
        // argument), NOT the application's head, which is always the
        // class itself: taking the head here computes the key
        // `(Monad, Monad)`, which can never match any registered
        // instance. (`head_atom_of` of the parameter handles an APPLIED
        // concrete type the same way `try_resolve_class_method` handles
        // `List I64` — the head `List` is what `BEq (List A)` registers
        // under.)
        let forced_dict_typ = force(mctx, dict_arg_typ.clone()).into_stripped_ctx();
        let concrete_typ = match forced_dict_typ {
          CoreTerm::App { arg, .. } => *arg,
          other => other,
        };
        let concrete_atom = head_atom_of(mctx, &concrete_typ)?;
        let concrete_path = atom_paths
          .get(&concrete_atom)
          .or_else(|| structs.inductive_paths.get(&concrete_atom))
          .clone()?;
        let instance_info = known_instances.get(&(class_path.clone(), concrete_path.clone()))?;
        let instance_atom = mctx.intern(instance_info.prefix.clone());
        // A still-generic instance (`instance [Monad M] Monad (TuiT M I I)`)
        // MAY itself be a D3-elaborated constrained def — D3 gives the
        // instance's own value leading dictionary `Pi`s by the same
        // declaration rule every constrained def gets
        // (`elaborate_constrained_type`). When it did, those `Pi`s
        // must be applied here before the value can serve as THIS call's
        // dictionary; when it didn't (an instance whose methods handle
        // the class themselves, each with its own per-method dict args —
        // `try_resolve_class_method`'s `method_constraints` path), the
        // bare `Con` value is the dictionary as-is and applying anything
        // to it would mis-arity it. Resolved with the same machinery
        // the class-method path uses (`resolve_instance_dict_args`),
        // feeding it the dict slot's parameter as the "concrete meta".
        // No method-level named metas exist at an ordinary def call
        // site, so `named_metas` is empty (shape-1 lookups always fail)
        // and the class-meta sentinel is never read — shape-2's
        // spine-positional match is the only path.
        let mut dict_value = CoreTerm::Free(instance_atom);
        if !instance_info.constraints.is_empty()
          && instance_value_takes_dicts(mctx, ctx, structs, instance_atom)
        {
          let constraint_dicts = resolve_instance_dict_args(
            mctx,
            structs,
            atom_paths,
            known_instances,
            dict_scope,
            &instance_info.constraints,
            &concrete_typ,
            &Map::new(),
            MetaId::fresh(),
            &instance_info.constraint_positions,
          )?;
          for dict_arg in constraint_dicts {
            dict_value = CoreTerm::App {
              fun: Box::new(dict_value),
              arg: Box::new(dict_arg),
            };
          }
        }
        dict_value
      }
    };
    result = CoreTerm::App {
      fun: Box::new(result),
      arg: Box::new(dict_value),
    };
  }
  for (&arg, arg_ty) in spine_args.iter().zip(arg_tys.iter()) {
    let arg_d = desugar_struct_literals(
      mctx,
      ctx,
      structs,
      atom_paths,
      known_class_methods,
      known_instances,
      dict_scope,
      arg,
      Some(arg_ty),
    );
    result = CoreTerm::App {
      fun: Box::new(result),
      arg: Box::new(arg_d),
    };
  }
  Some(result)
}

/// Like `instantiate_foralls`, but stops at the FIRST leading dictionary
/// `Pi` instead of skipping past it too — `try_insert_dict_args` needs to
/// inspect those `Pi`s itself (to know how many dictionaries to resolve
/// and in which order), not have them silently consumed the way an
/// ordinary call site wants.
fn instantiate_foralls_only(mctx: &mut MetaContext, typ: &CoreTerm) -> CoreTerm {
  let mut current = force(mctx, typ.clone()).into_stripped_ctx();
  while let CoreTerm::Forall {
    typ: inner_typ,
    body,
    ..
  } = current
  {
    let instantiated = instantiate(mctx, &inner_typ, &body);
    current = force(mctx, instantiated).into_stripped_ctx();
  }
  current
}

// ---------------------------------------------------------------------------
// D5 — bound-dictionary-parameter resolution for still-polymorphic bodies
// ---------------------------------------------------------------------------

/// Which dictionary atom is currently bound, for each class, while
/// `desugar_struct_literals` is recursing through a constrained def's OWN
/// body — an explicit, immutable map extended (never mutated in place) by
/// `desugar_struct_literals`'s own `Lam` arm each time it opens a
/// dictionary parameter, and threaded through every recursive call from
/// there exactly like `ctx`/`atom_paths` already are. A per-def-body-scoped
/// parameter rather than a shared/global table specifically so two
/// unrelated defs in the same module — one constrained on a class, one not
/// — can never see each other's dictionaries: unlike `ctx` (which keeps
/// every atom the whole module has ever registered, since nothing removes
/// an entry once a def's own checking finishes), a `DictScope` starts
/// empty at each def's own top-level `desugar_struct_literals` call and
/// only ever grows by cloning-and-inserting on the way IN to a dictionary
/// `Lam`'s own body — never by mutating a shared instance — so it can't
/// leak entries between sibling defs the way a mutable/global table would.
pub type DictScope = Map<GlobalRef, Atom>;

/// Resolve a class-method reference (`BOrd.lt`) to a field projection on
/// whichever dictionary is currently bound in `dict_scope` for its class —
/// the real "still-polymorphic body" case D3/D4 alone can't handle
/// (there's no concrete instance to look up: the constrained type variable
/// is still abstract here, e.g. inside `def foo {A} [BOrd A] ... := ...
/// BOrd.lt x y ...`). `structs`' field order (declaration order, same order
/// D2 builds an instance's `Con` in) determines which `Bound` index the
/// projection reads — see `lower_core.rs`'s `Literal::Match` lowering
/// (`ctx.push`ing each pattern var in order means the LAST-declared field
/// ends up `Bound(0)`, the innermost/most-recently-opened) for why it's
/// `fields.len() - 1 - idx`, not `idx`, that the projection reads. Returns
/// `None` (letting the caller fall back to `try_resolve_class_method`'s
/// global instance lookup) whenever no dictionary for this class is bound
/// in `dict_scope` at all — the common, fully-monomorphic case.
fn try_resolve_via_bound_dict(
  mctx: &mut MetaContext,
  structs: &StructFields,
  dict_scope: &DictScope,
  info: &ClassMethodInfo,
) -> Option<CoreTerm> {
  let dict_atom = *dict_scope.get(&info.class_path)?;
  project_dict_field(
    mctx,
    structs,
    &info.class_path,
    &info.method_name,
    dict_atom,
  )
}

/// Project `method_name` out of whichever dictionary value `dict_atom`
/// names — a `Match` reading the corresponding field position straight
/// back out, the same shape a dictionary's own `Con` (D2) was built in.
/// `structs`' field order (declaration order, same order D2 builds an
/// instance's `Con` in) determines which `Bound` index the projection
/// reads — see `lower_core.rs`'s `Literal::Match` lowering (`ctx.push`ing
/// each pattern var in order means the LAST-declared field ends up
/// `Bound(0)`, the innermost/most-recently-opened) for why it's
/// `fields.len() - 1 - idx`, not `idx`. Shared by `try_resolve_via_bound_dict`
/// (D5, a dictionary already bound in scope) and `try_resolve_class_method`
/// (below, a dictionary resolved to a concrete instance's own `Con`) — both
/// ultimately need the exact same field-position lookup, whichever atom the
/// dictionary value itself lives under.
fn project_dict_field(
  mctx: &mut MetaContext,
  structs: &StructFields,
  class_path: &GlobalRef,
  method_name: &Identifier,
  dict_atom: Atom,
) -> Option<CoreTerm> {
  let class_atom = mctx.intern(class_path.clone());
  let fields = &structs.structs.get(&class_atom)?.fields;
  let idx = fields.iter().position(|(name, _)| name == method_name)?;
  let bound_index = (fields.len() - 1 - idx) as u32;
  let case_name = class_path.to_flat_name_path().last().clone();
  // Phase 0 capture: this Match's "constructor" name is the class's own
  // name, and the inductive it dispatches on is the class-as-single-
  // constructor-inductive registered under `class_atom` — both already
  // in hand here, no scrutinee-type inference needed (unlike an ordinary
  // `match`/`if`). Captured here rather than in `check`/`infer` since
  // this function *creates* the Match node — see `desugar_struct_literals`'s
  // doc comment for why capture lives in this pass, not the earlier one.
  mctx.record_match_resolution(vec![case_name.clone()], class_atom);
  Some(CoreTerm::Lit(CoreLit::Match {
    scrutinee: Box::new(CoreTerm::Free(dict_atom)),
    cases: vec![CoreMatchCase {
      name: case_name,
      dbgs: vec![DebugName::Anonymous; fields.len()],
      field_pattern: None,
      value: Box::new(CoreTerm::Bound(bound_index)),
    }],
  }))
}

/// Resolve one constraint (`[SomeClass var]`) once its own concrete type
/// (`var_ty`) is known — a bound dictionary already in scope (recursive
/// self-call, e.g. `BEq (List A)`'s own `beq` calling itself on the tail,
/// still needing "BEq A" for the element type — same "bare Free means
/// still-abstract, check what's already bound" logic as
/// `try_resolve_class_method`'s own top-level check), or a registered
/// `known_instances` entry for `var_ty`'s own head. Shared by both of
/// `resolve_instance_dict_args`'s two ways of finding `var_ty` below.
fn resolve_constraint_dict(
  mctx: &mut MetaContext,
  structs: &StructFields,
  atom_paths: &AtomPathMap,
  known_instances: &KnownInstances,
  dict_scope: &DictScope,
  constraint: &TypeConstraint,
  var_ty: &CoreTerm,
) -> Option<CoreTerm> {
  if let CoreTerm::Free(_) = force(mctx, var_ty.clone()).into_stripped_ctx()
    && let Some(&bound) = dict_scope.get(&GlobalRef::Local(constraint.class().clone()))
  {
    return Some(CoreTerm::Free(bound));
  }
  let atom = head_atom_of(mctx, var_ty)?;
  let path = atom_paths
    .get(&atom)
    .or_else(|| structs.inductive_paths.get(&atom))?
    .clone();
  let instance = known_instances.get(&(GlobalRef::Local(constraint.class().clone()), path))?;
  Some(CoreTerm::Free(mctx.intern(instance.prefix.clone())))
}

/// An instance is a def which is a value instance of the class — so a
/// still-generic instance (`instance [BEq A] BEq (List A) {...}`) is a
/// dictionary whose OWN methods each need one leading argument per
/// instance-level constraint, resolved here exactly the way D4's
/// `try_insert_dict_args` resolves an ordinary constrained def's own
/// dictionary parameters. `concrete_meta` is the class param's fully
/// resolved (forced) type, e.g. `List I64`.
///
/// Two different shapes of constrained var, tried in order:
/// 1. A genuinely separate method-level implicit, distinct from the
///    class's own param — e.g. `class Map (M : (K:Type) -> (V:Type) ->
///    Type)` declares `K`/`V` as their own named foralls on `Map.empty`'s
///    type (`M K V`), so `instance [BOrd K] Map BTreeMap`'s `K` has its
///    OWN meta in `named_metas`, already pinned by this call site's own
///    unification against `expected`/its args — completely independent
///    of `concrete_meta` (`BTreeMap`'s own value has no `K`/`V` nested in
///    it at all, unlike case 2 below, so this is the ONLY way `Map`-shaped
///    constraints can ever resolve). Guarded by `var_meta != class_meta`:
///    an instance constraint can (and often does, e.g. `instance [Show A]
///    Show (List A)`) reuse the CLASS's own param name for its own,
///    unrelated, INSTANCE-scoped variable — `named_metas` has only ONE
///    entry per name, so a naive lookup would silently return the class
///    param's own meta (`List I64` as a whole) instead of failing, badly
///    mis-resolving case 2's shape. That's exactly the collision this
///    guard exists to detect and fall through past.
/// 2. Nested inside `concrete_meta`'s own application arguments (`List
///    I64`'s `I64`; `BTreeMap K V`'s `K`/`V` for `instance [BEq K, BEq V]
///    BEq BTreeMap K V`) — the original, narrower mechanism (matching
///    `KnownInstances`' own documented narrower-than-`InstanceKey` scope),
///    for a constraint whose var has no separate method-level meta of its
///    own (the `Show (List A)` shape above). `concrete_meta`'s FULL
///    application spine is unwound once, left to right (`BTreeMap K V` ->
///    `[K, V]`, via `spine_of`), and each constraint takes its OWN
///    positional argument when the counts line up — constraint `i` is
///    declared to constrain the instance template's `i`-th own type
///    argument, so `[BEq K, BEq V]` must resolve `K`'s dict from
///    `args[0]` and `V`'s from `args[1]`, NOT both from the single
///    outermost one (`args.last()`, `V`) an earlier, single-constraint-
///    only version of this function did — that mismatch silently
///    resolved `K`'s own dict using `V`'s concrete type instead, a real
///    bug found running `std/map_tests.mo`'s `BTreeMap`-keyed `BEq`/`Map`
///    instances (2+ constraints on a class param with 2+ own template
///    arguments) through the corpus. Falls back to always using the
///    single outermost argument when the counts DON'T line up (fewer
///    template args than constraints, or vice versa) — safer than
///    guessing a mapping.
///
/// Returns `None` if a constraint resolves via neither shape (no matching
/// registered instance, ...) — same "approximate, don't guess" fallback
/// style as everywhere else in this checker.
#[allow(clippy::too_many_arguments)]
fn resolve_instance_dict_args(
  mctx: &mut MetaContext,
  structs: &StructFields,
  atom_paths: &AtomPathMap,
  known_instances: &KnownInstances,
  dict_scope: &DictScope,
  constraints: &[TypeConstraint],
  concrete_meta: &CoreTerm,
  named_metas: &Map<Identifier, MetaId>,
  class_meta: MetaId,
  constraint_positions: &Map<Identifier, usize>,
) -> Option<Vec<CoreTerm>> {
  if constraints.is_empty() {
    return Some(Vec::new());
  }
  // Unwind `concrete_meta`'s own application spine once, left to right —
  // `App(App(BTreeMap, K), V)` -> `[K, V]` (`spine_of` is defined above
  // in this same file, already used by `try_resolve_class_method`).
  let (_, template_args) = spine_of(concrete_meta);
  let positional = template_args.len() == constraints.len();
  let mut dict_args = Vec::with_capacity(constraints.len());
  for (i, constraint) in constraints.iter().enumerate() {
    let [var_name] = constraint.vars().as_slice() else {
      return None;
    };
    if let Some(&var_meta) = named_metas.get(var_name)
      && var_meta != class_meta
    {
      let var_ty = CoreTerm::Meta(var_meta);
      dict_args.push(resolve_constraint_dict(
        mctx,
        structs,
        atom_paths,
        known_instances,
        dict_scope,
        constraint,
        &var_ty,
      )?);
      continue;
    }
    // Which of the concrete type's spine arguments THIS constraint is
    // about: positionally when the counts line up (the `Show (List A)`
    // shape — one constraint per template argument); otherwise the
    // position recorded from the instance's own declaration
    // (`instance [Monad M] Monad (TuiT M I I)` — one constraint but
    // three template arguments, `M` at position 0), which the
    // counts-based rule cannot express; and only as a last resort the
    // single outermost argument.
    let elem_ty = if positional {
      template_args[i]
    } else if let Some(&pos) = constraint_positions.get(var_name) {
      *template_args.get(pos)?
    } else {
      *template_args.last()?
    };
    dict_args.push(resolve_constraint_dict(
      mctx,
      structs,
      atom_paths,
      known_instances,
      dict_scope,
      constraint,
      elem_ty,
    )?);
  }
  Some(dict_args)
}

/// Companion to `check`, run *after* a successful `check(term, expected)`
/// call — rebuilds `term` with every `Lit(StructLit)` desugared into a
/// `Con`, and every resolvable class-method call site (see
/// `try_resolve_class_method`) rewritten to point at its concrete
/// instance. The evaluator refuses to run a bare `StructLit` (see
/// `eval.rs`'s `StructLiteralNotDesugared`); the OLD checker
/// (`eval/type.rs`'s `type_check_with_env`) does both of these as a
/// side effect of checking, replacing the term it returns, but THIS
/// checker's `check` deliberately never mutates the term it validates
/// (see `raise_core`'s module doc) — so it has to be a separate, explicit
/// pass instead. Mirrors `check`'s own "push expected type inward" shapes
/// (`Lam`, the `App(Lam, _)` let-desugar, `If`, `Match`) closely enough
/// that an un-annotated struct literal (`type_name: None`) resolves its
/// struct exactly the way `check` already resolved it (from `expected`),
/// just not persisted there — while an *explicitly annotated*
/// (`Some(atom)`) struct literal desugars unconditionally, wherever it's
/// found, no `expected` needed. Never errors: `check` already validated
/// `term`, so any struct literal or class-method call this pass can't
/// resolve either wasn't reachable from `check`'s own expected-type
/// threading (a documented known-simplification gap, not new) or
/// genuinely didn't need resolving — left as-is either way, matching
/// this checker's existing "approximate, don't guess" style elsewhere.
#[allow(clippy::too_many_arguments)]
pub fn desugar_struct_literals(
  mctx: &mut MetaContext,
  ctx: &TyCtx,
  structs: &StructFields,
  atom_paths: &mut AtomPathMap,
  known_class_methods: &KnownClassMethods,
  known_instances: &KnownInstances,
  dict_scope: &DictScope,
  term: &CoreTerm,
  expected: Option<&CoreTerm>,
) -> CoreTerm {
  match term {
    // A *bare* class-method reference with no arguments at all (e.g.
    // `Map.empty : M K V` — a value, not a function) — the `App`-spine
    // arm below never sees this shape (it's not wrapped in any `App`),
    // so it needs its own attempt here: the class param can only be
    // determined from `expected` (an empty argument spine), which
    // `try_resolve_class_method` already knows how to do.
    CoreTerm::Free(atom) => {
      let resolved = known_class_methods.get(atom).and_then(|info| {
        try_resolve_via_bound_dict(mctx, structs, dict_scope, info).or_else(|| {
          let method_typ = ctx.get(atom)?;
          try_resolve_class_method(
            mctx,
            ctx,
            structs,
            atom_paths,
            known_class_methods,
            known_instances,
            dict_scope,
            info,
            method_typ,
            &[],
            expected,
          )
        })
      });
      if let Some(resolved) = resolved {
        return resolved;
      }
      // D4 for a BARE reference to an ordinary constrained def whose
      // leading parameters are ALL dictionaries (`TuiT.enter_raw_mode :
      // [Monad M] TuiT M Cooked Raw Unit` — no explicit args, so no `App`
      // spine ever forms at its use sites; passing one unapplied to
      // `TuiT.and_then` is exactly this shape). `try_insert_dict_args`
      // bails early (no dict slots) for the overwhelmingly common
      // unconstrained def, so this costs one `instantiate_foralls_only`
      // per bare reference that isn't a class method; with no spine args
      // at all, the class parameter can only be pinned through `expected`
      // (the unify-peek step inside).
      if let Some(head_typ) = ctx.get(atom)
        && let Some(resolved) = try_insert_dict_args(
          mctx,
          ctx,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          *atom,
          &head_typ,
          &[],
          expected,
        )
      {
        return resolved;
      }
      term.clone()
    }
    CoreTerm::Bound(_) | CoreTerm::Meta(_) | CoreTerm::Sort { .. } | CoreTerm::Hole => term.clone(),

    CoreTerm::Forall { dbg, typ, body } => CoreTerm::Forall {
      dbg: dbg.clone(),
      typ: Box::new(desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        typ,
        None,
      )),
      body: Box::new(desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        body,
        None,
      )),
    },
    CoreTerm::Pi { dbg, arg, ret } => CoreTerm::Pi {
      dbg: dbg.clone(),
      arg: Box::new(desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        arg,
        None,
      )),
      ret: Box::new(desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        ret,
        None,
      )),
    },

    CoreTerm::Lam {
      dbg,
      param_typ,
      body,
    } => {
      let param_typ_d = desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        param_typ,
        None,
      );
      // Mirrors `check`'s `Lam` arm: open `body` (and, when known, its
      // return type) with a fresh atom before recursing, then close back
      // over that atom to reconstruct a proper `Lam` body. Previously
      // this only happened when `expected` was a known Pi (`ret_hint`) —
      // leaving `body` desugared in its raw, unopened `Bound`-form
      // whenever it wasn't, with NO ctx entry at all for this lambda's
      // own parameter, silently failing to resolve any class-method call
      // inside that needed it. Concretely: an unannotated `let`-bound
      // closure (`let f := fn (x : I64) => x == 3 in ...` — `expected` is
      // `None` at the closure's OWN desugar site, since the enclosing
      // `let` has no type annotation on `f`) always took the unopened
      // path, leaving `x == 3`'s `BEq.beq` call unresolved even though
      // `x`'s OWN annotation (`I64`) was right there — a real bug found
      // running `examples/iteration_advanced.mo`'s own `test_all`/
      // `test_any` through Phase 8's parity harness. Fixed narrowly: also
      // open whenever `param_typ_d` itself is a real (non-`Hole`) type —
      // an explicit annotation is exactly as good a reason to open as a
      // `ret_hint` derived from `expected`, and costs nothing extra when
      // it's available. Left UNCHANGED (still unopened) when BOTH
      // `ret_hint` and `param_typ_d` are unknown -- genuinely nothing to
      // open with, and (confirmed empirically: an earlier, broader
      // "always open, even with `Hole`" version of this fix regressed
      // std/map_tests.mo's `Map.empty`/`Map.insert` resolution, 34 tests)
      // opening with a `Hole` type is NOT safely equivalent to not
      // opening at all for every caller of this function — some
      // downstream resolution genuinely depends on the previous
      // behavior in that specific case, not yet root-caused, so left
      // alone rather than risking a wrong guess.
      let (ret_hint, arg_hint) = match expected.map(|e| force(mctx, e.clone()).into_stripped_ctx())
      {
        Some(CoreTerm::Pi { arg, ret, .. }) => {
          (Some(*ret), Some(force(mctx, *arg).into_stripped_ctx()))
        }
        _ => (None, None),
      };
      let should_open = ret_hint.is_some() || !matches!(param_typ_d.strip_ctx(), CoreTerm::Hole);
      // The type to open this binder with: the lambda's own declared
      // annotation when it has one, else (a bare `fn x => ...`/do-notation
      // `<-` bind, whose `param_typ` desugars to `Hole`) the surrounding
      // Pi's own argument type, when known from `expected` — e.g. `Monad.
      // bind`'s `A -> M B` continuation parameter, whose `A` is exactly
      // this lambda's real parameter type even though the lambda's own
      // syntax never wrote it down. Without this, an unannotated
      // do-notation `let x <- ...; match x {...}` opens `x` at `Hole`
      // instead — `infer` on `x` then trivially succeeds (type `Hole`),
      // but `resolve_match_inductive_atom` can't find a head atom on
      // `Hole`, so the nested `match`'s own resolution silently never
      // gets captured, desyncing every later capture in the same def
      // relative to `lower_core_ir.rs`'s traversal (surfaces as
      // `MatchTraversalMismatch`). Falls back to `param_typ_d` (`Hole`)
      // unchanged when `arg_hint` isn't known either, same as before this
      // fix.
      let open_typ = if !matches!(param_typ_d.strip_ctx(), CoreTerm::Hole) {
        param_typ_d.clone()
      } else {
        arg_hint.clone().unwrap_or_else(|| param_typ_d.clone())
      };
      let body_d = if should_open {
        let atom = Atom::fresh();
        let ctx2 = open_ctx(ctx, atom, open_typ.clone());
        let opened_body = open_with(body, &CoreTerm::Free(atom));
        let opened_ret = ret_hint.map(|ret| open_with(&ret, &CoreTerm::Free(atom)));
        // D5: this `Lam`'s own parameter is a dictionary (D3 elaboration
        // gave it a class-applied type, e.g. `BOrd A`) iff its type's
        // head atom is a known class — extend a LOCAL copy of
        // `dict_scope` (never mutating the caller's) so any class-method
        // reference for THIS class, anywhere in `opened_body` (including
        // inside further-nested, non-dictionary lambdas), resolves via
        // this bound atom instead of a global instance lookup; an
        // ordinary (non-dictionary) `Lam` just passes `dict_scope`
        // through unchanged.
        let dict_class = head_atom_of(mctx, &open_typ)
          .filter(|a| is_class_atom(structs, *a))
          .and_then(|a| atom_paths.get(&a).cloned());
        let extended_scope;
        let scope_for_body = if let Some(class_path) = dict_class {
          extended_scope = {
            let mut s = dict_scope.clone();
            s.insert(class_path, atom);
            s
          };
          &extended_scope
        } else {
          dict_scope
        };
        let d = desugar_struct_literals(
          mctx,
          &ctx2,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          scope_for_body,
          &opened_body,
          opened_ret.as_ref(),
        );
        close(&d, atom)
      } else {
        desugar_struct_literals(
          mctx,
          ctx,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          body,
          None,
        )
      };
      CoreTerm::Lam {
        dbg: dbg.clone(),
        param_typ: Box::new(param_typ_d),
        body: Box::new(body_d),
      }
    }

    CoreTerm::App { fun, arg } => {
      // `let x := value in body` shape (see `check`'s identical arm):
      // push `param_typ` into `value`, and thread `expected` through
      // into `body` unchanged (the let's own bound var can't appear in
      // the outer `expected` — it isn't in scope yet where `expected`
      // was determined).
      if let CoreTerm::Lam {
        dbg,
        param_typ,
        body,
      } = fun.as_ref().strip_ctx()
      {
        let arg_expected = if matches!(param_typ.as_ref().strip_ctx(), CoreTerm::Hole) {
          None
        } else {
          Some(param_typ.as_ref())
        };
        let arg_d = desugar_struct_literals(
          mctx,
          ctx,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          arg,
          arg_expected,
        );
        let arg_ty = if matches!(param_typ.as_ref().strip_ctx(), CoreTerm::Hole) {
          infer(mctx, ctx, structs, arg).unwrap_or_else(|_| (**param_typ).clone())
        } else {
          (**param_typ).clone()
        };
        let atom = Atom::fresh();
        let ctx2 = open_ctx(ctx, atom, arg_ty);
        let opened_body = open_with(body, &CoreTerm::Free(atom));
        let body_d = desugar_struct_literals(
          mctx,
          &ctx2,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          &opened_body,
          expected,
        );
        let body_d = close(&body_d, atom);
        return CoreTerm::App {
          fun: Box::new(CoreTerm::Lam {
            dbg: dbg.clone(),
            param_typ: param_typ.clone(),
            body: Box::new(body_d),
          }),
          arg: Box::new(arg_d),
        };
      }
      // Class-method call site: if this App-spine's head is a known
      // class method (`Foldable.foldr`, `BEq.beq`, ...), try to resolve
      // it to a concrete instance now — see `try_resolve_class_method`.
      // Checked BEFORE the generic fallback below (which only recurses
      // into `fun`/`arg` one level at a time and would never see the
      // whole spine's arguments together).
      let (head, spine_args) = spine_of(term);
      // D5/E1: `try_resolve_class_method` itself now checks `dict_scope`
      // (only when the class param resolves to a still-abstract, BARE
      // type variable — see its own doc comment) — no separate pre-check
      // needed here the way the bare-`Free` arm above still needs one
      // (with no spine at all, there's no other way to even attempt
      // resolution). An earlier version of this arm called
      // `try_resolve_via_bound_dict` directly, keyed purely on class
      // name — which incorrectly reused a still-generic instance's OWN
      // bound dictionary (`BEq A`, `beq`'s own dict parameter) for a
      // recursive self-call needing a DIFFERENT dictionary (`BEq (List
      // A)`, the same class but an entirely different, applied type).
      if let CoreTerm::Free(head_atom) = head
        && let Some(info) = known_class_methods.get(head_atom)
        && let Some(method_typ) = ctx.get(head_atom)
        && let Some(resolved) = try_resolve_class_method(
          mctx,
          ctx,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          info,
          method_typ,
          &spine_args,
          expected,
        )
      {
        return resolved;
      }
      // D4: call-site dictionary auto-insertion — this App-spine's head
      // isn't a class method, but might be an ordinary constrained def
      // (`def foo [BOrd A] ...`) whose D3-elaborated type starts with a
      // dictionary `Pi` — see `try_insert_dict_args`. Checked before the
      // generic fallback for the same reason as the class-method case
      // above: the whole spine's real arguments are needed together to
      // pin down which concrete instance each dictionary resolves to.
      if let CoreTerm::Free(head_atom) = head
        && let Some(head_typ) = ctx.get(head_atom)
        && let Some(resolved) = try_insert_dict_args(
          mctx,
          ctx,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          *head_atom,
          head_typ,
          &spine_args,
          expected,
        )
      {
        return resolved;
      }

      // Generic application: mirrors `check`'s own generic-`App` arm —
      // re-`infer` `fun`'s type (cheap: `check` already fully solved
      // every metavariable this touches, so this just reads the same
      // answer back, never re-derives it) to recover `arg`'s expected
      // type, so a struct literal passed directly as a function argument
      // (e.g. `f { x := 1 }`) still gets pushed an `expected` here, not
      // just inside `Lam`/let/`If`/`Match` bodies.
      //
      // E4: `fun` may still be POLYMORPHIC in the very type variable
      // `arg`'s own struct literal needs resolved (e.g. `ok ({ term :=
      // ..., typ := ... })` — `ok`'s own `A` is a bare, fresh meta right
      // after instantiating its Forall, pinned down only by THIS call's
      // own return type, e.g. `Result TypeError TypedTerm`). `check`'s own
      // App-arm handles this by unifying the (still-open) return type
      // against `expected` BEFORE checking `arg` — do the same here,
      // best-effort/silently-ignored on failure exactly like `check`'s
      // own version, so `arg_ty` reflects whatever `expected` already
      // pins down instead of staying a bare, unresolved meta.
      let arg_ty = infer(mctx, ctx, structs, fun).ok().and_then(|fun_ty| {
        let fun_ty = instantiate_foralls(mctx, structs, &fun_ty);
        let (arg_ty, ret_ty) = expect_pi(mctx, &fun_ty).ok()?;
        // Skipped when `ret_ty` is still a `Pi`/`Forall` (more curried
        // args remain after this one) -- see `check`'s own dedicated
        // `App` block for the full rationale and the real repro that
        // motivated this guard; the same wrong-speculative-binding risk
        // applies here for the identical reason (this single `App` node
        // may be about to get reinterpreted as a named-call spread across
        // `fun`'s OWN multiple params just below, whose real result type
        // has nothing to do with a naive one-Pi-layer peel).
        if let Some(expected) = expected
          && !matches!(
            force(mctx, ret_ty.clone()).into_stripped_ctx(),
            CoreTerm::Pi { .. } | CoreTerm::Forall { .. }
          )
        {
          let _ = unify(mctx, &ret_ty, expected);
        }
        Some(arg_ty)
      });
      // Named-call fallback (`plans/implementations/
      // named-field-construction.md`) -- mirrors `check`/`infer`'s own
      // `try_desugar_named_call` call exactly, same Rules ordering (only
      // reached once the ordinary single-argument interpretation is
      // already an error). Needed HERE too, separately from `check`/
      // `infer`: THOSE only validate that a named call would type-check
      // (per this function's own doc comment, `check` never mutates the
      // term it validates) -- without this, the generic recursion just
      // below would push `arg_ty` (the callee's Pi ARGUMENT type, e.g.
      // `F64` for `Shape.circle`'s sole param) down into `arg` as ITS
      // `expected`, hitting the ordinary `StructLit` arm with a bogus
      // expected type and building a nonsensical zero-field `F64.mk`
      // constructor instead of the real named call -- confirmed by a real
      // `UnknownConstructor(F64, mk)` lowering failure before this guard
      // was added. Re-running `check(arg, arg_ty)` here (already known to
      // have succeeded once, as part of THIS whole `App` term's own
      // successful outer check) is cheap and side-effect-free on success;
      // only its FAILURE is actually load-bearing here.
      let ordinary_interpretation_failed = match &arg_ty {
        Some(t) => {
          check(mctx, ctx, structs, arg, t).is_err()
            || !struct_literal_arg_matches_expected(mctx, structs, arg, t)
        }
        None => true,
      };
      if ordinary_interpretation_failed
        && let Ok(Some((desugared, _desugared_ty))) =
          try_desugar_named_call(mctx, ctx, structs, fun, arg)
      {
        return desugar_struct_literals(
          mctx,
          ctx,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          &desugared,
          expected,
        );
      }
      CoreTerm::App {
        fun: Box::new(desugar_struct_literals(
          mctx,
          ctx,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          fun,
          None,
        )),
        arg: Box::new(desugar_struct_literals(
          mctx,
          ctx,
          structs,
          atom_paths,
          known_class_methods,
          known_instances,
          dict_scope,
          arg,
          arg_ty.as_ref(),
        )),
      }
    }

    CoreTerm::Lit(CoreLit::If { cond, then, els }) => CoreTerm::Lit(CoreLit::If {
      cond: Box::new(desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        cond,
        None,
      )),
      then: Box::new(desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        then,
        expected,
      )),
      els: Box::new(desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        els,
        expected,
      )),
    }),

    CoreTerm::Lit(CoreLit::Match { scrutinee, cases }) => {
      let scrutinee_d = desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        scrutinee,
        None,
      );
      // Phase 0 capture — this is the pass that produces the FINAL term
      // structure (it's also what injects dictionary-projection `Match`
      // nodes elsewhere, via `project_dict_field`), so capturing here
      // (rather than in `check`/`infer`, which run on the pre-desugar
      // term) is what keeps traversal order consistent for a later
      // lowering pass. Recurses into `scrutinee` first (above), matching
      // `infer`'s own order, before recording this node's own
      // resolution — a nested match inside the scrutinee pushes its
      // resolution first, exactly as a single unified left-to-right walk
      // would.
      // Tries the raw pre-desugar `scrutinee` FIRST — `resolve_match_
      // inductive_atom`'s own doc comment already explains why the
      // caller should prefer re-deriving from the checker's OWN
      // resolution over guessing from case names, and using the raw term
      // here (matching `infer`'s own visitation order elsewhere in this
      // pass) is what that requires for the COMMON case. Falls back to
      // the already-desugared `scrutinee_d` only when the raw attempt
      // can't resolve an atom at all: a scrutinee that's ITSELF a bare,
      // still-polymorphic class-method call (e.g. a list LITERAL used
      // directly as a match scrutinee — `match [1, 2, 3] { ... }` parses
      // to a raw `FromListLiteral.cons`/`.empty` chain) has no class
      // param pinned down yet at plain-`infer` time (`infer` never
      // resolves/defaults class methods, only `desugar_struct_literals`
      // does), so `infer(scrutinee)` lands on `Meta`-headed application
      // types `resolve_match_inductive_atom` can't turn into an atom.
      // Using ONLY the raw `scrutinee` there silently skipped this
      // match's own `record_match_resolution` call below WITHOUT
      // skipping the case bodies' own captures (recursed into further
      // down regardless) — desyncing the queue for any later `Match`/
      // class-method call in this def (surfaces as `MatchTraversalMismatch`,
      // e.g. `match [1,2,3] { empty => .., cons h t => h == 1 }` popping
      // `h == 1`'s own "BEq" dict-projection entry where this match's
      // `[empty, cons]` entry was expected).
      //
      // Trying `scrutinee_d` FIRST (or unconditionally) instead of only
      // as a fallback regressed several other corpus files (`std/
      // test_map_full.mo` among them): `infer` on an already-desugared
      // term — which may itself contain synthesized single-case dict-
      // projection `Match` nodes `check`'s generic `Match` arm doesn't
      // know how to type correctly (see `try_resolve_class_method`'s own
      // `is_dict_projection_spine` doc comment for the same underlying
      // gap) — doesn't always land on the same resolvable type `infer`
      // on the raw term does. Raw stays the primary path; `scrutinee_d`
      // only fills the gap raw alone can't cover.
      //
      // Resolved ONCE here and reused below for the per-case field-type
      // lookup (E2), rather than re-running this same raw/`scrutinee_d`
      // attempt independently per case: `infer` isn't idempotent across
      // separate calls on the same term (each `Forall` it crosses gets
      // instantiated with brand-new metas every time, and whether THOSE
      // particular metas end up resolved depends on ambient unification
      // state that can differ call to call) — a second, independent
      // `infer(&scrutinee_d)` call from inside the per-case closure was
      // observed to land back on an unresolved `Meta`-headed type even
      // when THIS call just resolved the identical term concretely.
      let scrutinee_ty = infer(mctx, ctx, structs, scrutinee)
        .ok()
        .filter(|ty| resolve_match_inductive_atom(mctx, structs, ty).is_some())
        .or_else(|| infer(mctx, ctx, structs, &scrutinee_d).ok());
      let scrutinee_atom = scrutinee_ty
        .as_ref()
        .and_then(|ty| resolve_match_inductive_atom(mctx, structs, ty));
      // A field-pattern case's `c.name` is the parser's `id("")`
      // placeholder for the bare form — `record_match_resolution`'s own
      // name list (below) and `lower_core_ir.rs`'s later by-name tag
      // dispatch both need the REAL resolved constructor name instead,
      // or a resolved bare-form case becomes unreachable at that later
      // stage (matches neither a real constructor tag nor the `"_"`
      // wildcard sentinel). Resolved here, once, ahead of the per-case
      // rebuild below (which re-resolves independently — this function
      // never persists cross-call state, matching its own "never
      // mutates/re-derives independently" style elsewhere).
      let case_names_for_resolution: Vec<Identifier> = cases
        .iter()
        .map(|c| {
          if c.field_pattern.is_some() {
            scrutinee_ty
              .as_ref()
              .and_then(|ty| resolve_field_pattern_case(mctx, structs, ty, c).ok())
              .map(|r| r.resolved_name)
              .unwrap_or_else(|| c.name.clone())
          } else {
            c.name.clone()
          }
        })
        .collect();
      if let Some(atom) = scrutinee_atom {
        mctx.record_match_resolution(case_names_for_resolution, atom);
        // The resolved inductive atom is captured into `match_resolutions`
        // above, but nothing guarantees it also appears as a literal
        // `Free(atom)` node anywhere else in this def's own body — a
        // `match` scrutinizing a value of some inductive type never
        // itself mentions that type by name (only bare constructor case
        // names survive into `CoreMatchCase`, see its own doc comment),
        // so `atom_paths` (built by walking `Free` nodes elsewhere in the
        // term) can genuinely end up never containing it, even though
        // `lower_core_ir.rs`'s `lower_match` needs to resolve exactly
        // this atom via that same def's own `atom_paths` map. A real
        // case this bites: `match some_fn args { T.a .. => .., T.b .. =>
        // .. }` where `T` is never otherwise named in the def (confirmed
        // via `chain`'s `match step n s { Step.ok .., Step.stop .. }` in
        // `core/benches/core_eval_bench.rs`'s `PARSER_COMBINATOR_SHAPED`
        // workload — `chain`'s signature/body never mentions `Step` by
        // name, so nothing else ever adds it). Insert it directly here,
        // at the one point this atom is actually resolved.
        if let Some(path) = mctx.atoms().path_of(atom) {
          atom_paths.insert(atom, path.clone());
        }
      }
      CoreTerm::Lit(CoreLit::Match {
        scrutinee: Box::new(scrutinee_d),
        cases: cases
          .iter()
          .map(|case| {
            // A field-pattern case (`plans/implementations/
            // struct-field-destructuring.md`) needs its own dedicated
            // path: its `dbgs`/`value` are still indexed in WRITTEN field
            // order at this point (`lower_core.rs`'s first pass has no
            // constructor-registration data to resolve declared order
            // against — see `CoreMatchCase.field_pattern`'s own doc
            // comment), so before the ordinary per-arg E2 machinery below
            // can apply at all, this retargets the case onto the resolved
            // constructor's true declared order via `permute_binders`
            // (see ITS doc comment for why a straight reindex, not a
            // re-lower, is what's needed here).
            if case.field_pattern.is_some()
              && let Some(resolved) = scrutinee_ty
                .as_ref()
                .and_then(|ty| resolve_field_pattern_case(mctx, structs, ty, case).ok())
            {
              let old_n = case.dbgs.len() as u32;
              let new_n = resolved.declared_field_names.len() as u32;
              let mut depth_map = vec![0u32; old_n as usize];
              for (w, &d) in resolved.written_to_declared.iter().enumerate() {
                let old_depth = old_n - 1 - w as u32;
                let new_depth = new_n - 1 - d as u32;
                depth_map[old_depth as usize] = new_depth;
              }
              let mut declared_dbgs = vec![DebugName::Anonymous; new_n as usize];
              for (w, &d) in resolved.written_to_declared.iter().enumerate() {
                declared_dbgs[d] = case.dbgs[w].clone();
              }
              let permuted_value = permute_binders(&case.value, 0, old_n, new_n, &depth_map);
              let (atoms, opened_value) = open_n(&permuted_value, 0, new_n);
              let field_tys = resolved.declared_field_tys;
              let mut ctx2 = ctx.clone();
              for (i, atom) in atoms.iter().enumerate() {
                let field_ty = field_tys
                  .as_ref()
                  .and_then(|f| f.get(atoms.len() - 1 - i))
                  .cloned()
                  .unwrap_or(CoreTerm::Hole);
                ctx2 = ctx2.extend(*atom, field_ty);
              }
              let d = desugar_struct_literals(
                mctx,
                &ctx2,
                structs,
                atom_paths,
                known_class_methods,
                known_instances,
                dict_scope,
                &opened_value,
                expected,
              );
              return CoreMatchCase {
                name: resolved.resolved_name,
                dbgs: declared_dbgs,
                field_pattern: None,
                value: Box::new(close_n(&d, 0, &atoms)),
              };
            }
            // Ordinary positional case (or — should be unreachable, since
            // `check` already validated this exact case successfully
            // before this function ever runs — a field-pattern case whose
            // resolution unexpectedly failed here; `field_pattern` stays
            // populated below so that stays visible/inspectable rather
            // than silently masquerading as a resolved case).
            let arity = case.dbgs.len() as u32;
            let (atoms, opened_value) = open_n(&case.value, 0, arity);
            // E2: same real-field-types-instead-of-`Hole` substitution as
            // `infer`/`check`'s own `Match` arms — this pass re-derives
            // types independently (see this function's own doc comment on
            // why: class-method resolution happens HERE, not during the
            // earlier `check` pass, so class-method calls on a
            // pattern-bound variable — e.g. a recursive
            // `Foldable.foldr`/`BEq.beq` self-call on a list's own tail —
            // need the SAME real typing here too, or the class param can
            // never be pinned down and the call is left unresolved
            // (E2's whole point) even though `check` already succeeded.
            // Reuses `scrutinee_ty` (resolved once, above) rather than
            // re-inferring independently per case — needed for a
            // pattern-bound field (`t` in `cons h t`) whose OWN type is
            // only resolvable once the scrutinee's bare class-method
            // chain (e.g. a list literal) has been desugared; without
            // it, `t`'s field type here falls back to `Hole`, and a
            // later NESTED match on `t` fails to resolve ITS own
            // scrutinee type in turn.
            let field_tys = scrutinee_ty
              .as_ref()
              .and_then(|ty| match_case_field_types(mctx, structs, ty, &case.name));
            let mut ctx2 = ctx.clone();
            for (i, atom) in atoms.iter().enumerate() {
              let field_ty = field_tys
                .as_ref()
                .and_then(|f| f.get(atoms.len() - 1 - i))
                .cloned()
                .unwrap_or(CoreTerm::Hole);
              ctx2 = ctx2.extend(*atom, field_ty);
            }
            let d = desugar_struct_literals(
              mctx,
              &ctx2,
              structs,
              atom_paths,
              known_class_methods,
              known_instances,
              dict_scope,
              &opened_value,
              expected,
            );
            CoreMatchCase {
              name: case.name.clone(),
              dbgs: case.dbgs.clone(),
              field_pattern: case.field_pattern.clone(),
              value: Box::new(close_n(&d, 0, &atoms)),
            }
          })
          .collect(),
      })
    }

    CoreTerm::Lit(CoreLit::StructLit { fields, type_name }) => {
      let atom = type_name.or_else(|| {
        expected.and_then(|e| match force(mctx, e.clone()).into_stripped_ctx() {
          CoreTerm::Free(a) => Some(a),
          _ => None,
        })
      });
      let Some(atom) = atom else {
        return CoreTerm::Lit(CoreLit::StructLit {
          fields: fields
            .iter()
            .map(|(k, v)| {
              (
                k.clone(),
                desugar_struct_literals(
                  mctx,
                  ctx,
                  structs,
                  atom_paths,
                  known_class_methods,
                  known_instances,
                  dict_scope,
                  v,
                  None,
                ),
              )
            })
            .collect(),
          type_name: *type_name,
        });
      };
      let field_defs = structs
        .structs
        .get(&atom)
        .map(|info| info.fields.clone())
        .unwrap_or_default();
      let defaults = structs
        .structs
        .get(&atom)
        .map(|info| info.defaults.clone())
        .unwrap_or_default();
      let typ_name = atom_paths
        .get(&atom)
        .or_else(|| structs.inductive_paths.get(&atom))
        .cloned()
        .unwrap_or_else(|| {
          crate::term::GlobalRef::Local(crate::term::NamePath::single(Identifier::new(format!(
            "<unresolved-struct-{atom:?}>"
          ))))
        });
      let args: Vec<Option<CoreTerm>> = field_defs
        .iter()
        .map(|(name, field_ty)| {
          // E5: a field the literal itself doesn't mention falls back to
          // its own registered default value (`h: I64 := 100`), if any,
          // instead of leaving this slot `None` (an
          // `IncompleteConstructor` error at evaluation time).
          match fields.get(name) {
            Some(v) => Some(desugar_struct_literals(
              mctx,
              ctx,
              structs,
              atom_paths,
              known_class_methods,
              known_instances,
              dict_scope,
              v,
              Some(field_ty),
            )),
            None => defaults.get(name).cloned(),
          }
        })
        .collect();
      CoreTerm::Con(CoreConstructor {
        name: Identifier::new("mk".to_string()),
        typ_name,
        num_args: args.len(),
        args,
      })
    }

    // E5: `{ base with x := v, ... }` — build a real `Con` (mirroring the
    // `StructLit` arm just above): read off `base`'s own type to find its
    // registered fields, then for each declared field, use the update's
    // own override if present (desugared with the field's own type as
    // `expected`, same as `StructLit`), otherwise project it straight out
    // of `base` via a `Match` (the same field-projection shape
    // `project_dict_field`/D5 already use for a dictionary's own
    // methods, inlined here since the scrutinee is an arbitrary
    // already-desugared TERM, not just an atom reference). Falls back to
    // leaving a `StructUpdate` literal in place (unchanged from before)
    // if `base`'s type can't be determined — the evaluator's own
    // `StructUpdateNotDesugared` error is the same failure this arm
    // used to guarantee unconditionally.
    CoreTerm::Lit(CoreLit::StructUpdate { base, fields }) => {
      let base_d = desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        base,
        None,
      );
      let atom = infer(mctx, ctx, structs, &base_d)
        .ok()
        .and_then(|ty| head_atom_of(mctx, &ty));
      let Some(atom) = atom else {
        return CoreTerm::Lit(CoreLit::StructUpdate {
          base: Box::new(base_d),
          fields: fields
            .iter()
            .map(|(k, v)| {
              (
                k.clone(),
                desugar_struct_literals(
                  mctx,
                  ctx,
                  structs,
                  atom_paths,
                  known_class_methods,
                  known_instances,
                  dict_scope,
                  v,
                  None,
                ),
              )
            })
            .collect(),
        });
      };
      let field_defs = structs
        .structs
        .get(&atom)
        .map(|info| info.fields.clone())
        .unwrap_or_default();
      let typ_name = atom_paths
        .get(&atom)
        .or_else(|| structs.inductive_paths.get(&atom))
        .cloned()
        .unwrap_or_else(|| {
          crate::term::GlobalRef::Local(crate::term::NamePath::single(Identifier::new(format!(
            "<unresolved-struct-{atom:?}>"
          ))))
        });
      let n = field_defs.len();
      let args: Vec<Option<CoreTerm>> = field_defs
        .iter()
        .enumerate()
        .map(|(idx, (name, field_ty))| {
          Some(match fields.get(name) {
            Some(v) => desugar_struct_literals(
              mctx,
              ctx,
              structs,
              atom_paths,
              known_class_methods,
              known_instances,
              dict_scope,
              v,
              Some(field_ty),
            ),
            None => {
              // Phase 0 capture: this inline field-projection `Match`
              // (one per un-overridden field) is built directly here,
              // the same way `project_dict_field` builds its own
              // single-case dict-projection `Match` -- and, like that
              // one, needs its own `record_match_resolution` call, or
              // every OTHER `Match` node lowered later in this same def
              // (an explicit `match` on the updated struct, a nested
              // class-method call, ...) consumes the wrong queue entry
              // once traversal reaches it. Concretely: `{ p1 with x :=
              // 10 }` followed by `match p2 { mk x y => x == 10 }`
              // desugars to N of these un-overridden-field Matches (one
              // per field, here `y`) PLUS the explicit match's own "mk"
              // PLUS `==`'s own "BEq" dict-projection Match; skipping
              // this capture left the explicit match consuming "BEq"
              // instead of "mk" (`MatchTraversalMismatch { expected:
              // [mk], found: [BEq] }`), a real bug found running
              // `init/tests.mo`'s own `test_struct_update_syntax`
              // through Phase 8's parity harness.
              mctx.record_match_resolution(vec![Identifier::new("mk".to_string())], atom);
              CoreTerm::Lit(CoreLit::Match {
                scrutinee: Box::new(base_d.clone()),
                cases: vec![CoreMatchCase {
                  name: Identifier::new("mk".to_string()),
                  dbgs: vec![DebugName::Anonymous; n],
                  field_pattern: None,
                  value: Box::new(CoreTerm::Bound((n - 1 - idx) as u32)),
                }],
              })
            }
          })
        })
        .collect();
      CoreTerm::Con(CoreConstructor {
        name: Identifier::new("mk".to_string()),
        typ_name,
        num_args: args.len(),
        args,
      })
    }

    CoreTerm::Lit(lit @ (CoreLit::Str { .. } | CoreLit::Char { .. })) => CoreTerm::Lit(lit.clone()),
    CoreTerm::Lit(lit @ (CoreLit::Num { .. } | CoreLit::Float { .. })) => {
      // FORCED-BARENESS LITERAL RETAG — the rewrite half of the rule
      // `check`'s own `Lit` arm validates: a bare (default-suffixed)
      // literal whose expected type is a concrete numeric primitive
      // becomes that width's literal, and a bare integer against `Nat`
      // becomes `Nat.of_i64 <lit>` (the term-level rewrite the checker
      // validated through the builder's own signature). Every literal
      // this rewrites has passed the check-side range gate when it was
      // checked against this same concrete expected; for the rare
      // walk-only positions that thread a concrete expected without a
      // preceding check (the class-call arg threading after a partial
      // resolution, e.g. `x + 1` with x : U8), an out-of-range value
      // leaves the literal unchanged so the width-correct natives do
      // the masking — the exact pre-retag behavior, never a
      // non-canonical payload minted here.
      match expected.and_then(|e| literal_retag_target(mctx, e)) {
        None => CoreTerm::Lit(lit.clone()),
        Some(LitTarget::Nat) => match lit {
          CoreLit::Num {
            suffix: NumSuffix::I64,
            ..
          } => CoreTerm::App {
            fun: Box::new(CoreTerm::Free(nat_of_i64_atom(mctx))),
            arg: Box::new(CoreTerm::Lit(lit.clone())),
          },
          _ => CoreTerm::Lit(lit.clone()),
        },
        Some(target) => retagged_numeric_lit(lit, target)
          .map(CoreTerm::Lit)
          .unwrap_or_else(|| CoreTerm::Lit(lit.clone())),
      }
    }

    CoreTerm::Con(c) => {
      // E4: a constructor argument that's itself an unannotated struct
      // literal (e.g. `ok ({ term := ..., typ := ... })`, `Result`'s "ok"
      // wrapping a bare `TypedTerm` literal) needs `expected` to resolve
      // its own struct identity — same as any other position this pass
      // threads `expected` into. Unlike a `Lam`/`If`/`Match` body (this
      // def's OWN control-flow shapes), the field type isn't syntactically
      // adjacent — it has to come from this constructor's OWN declared
      // field types (`structs.constructors`, E2), substituted with
      // whatever concrete type args THIS Con's own `expected` (its overall
      // type, e.g. `Result TypeError TypedTerm`) carries — exactly
      // `match_case_field_types`'s own substitution, just keyed off
      // `expected` instead of a scrutinee's inferred type.
      let field_tys = expected.and_then(|e| match_case_field_types(mctx, structs, e, &c.name));
      CoreTerm::Con(CoreConstructor {
        name: c.name.clone(),
        typ_name: c.typ_name.clone(),
        num_args: c.num_args,
        args: c
          .args
          .iter()
          .enumerate()
          .map(|(i, a)| {
            a.as_ref().map(|t| {
              let arg_expected = field_tys.as_ref().and_then(|f| f.get(i));
              desugar_struct_literals(
                mctx,
                ctx,
                structs,
                atom_paths,
                known_class_methods,
                known_instances,
                dict_scope,
                t,
                arg_expected,
              )
            })
          })
          .collect(),
      })
    }
    CoreTerm::Ntv(n) => CoreTerm::Ntv(CoreNative {
      native_name: n.native_name.clone(),
      num_args: n.num_args,
      args: n
        .args
        .iter()
        .map(|a| {
          a.as_ref().map(|t| {
            desugar_struct_literals(
              mctx,
              ctx,
              structs,
              atom_paths,
              known_class_methods,
              known_instances,
              dict_scope,
              t,
              None,
            )
          })
        })
        .collect(),
    }),
    CoreTerm::Ctx { loc, term } => CoreTerm::Ctx {
      loc: loc.clone(),
      term: Box::new(desugar_struct_literals(
        mctx,
        ctx,
        structs,
        atom_paths,
        known_class_methods,
        known_instances,
        dict_scope,
        term,
        expected,
      )),
    },
  }
}

#[cfg(test)]
mod test {
  use super::*;
  use crate::core_unify::zonk;
  use crate::lower_core::{LowerContext, lower_term};
  use crate::term::{forall, id, lam, param, pi, sort1, var};

  fn sort0() -> CoreTerm {
    CoreTerm::Sort { level: 0 }
  }

  fn empty_ctx() -> TyCtx {
    TyCtx::new()
  }

  #[test]
  fn test_tyctx_extend_is_visible_and_does_not_mutate_original() {
    let ctx = empty_ctx();
    let a = Atom::fresh();
    let ctx2 = ctx.extend(a, sort0());
    assert_eq!(ctx2.get(&a), Some(&sort0()));
    // The original `ctx` must be untouched -- `extend` returns a NEW
    // `TyCtx` sharing the old one's base/overlay, never mutates in place
    // (every real call site relies on this: opening a binder into a
    // fresh `ctx2` while the caller keeps using its own `ctx` unchanged).
    assert_eq!(ctx.get(&a), None);
  }

  #[test]
  fn test_tyctx_extend_shadows_but_overlay_entries_do_not_collide() {
    // Atoms are minted fresh and never reused, so this isn't really
    // "shadowing" in the name-collision sense -- just confirming a chain
    // of `extend` calls each remains independently visible and findable,
    // most-recent-first, the same left-to-right order `Env::extend`
    // guarantees for the evaluator's own environment.
    let ctx = empty_ctx();
    let a = Atom::fresh();
    let b = Atom::fresh();
    let ctx = ctx.extend(a, sort0());
    let ctx = ctx.extend(b, CoreTerm::Sort { level: 1 });
    assert_eq!(ctx.get(&a), Some(&sort0()));
    assert_eq!(ctx.get(&b), Some(&CoreTerm::Sort { level: 1 }));
  }

  #[test]
  fn test_tyctx_insert_visible_via_clone() {
    // `insert` (the registration-time, copy-on-write path) must still
    // make its entry visible on every existing clone that shared the
    // same base at the time of the call... actually the opposite: once
    // `insert` triggers its own copy-on-write, EARLIER clones must NOT
    // observe the new entry (this is what makes it safe to treat as an
    // ordinary mutation from the caller's own point of view) -- confirmed
    // here the same way `open_ctx`'s doc comment describes: `insert`'s
    // COW is only ever meant to be observed by the `TyCtx` it was called
    // through, not any earlier sibling clone.
    let mut ctx = empty_ctx();
    let clone_before = ctx.clone();
    let a = Atom::fresh();
    ctx.insert(a, sort0());
    assert_eq!(ctx.get(&a), Some(&sort0()));
    assert_eq!(clone_before.get(&a), None);
  }

  #[test]
  fn test_tyctx_extend_after_insert_sees_base_entries_too() {
    // The overlay/base split must be transparent to lookups -- an atom
    // registered via `insert` (base) must resolve exactly like one added
    // via `extend` (overlay), from the SAME `TyCtx`.
    let mut ctx = empty_ctx();
    let a = Atom::fresh();
    ctx.insert(a, sort0());
    let b = Atom::fresh();
    let ctx2 = ctx.extend(b, CoreTerm::Sort { level: 1 });
    assert_eq!(ctx2.get(&a), Some(&sort0()));
    assert_eq!(ctx2.get(&b), Some(&CoreTerm::Sort { level: 1 }));
  }

  fn empty_structs() -> StructFields {
    StructFields::new()
  }

  /// One constructor `mk` on a fresh inductive atom, registered in
  /// `structs` — enough for `head_atom_of`/constructor lookup, which is all
  /// `reduce_type_alias` and its callers consult.
  fn structs_with_inductive(ind: Atom) -> StructFields {
    let mut structs = StructFields::new();
    structs.structs.insert(
      ind,
      StructInfo {
        kind: StructKind::Struct,
        opaque: false,
        fields: Vec::new(),
        defaults: Map::new(),
      },
    );
    structs
  }

  /// `\x -> Box x` as a registered def body: a one-`Lam` TYPE ALIAS.
  fn register_alias(mctx: &mut MetaContext, target: Atom) -> Atom {
    let alias = Atom::fresh();
    mctx.register_def_body(
      alias,
      CoreTerm::Lam {
        dbg: DebugName::Anonymous,
        param_typ: Box::new(CoreTerm::Sort { level: 1 }),
        body: Box::new(CoreTerm::App {
          fun: Box::new(CoreTerm::Free(target)),
          arg: Box::new(CoreTerm::Bound(0)),
        }),
      },
    );
    alias
  }

  #[test]
  fn test_reduce_type_alias_unfolds_an_applied_alias() {
    let mut mctx = MetaContext::new();
    let ind = Atom::fresh();
    let unit = Atom::fresh();
    let structs = structs_with_inductive(ind);
    let alias = register_alias(&mut mctx, ind);
    let applied = CoreTerm::App {
      fun: Box::new(CoreTerm::Free(alias)),
      arg: Box::new(CoreTerm::Free(unit)),
    };
    let reduced = reduce_type_alias(&mut mctx, &structs, &applied, ALIAS_REDUCTION_FUEL);
    // `Alias Unit` -> `Box Unit`: the head is the inductive, whatever the
    // argument is.
    assert_eq!(head_atom_of(&mut mctx, &reduced), Some(ind));
    assert!(
      resolve_match_inductive_atom(&mut mctx, &structs, &applied).is_some(),
      "a match on a value whose type is spelled through the alias must \
       resolve the inductive, or its pattern binders lose their types"
    );
  }

  #[test]
  fn test_reduce_type_alias_leaves_a_known_type_alone() {
    // A registered inductive is the stopping condition: `List I64`-shaped
    // types must come back untouched, or every ordinary match would be
    // rewritten out from under `lower_core_ir`'s by-tag dispatch.
    let mut mctx = MetaContext::new();
    let ind = Atom::fresh();
    let unit = Atom::fresh();
    let structs = structs_with_inductive(ind);
    let applied = CoreTerm::App {
      fun: Box::new(CoreTerm::Free(ind)),
      arg: Box::new(CoreTerm::Free(unit)),
    };
    let reduced = reduce_type_alias(&mut mctx, &structs, &applied, ALIAS_REDUCTION_FUEL);
    assert_eq!(reduced, applied);
  }

  #[test]
  fn test_reduce_type_alias_leaves_a_bare_unregistered_atom_alone() {
    let mut mctx = MetaContext::new();
    let structs = empty_structs();
    let atom = Atom::fresh();
    let term = CoreTerm::Free(atom);
    assert_eq!(
      reduce_type_alias(&mut mctx, &structs, &term, ALIAS_REDUCTION_FUEL),
      term
    );
  }

  #[test]
  fn test_reduce_type_alias_refuses_an_arity_mismatch() {
    // `Alias Unit Unit` on a one-`Lam` body is not an alias application;
    // returning it unchanged keeps the caller's own error intact rather
    // than silently reducing to the one-argument body.
    let mut mctx = MetaContext::new();
    let ind = Atom::fresh();
    let unit = Atom::fresh();
    let structs = structs_with_inductive(ind);
    let alias = register_alias(&mut mctx, ind);
    let over_applied = CoreTerm::App {
      fun: Box::new(CoreTerm::App {
        fun: Box::new(CoreTerm::Free(alias)),
        arg: Box::new(CoreTerm::Free(unit)),
      }),
      arg: Box::new(CoreTerm::Free(unit)),
    };
    assert_eq!(
      reduce_type_alias(&mut mctx, &structs, &over_applied, ALIAS_REDUCTION_FUEL),
      over_applied
    );
  }

  #[test]
  fn test_reduce_type_alias_terminates_on_a_self_referential_alias() {
    // The fuel bound is the guard: a cyclic alias must return rather than
    // recurse forever.
    let mut mctx = MetaContext::new();
    let ind = Atom::fresh();
    let unit = Atom::fresh();
    let structs = structs_with_inductive(ind);
    let alias = Atom::fresh();
    mctx.register_def_body(
      alias,
      CoreTerm::Lam {
        dbg: DebugName::Anonymous,
        param_typ: Box::new(CoreTerm::Sort { level: 1 }),
        body: Box::new(CoreTerm::App {
          fun: Box::new(CoreTerm::Free(alias)),
          arg: Box::new(CoreTerm::Bound(0)),
        }),
      },
    );
    let applied = CoreTerm::App {
      fun: Box::new(CoreTerm::Free(alias)),
      arg: Box::new(CoreTerm::Free(unit)),
    };
    // Just must return.
    let _ = reduce_type_alias(&mut mctx, &structs, &applied, ALIAS_REDUCTION_FUEL);
  }

  fn lower(mctx: &mut MetaContext, t: &crate::term::Term) -> CoreTerm {
    lower_term(&mut LowerContext::new(mctx.atoms_mut()), t).expect("lowering should succeed")
  }

  // -------------------------------------------------------------------
  // infer: basic leaves
  // -------------------------------------------------------------------

  #[test]
  fn test_infer_sort() {
    let mut mctx = MetaContext::new();
    assert_eq!(
      infer(
        &mut mctx,
        &empty_ctx(),
        &empty_structs(),
        &CoreTerm::Sort { level: 1 }
      )
      .unwrap(),
      CoreTerm::Sort { level: 2 }
    );
  }

  #[test]
  fn test_infer_free_looks_up_ctx() {
    let mut mctx = MetaContext::new();
    let a = Atom::fresh();
    let mut ctx = empty_ctx();
    ctx.insert(a, sort0());
    assert_eq!(
      infer(&mut mctx, &ctx, &empty_structs(), &CoreTerm::Free(a)).unwrap(),
      sort0()
    );
  }

  #[test]
  fn test_infer_unbound_free_errors() {
    let mut mctx = MetaContext::new();
    let a = Atom::fresh();
    assert_eq!(
      infer(
        &mut mctx,
        &empty_ctx(),
        &empty_structs(),
        &CoreTerm::Free(a)
      ),
      Err(InferError::UnboundVariable(a))
    );
  }

  #[test]
  fn test_infer_hole_errors_but_check_hole_succeeds() {
    let mut mctx = MetaContext::new();
    assert_eq!(
      infer(&mut mctx, &empty_ctx(), &empty_structs(), &CoreTerm::Hole),
      Err(InferError::CannotInferHole)
    );
    assert!(
      check(
        &mut mctx,
        &empty_ctx(),
        &empty_structs(),
        &CoreTerm::Hole,
        &sort0()
      )
      .is_ok()
    );
    // The other direction (expected = Hole) also trivially succeeds.
    assert!(
      check(
        &mut mctx,
        &empty_ctx(),
        &empty_structs(),
        &sort0(),
        &CoreTerm::Hole
      )
      .is_ok()
    );
  }

  // -------------------------------------------------------------------
  // The Pi/Forall universe rule: `max` of the components' sorts.
  //
  // Every level asserted below is one HIGHER than the level its component
  // is written at, and that is the rule rather than an off-by-one: a
  // component's contribution is the sort of its TYPE, and `Sort n : Sort
  // (n+1)`. So a domain of `Sort 1` contributes 2, a codomain of
  // `Sort 3` contributes 4, and the Pi over both infers `Sort 4`.
  //
  // These are hand-built `CoreTerm`s rather than `lower`ed ones on
  // purpose: the arms under test read the component's inferred TYPE, so
  // the components must be terms whose type `infer` decides by structure
  // alone (`Sort`), with nothing to look up and no binder to open.
  // -------------------------------------------------------------------

  fn sort_n(n: u64) -> CoreTerm {
    CoreTerm::Sort { level: n }
  }

  fn core_pi(arg: CoreTerm, ret: CoreTerm) -> CoreTerm {
    CoreTerm::Pi {
      dbg: DebugName::Anonymous,
      arg: Box::new(arg),
      ret: Box::new(ret),
    }
  }

  fn core_forall(typ: CoreTerm, body: CoreTerm) -> CoreTerm {
    CoreTerm::Forall {
      dbg: DebugName::Anonymous,
      typ: Box::new(typ),
      body: Box::new(body),
    }
  }

  /// `fn a : Sort 1 => a` — a term whose inferred type is a `Pi`, i.e. NOT
  /// a sort, which is what `sort_level_or_default`'s fallback is for.
  fn core_lam_id() -> CoreTerm {
    CoreTerm::Lam {
      dbg: DebugName::Anonymous,
      param_typ: Box::new(sort_n(1)),
      body: Box::new(CoreTerm::Bound(0)),
    }
  }

  fn infer_ty(t: &CoreTerm) -> CoreTerm {
    infer(&mut MetaContext::new(), &empty_ctx(), &empty_structs(), t)
      .expect("inference should succeed")
  }

  #[test]
  fn test_infer_pi_universe_is_max_of_domain_and_codomain() {
    // `(Sort 1) -> Sort 3` infers `Sort 4`, not the domain's 2.
    assert_eq!(infer_ty(&core_pi(sort_n(1), sort_n(3))), sort_n(4));
  }

  #[test]
  fn test_infer_pi_universe_is_max_not_the_codomain() {
    // The mirror image -- `(Sort 3) -> Sort 2`, where the DOMAIN is the
    // higher one. Together with the test above, neither "always the
    // first" nor "always the second" survives both.
    assert_eq!(infer_ty(&core_pi(sort_n(3), sort_n(2))), sort_n(4));
  }

  #[test]
  fn test_infer_forall_universe_is_max_of_domain_and_body() {
    // `Forall` is a separate arm; a `max` added to one and not the other
    // is the half-fix these two tests exist to catch.
    assert_eq!(infer_ty(&core_forall(sort_n(1), sort_n(3))), sort_n(4));
    assert_eq!(infer_ty(&core_forall(sort_n(3), sort_n(1))), sort_n(4));
  }

  #[test]
  fn test_infer_pi_universe_defaults_a_non_sort_component_to_1() {
    // A component that is not a known sort contributes the flat level
    // those arms answered unconditionally before the `max`. Both sides
    // non-sort, so the fallback IS the answer and `Sort 0` would fail
    // here.
    assert_eq!(infer_ty(&core_pi(core_lam_id(), core_lam_id())), sort_n(1));
  }

  #[test]
  fn test_infer_forall_of_a_bound_body_does_not_escape_its_atom() {
    // The body IS the freshly opened variable: `Forall (Sort 1) (Bound 0)`
    // is `forall (A : Sort 1). A`. The old arm returned the body's own
    // inferred type, which is the atom's type here -- a term mentioning an
    // atom minted inside this call, i.e. one that escapes it. Answering a
    // `Sort` instead is always closed, and `max (2) (1)` puts this at 2
    // (`A : Sort 1` contributes 1 as a component; the `Forall`'s domain
    // contributes 2).
    assert_eq!(
      infer_ty(&core_forall(sort_n(1), CoreTerm::Bound(0))),
      sort_n(2)
    );
  }

  // -------------------------------------------------------------------
  // infer/check Lam, real lowered `id` function
  // -------------------------------------------------------------------

  #[test]
  fn test_infer_lam_identity() {
    // fn a : Sort0 => a   :   Sort0 -> Sort0
    //
    // `ret` is Sort0 here, not Bound(0): the body `a`'s TYPE is the fixed
    // Sort0 (a's declared type), which doesn't depend on *which* value of
    // Sort0 `a` happens to be — Bound(0) would only appear in `ret` if the
    // return TYPE itself referenced the argument (a genuinely dependent
    // Pi), which this non-dependent identity function isn't.
    let mut mctx = MetaContext::new();
    let term = lam(param(id("a"), crate::term::sort0()), var("a"));
    let core = lower(&mut mctx, &term);
    let ty = infer(&mut mctx, &empty_ctx(), &empty_structs(), &core).unwrap();
    match ty {
      CoreTerm::Pi { arg, ret, .. } => {
        assert_eq!(*arg, sort0());
        assert_eq!(*ret, sort0());
      }
      other => panic!("expected Pi, got {other:?}"),
    }
  }

  #[test]
  fn test_check_lam_against_concrete_pi() {
    let mut mctx = MetaContext::new();
    let term = lam(param(id("a"), crate::term::sort0()), var("a"));
    let core = lower(&mut mctx, &term);
    let expected = CoreTerm::Pi {
      dbg: DebugName::Anonymous,
      arg: Box::new(sort0()),
      ret: Box::new(sort0()),
    };
    assert!(check(&mut mctx, &empty_ctx(), &empty_structs(), &core, &expected).is_ok());
  }

  #[test]
  fn test_check_lam_against_mismatched_pi_fails() {
    let mut mctx = MetaContext::new();
    // E7: `Sort` levels are cumulative (`unify`'s own doc comment on its
    // `Sort`/`Sort` case) — a body whose type is `Sort 0` also legitimately
    // has type `Sort 1` (a `Prop` is a `Type` too), so that direction is no
    // longer a genuine mismatch. Use the OTHER direction instead (body type
    // `Sort 1`, expected return `Sort 0`) — cumulativity only ever goes
    // "up", never down, so this one must still fail.
    let term = lam(param(id("a"), crate::term::sort1()), var("a"));
    let core = lower(&mut mctx, &term);
    let expected = CoreTerm::Pi {
      dbg: DebugName::Anonymous,
      arg: Box::new(CoreTerm::Sort { level: 1 }),
      ret: Box::new(sort0()),
    };
    assert!(check(&mut mctx, &empty_ctx(), &empty_structs(), &core, &expected).is_err());
  }

  #[test]
  fn test_check_lam_against_unresolved_meta_synthesizes_pi() {
    // Checking a lambda against a completely unknown type (a bare meta)
    // must succeed by synthesizing a fresh Pi and binding the meta to it
    // — the "unannotated let" scenario.
    let mut mctx = MetaContext::new();
    let term = lam(param(id("a"), crate::term::sort0()), var("a"));
    let core = lower(&mut mctx, &term);
    let m = mctx.fresh_meta(CoreTerm::Sort { level: 1 });
    check(
      &mut mctx,
      &empty_ctx(),
      &empty_structs(),
      &core,
      &CoreTerm::Meta(m),
    )
    .unwrap();
    let solved = zonk(&mctx, &CoreTerm::Meta(m));
    match solved {
      CoreTerm::Pi { arg, .. } => assert_eq!(*arg, sort0()),
      other => panic!("expected Pi, got {other:?}"),
    }
  }

  // -------------------------------------------------------------------
  // The actual bug this whole effort targets: instantiate a polymorphic
  // `id`-like function via a fresh metavariable per call, apply it, and
  // confirm two unrelated calls (both named "A") resolve independently.
  // -------------------------------------------------------------------

  fn poly_id() -> CoreTerm {
    // {A : Type} -> A -> A — no global/free name inside (only the
    // Forall-bound "A"), so a scratch, throwaway `MetaContext` is fine:
    // nothing here needs to share atom identity with a caller's own.
    lower(
      &mut MetaContext::new(),
      &forall(param(id("A"), sort1()), pi(var("A"), var("A"))),
    )
  }

  #[test]
  fn test_infer_app_instantiates_forall_and_solves_argument_type() {
    // `f`'s TYPE (not `f` itself) is the polymorphic Forall — `infer(App)`
    // infers `fun`'s type via `ctx`, then instantiates ITS leading
    // Foralls, so `fun` must be a variable whose registered type is
    // `poly_id()`, not `poly_id()` spliced in directly as the term.
    let mut mctx = MetaContext::new();
    let f_atom = Atom::fresh();
    let arg_atom = Atom::fresh();
    let mut ctx = empty_ctx();
    ctx.insert(f_atom, poly_id());
    ctx.insert(arg_atom, sort0()); // some concrete value of type Sort0

    let app_term = CoreTerm::App {
      fun: Box::new(CoreTerm::Free(f_atom)),
      arg: Box::new(CoreTerm::Free(arg_atom)),
    };
    let result_ty = infer(&mut mctx, &ctx, &empty_structs(), &app_term).unwrap();
    // {A} -> A -> A applied to a value of type Sort0 must return Sort0.
    assert_eq!(zonk(&mctx, &result_ty), sort0());
  }

  #[test]
  fn test_two_calls_to_same_poly_function_instantiate_independently() {
    let mut mctx = MetaContext::new();
    let f_atom = Atom::fresh();
    let atom1 = Atom::fresh();
    let atom2 = Atom::fresh();
    let mut ctx = empty_ctx();
    ctx.insert(f_atom, poly_id());
    ctx.insert(atom1, sort0());
    ctx.insert(atom2, CoreTerm::Sort { level: 1 });

    let app1 = CoreTerm::App {
      fun: Box::new(CoreTerm::Free(f_atom)),
      arg: Box::new(CoreTerm::Free(atom1)),
    };
    let app2 = CoreTerm::App {
      fun: Box::new(CoreTerm::Free(f_atom)),
      arg: Box::new(CoreTerm::Free(atom2)),
    };
    let ty1 = infer(&mut mctx, &ctx, &empty_structs(), &app1).unwrap();
    let ty2 = infer(&mut mctx, &ctx, &empty_structs(), &app2).unwrap();
    // Each call's own instantiation must resolve to ITS OWN argument's
    // type, with no cross-contamination between the two calls' `A`s —
    // even though both calls go through the exact same `f_atom` /
    // `poly_id()` — because each `infer(App)` allocates its OWN fresh
    // metavariable via `instantiate_foralls`.
    assert_eq!(zonk(&mctx, &ty1), sort0());
    assert_eq!(zonk(&mctx, &ty2), CoreTerm::Sort { level: 1 });
  }

  #[test]
  fn test_check_against_forall_opens_with_rigid_not_meta() {
    // Checking the identity function `fn a => a` against its own
    // fully-general polymorphic type `{A : Type} -> A -> A` must succeed
    // WITHOUT solving "A" to anything concrete — it has to stay rigid
    // (the term must work for all A), unlike `infer`'s auto-instantiation
    // of a polymorphic value being *used*, which solves with a Meta.
    // `identity` is `fn a => a` with NO type annotation on `a` (`Hole`) —
    // a bare, self-contained Lam value, exactly how a real unannotated
    // lambda checked against an inferred/expected polymorphic type would
    // look. (A `Bound(0)` here instead of `Hole` would be malformed: this
    // Lam isn't itself nested inside a `Forall` binder, so it has no
    // enclosing binder for such an index to refer to.)
    let mut mctx = MetaContext::new();
    let identity = CoreTerm::Lam {
      dbg: DebugName::Named(id("a")),
      param_typ: Box::new(CoreTerm::Hole),
      body: Box::new(CoreTerm::Bound(0)),
    };
    let expected = poly_id(); // {A : Type} -> A -> A

    // `check` should strip the expected Forall by opening with a rigid
    // atom and recurse — succeeding with no metavariables ever created.
    assert!(
      check(
        &mut mctx,
        &empty_ctx(),
        &empty_structs(),
        &identity,
        &expected
      )
      .is_ok()
    );
  }

  // -------------------------------------------------------------------
  // App against an unresolved function type (synthesizes via expect_pi)
  // -------------------------------------------------------------------

  #[test]
  fn test_app_with_meta_function_type_synthesizes_pi() {
    // `fun` is a variable whose OWN type is unknown (e.g. an unannotated
    // `let f = ... in f x`) — modeled as `f_atom : Meta(fun_ty_meta)`, not
    // as the meta spliced in directly as the applied term.
    let mut mctx = MetaContext::new();
    let fun_ty_meta = mctx.fresh_meta(CoreTerm::Sort { level: 1 });
    let f_atom = Atom::fresh();
    let arg_atom = Atom::fresh();
    let mut ctx = empty_ctx();
    ctx.insert(f_atom, CoreTerm::Meta(fun_ty_meta));
    ctx.insert(arg_atom, sort0());

    let app_term = CoreTerm::App {
      fun: Box::new(CoreTerm::Free(f_atom)),
      arg: Box::new(CoreTerm::Free(arg_atom)),
    };
    infer(&mut mctx, &ctx, &empty_structs(), &app_term).unwrap();
    // fun_ty_meta must have been solved to some Pi taking a Sort0 argument.
    match zonk(&mctx, &CoreTerm::Meta(fun_ty_meta)) {
      CoreTerm::Pi { arg, .. } => assert_eq!(*arg, sort0()),
      other => panic!("expected Pi, got {other:?}"),
    }
  }

  // -------------------------------------------------------------------
  // infer: Lit / Con / Match — the extended scope
  // -------------------------------------------------------------------

  #[test]
  fn test_infer_num_and_str_literals_get_distinct_primitive_types() {
    use crate::term::{num, str};
    let mut mctx = MetaContext::new();
    let num_core = lower(&mut mctx, &num(1));
    let num_ty = infer(&mut mctx, &empty_ctx(), &empty_structs(), &num_core).unwrap();
    let str_core = lower(&mut mctx, &str("x"));
    let str_ty = infer(&mut mctx, &empty_ctx(), &empty_structs(), &str_core).unwrap();
    assert!(matches!(num_ty, CoreTerm::Free(_)));
    assert!(matches!(str_ty, CoreTerm::Free(_)));
    assert_ne!(num_ty, str_ty, "I64 and String must be different types");
    // Same primitive referenced twice must infer to the SAME type — the
    // shared `mctx`'s own atom table makes this automatic.
    let num_core2 = lower(&mut mctx, &num(2));
    let num_ty2 = infer(&mut mctx, &empty_ctx(), &empty_structs(), &num_core2).unwrap();
    assert_eq!(num_ty, num_ty2);
  }

  #[test]
  fn test_infer_if_requires_matching_branch_types() {
    use crate::term::{if_term, num, str};
    let mut mctx = MetaContext::new();
    // `cond`'s declared param type is `var("Bool")` — a bare global
    // reference that lowers to the SAME atom `infer_lit`'s `If` handling
    // checks `cond` against internally (both go through the shared
    // `mctx`'s own atom table), so the check succeeds without needing a
    // real Bool inductive definition.

    // fn cond : Bool => if cond then 1 else 2   (matching I64 branches — ok)
    let matching = lam(
      param(id("cond"), var("Bool")),
      if_term(var("cond"), num(1), num(2)),
    );
    let matching_core = lower(&mut mctx, &matching);
    let ty = infer(&mut mctx, &empty_ctx(), &empty_structs(), &matching_core).unwrap();
    assert!(matches!(ty, CoreTerm::Pi { .. }));

    // fn cond : Bool => if cond then 1 else "two"   (mismatched — must fail)
    let mismatched = lam(
      param(id("cond"), var("Bool")),
      if_term(var("cond"), num(1), str("two")),
    );
    let mismatched_core = lower(&mut mctx, &mismatched);
    assert!(infer(&mut mctx, &empty_ctx(), &empty_structs(), &mismatched_core).is_err());
  }

  #[test]
  fn test_infer_match_unifies_all_branch_types() {
    use crate::term::{case, match_term, num, str};
    let mut mctx = MetaContext::new();
    // fn xs => match xs { a => 1, b => 2 }  (both branches I64 — ok)
    let matching = lam(
      param(id("xs"), sort1()),
      match_term(
        var("xs"),
        vec![case(id("a"), vec![], num(1)), case(id("b"), vec![], num(2))],
      ),
    );
    let matching_core = lower(&mut mctx, &matching);
    assert!(infer(&mut mctx, &empty_ctx(), &empty_structs(), &matching_core).is_ok());

    // fn xs => match xs { a => 1, b => "two" }  (mismatched — must fail)
    let mismatched = lam(
      param(id("xs"), sort1()),
      match_term(
        var("xs"),
        vec![
          case(id("a"), vec![], num(1)),
          case(id("b"), vec![], str("two")),
        ],
      ),
    );
    let mismatched_core = lower(&mut mctx, &mismatched);
    assert!(infer(&mut mctx, &empty_ctx(), &empty_structs(), &mismatched_core).is_err());
  }

  #[test]
  fn test_infer_con_returns_inductive_type_atom() {
    use crate::term::constructor;
    let mut mctx = MetaContext::new();
    let con = constructor(id("empty"), crate::term::NamePath::top("List"), vec![]);
    let ty = infer(
      &mut mctx,
      &empty_ctx(),
      &empty_structs(),
      &CoreTerm::Con(crate::core_term::CoreConstructor {
        name: con.name().clone(),
        typ_name: crate::term::GlobalRef::Local(con.typ_name().clone()),
        num_args: con.num_args(),
        args: vec![],
      }),
    )
    .unwrap();
    assert_eq!(
      ty,
      CoreTerm::Free(
        mctx.intern(crate::term::GlobalRef::Local(crate::term::NamePath::top(
          "List"
        )))
      )
    );
  }
}
