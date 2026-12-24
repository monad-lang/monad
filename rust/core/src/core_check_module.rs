//! Module-level parity harness — Phases 3-4 of
//! `plans/implementations/typechecker-de-bruijn-core.md`.
//!
//! Runs the new `CoreTerm`/`core_check` pipeline against real, parsed
//! `.mo` source, one top-level `def` at a time, and reports per-def
//! success/failure/skip. **This does not replace or gate the real
//! checker** — `core/src/eval/type.rs`'s `type_check`/`type_check_module_decls`
//! remain the sole authoritative path; nothing here is wired into the CLI
//! or `cargo run -- test`. This is purely a measurement tool for tracking
//! how far the new checker's real-file coverage has gotten.
//!
//! `Bool`/`I64`/`String`/etc. are NOT a special hardcoded "primitive"
//! category here — they're ordinary `type` declarations (with native
//! representations) living in `init/prelude.mo`, resolved the exact same
//! way as any other loaded name. This harness gets its ground truth for
//! "what names exist and what are their real (already-elaborated) types"
//! from the SAME machinery the real checker uses:
//! - `crate::term::module::default_modules()` — loads and fully
//!   type-checks prelude/id/io/number/math/string/init/process, exactly
//!   as the CLI does. Every `def`'s and every inductive constructor's
//!   type is read directly from this — never re-derived.
//! - `crate::eval::r#type::elaborate_decls` — the real implicit-`Forall`
//!   elaboration pass (adds `{A : Type}` for a `def`'s free lowercase
//!   type variables), run on the file being checked before anything else
//!   touches it, using `default_modules()`'s actual known-names set.
//! - `crate::eval::macro_expand::expand_macros` — real macro expansion,
//!   run immediately after elaboration, matching
//!   `type_check_module_decls`'s own pipeline order and this whole
//!   redesign's standing rule that lowering must run strictly after
//!   macro expansion (`Quote`/hygiene need names).
//!
//! Everything downstream of that (lowering `Term`→`CoreTerm`, and
//! `core_check::infer`/`check`) is this redesign's own new code — that's
//! the actual thing being measured.
//!
//! Still-deliberate gaps in this increment:
//! - `use`-declared modules outside `default_modules()`'s fixed embedded
//!   set (e.g. `std.test`) ARE now loaded on demand, from disk, via the
//!   real recursive loader (`term::module::load_module_files`, with
//!   `SearchPaths` anchored at the repo root — see `repo_search_paths`),
//!   and their own defs/inductives/infix operators are registered exactly
//!   like `default_modules()`'s are. This also fully type-checks each
//!   loaded dependency with the OLD checker, as a side effect of loading
//!   it (required for it to be usable as `loaded` context at all).
//! - `type`/`instance` declarations in the file being checked itself are
//!   still skipped as top-level decls, not checked — only their
//!   constructors/class methods get registered (via `register_type_decls`/
//!   `register_inductive`), so other `def`s can reference them.
//!   `instance` bodies specifically are never checked at all — see the
//!   typeclass note below.
//! - Native-op signatures (`Ntv`) are treated as opaque and trusted
//!   against whatever the call site expects (mirrors the real checker's
//!   own `Ntv` handling exactly) — not a real signature registry, but not
//!   an unconditional `CannotInfer` either.
//! - Struct literals (`Lit(StructLit)`) still can't be inferred/checked at
//!   all — `core_check::infer_lit` unconditionally returns `CannotInfer`.
//!   The real checker resolves a struct literal's constructor by reading
//!   its STRUCT NAME off the *expected* type (`eval/type.rs`'s `Lit`/
//!   `StructLit` arm, keyed on `expected_type` being a `Var` naming an
//!   inductive) — replicating that here needs `core_check::check` to
//!   consult module-level struct/inductive definitions
//!   (`ModuleCheckEnv`'s `known_globals`/an inductive registry), which
//!   `core_check.rs` deliberately has no access to today (it only knows
//!   about `TyCtx`, not "which fields does struct X have"). Not attempted
//!   in this increment — affects `examples/structs.mo` (mostly) and
//!   `examples/optics.mo` (partially).
//! - **Typeclass method dispatch is a coarse approximation, not real
//!   dictionary passing** — `register_inductive` registers each class
//!   method (`BEq.beq`, `Append.append`) under its CLASS's declared
//!   signature (e.g. `{A : Type} -> A -> A -> Bool`), reusing the same
//!   already-elaborated type `eval::type::elaborate_inductive` computes
//!   for it, with no check that an instance actually exists for whatever
//!   `A` gets solved to. Good enough for ordinary application/unification
//!   to type-check correctly in the common case (this is precisely what
//!   unblocked `std/list.mo`'s remaining defs — see below) but doesn't
//!   validate instance existence or resolve to a specific instance's
//!   implementation. Real compile-time instance resolution via dictionary
//!   passing (inserting explicit dictionary arguments at call sites,
//!   validating an instance exists) is a separate, already-tracked goal —
//!   see `plans/implementations/dictionary-passing-instance-resolution.md`
//!   — and this harness's approximation is deliberately a stepping stone
//!   toward it, not a competing design: once real dictionary elaboration
//!   exists, a class method reference should resolve through THAT
//!   machinery (an elaborated dictionary-parameter application) rather
//!   than this coarse "just use the class's bare signature" registration.
//!
//! **`Decl::Open` handling**: `open X` makes every name `X` exports
//! resolvable unqualified (`open Bool` → bare `true` means `Bool.true`).
//! Reusing the real ground truth again rather than reinventing
//! resolution: `crate::term::ModulePath::open(&self, opens: &Vec<&Open>)
//! -> Vec<ModulePath>` (already used by the real `Scope`/`GlobalScope`
//! machinery) computes, for one fully-qualified name, every short form
//! the currently-active `open`s make it reachable under. This harness
//! runs that over every name in `known_globals` (every `default_modules()`
//! def/constructor, plus the file's own) against the *active* opens
//! (`ModuleCheckEnv`'s loaded prelude module's own opens — which the real
//! `Scope` also always chains in, since prelude's `open Bool` etc. are
//! meant to be ambiently available everywhere — plus the file's own
//! `Decl::Open`s), producing an unqualified-name → `Atom` alias table fed
//! into `lower_core::LowerConfig::unqualified_aliases`.
//!
//! `ModuleCheckEnv` bundles the expensive-to-build ground truth
//! (`default_modules()`'s full load-and-typecheck, plus the `ctx`/`infix`/
//! `known_globals` derived from it) into one explicit struct that callers
//! construct and pass in, rather than hiding it behind a process-wide
//! lazy static — the cost and the dependency are both visible at every
//! call site that needs them.

use crate::core_check::{
  ClassMethodInfo, ConstructorInfo, DictScope, InferError, KnownClassMethods, KnownInstanceInfo,
  KnownInstances, StructFields, StructInfo, StructKind, TyCtx, body_is_reducible_eliminator,
  body_should_be_unfoldable, check, desugar_struct_literals, head_atom_of, infer, is_class_atom,
};
use crate::core_program::{
  CheckedCoreDef, CoreConstructorInfo, CoreInductiveInfo, CoreInstanceInfo, CoreProgram,
};
use crate::core_term::{Atom, AtomTable, CoreLit, CoreTerm, DebugName, close, open_with};
use crate::core_unify::{MetaContext, UnifyError, generalize, zonk};
use crate::eval::macro_expand::expand_macros;
use crate::eval::termination::check_termination_all;
use crate::eval::r#type::{TypeError, check_strict_positivity, elaborate_decls};
use crate::lower_core::{LowerConfig, LowerContext, LowerError, def_param_names, lower_term};
use crate::parser::{ModuleContext, parse_file};
use crate::raise_core::raise_core;
use crate::term::module::{LoadedModules, ScopeError, default_modules, load_module_files};
use crate::term::{
  Decl, Def, GlobalRef, Identifier, Inductive, InductiveVariant, Instance, ModulePath, NamePath,
  NameRef, Named, Open, OpenFilter, Operator, QualifiedName, SearchPaths, SourceContext,
  SourceRange, Term, TypeConstraint, Typed, constructor, def, forall,
};
use crate::{AtomPathMap, Map, Set};

/// `init/prelude.mo`'s own module path — `'prelude` (with the leading
/// apostrophe) is the exact internal path `term::module::init_module`
/// loads it under; duplicated here (rather than exported) since it's an
/// internal implementation detail of module loading, not public API.
/// Used to find prelude's own `open` declarations (`open Bool`, `open
/// Unit`, ...), which the real `GlobalScope` always chains into every
/// module's resolution — see `GlobalScope::for_module`'s "opens from
/// current module and prelude" handling.
fn prelude_path() -> ModulePath {
  ModulePath::top("'prelude")
}

/// Search paths anchored at the repo root (the parent of the `core` crate's
/// own manifest dir), used to resolve `use`-declared modules that live on
/// disk outside `default_modules()`'s fixed embedded set (e.g. `std.test`,
/// `std.show`) — mirrors the CLI's own `build_default_search_paths`
/// (`lib.rs`), minus the CWD/`MONAD_PATH` bits this harness doesn't need.
fn repo_search_paths() -> SearchPaths {
  SearchPaths::new(vec![crate::repo_root()])
}

/// Everything `check_module_source` needs that's expensive to build
/// (`default_modules()` parses and fully type-checks
/// prelude/id/io/number/math/string/init/process) and doesn't change
/// between calls — built explicitly by the caller via `ModuleCheckEnv::new()`
/// and passed in, rather than hidden behind a process-wide lazy static:
/// callers control exactly when that cost is paid and the dependency is
/// visible in every signature that needs it.
pub struct ModuleCheckEnv {
  loaded: LoadedModules,
  /// Every `default_modules()` `def`/constructor's REAL, already-elaborated
  /// type, lowered once and keyed by its atom.
  ctx: TyCtx,
  infix: Map<Operator, NamePath>,
  /// Every registered name's global reference → its atom — the input
  /// `compute_unqualified_aliases` needs to work out what a file's active
  /// `open`s make reachable unqualified.
  known_globals: Map<GlobalRef, Atom>,
  /// Every known struct-like inductive's field names/types — see
  /// `core_check::StructFields`'s doc comment.
  structs: StructFields,
  /// Global-name interning table, populated while building the rest of
  /// this ground truth — `check_module_source` clones this to seed its
  /// own per-call `MetaContext` (`MetaContext::new_with_atoms`), so a
  /// name interned here (e.g. "Bool", from `default_modules()`) and the
  /// same name referenced again while checking a file resolve to the
  /// identical `Atom`, without a process-wide global.
  atoms: AtomTable,
}

impl ModuleCheckEnv {
  pub fn new() -> Self {
    let loaded = default_modules().expect("default_modules() must load");
    let mut atoms = AtomTable::new();
    let GroundTruth {
      ctx,
      infix,
      known_globals,
      structs,
    } = ground_truth_from_loaded(&loaded, &mut atoms);
    Self {
      loaded,
      ctx,
      infix,
      known_globals,
      structs,
      atoms,
    }
  }
}

/// Build the same kind of ground truth `ModuleCheckEnv::new()` builds from
/// `default_modules()` (every currently-loaded module's def/constructor
/// types, infix operators, and struct-field registrations), but from
/// WHATEVER `LoadedModules` the caller has — not hardcoded to
/// `default_modules()`'s fixed 8-file set. Needed by
/// `type_check_module_decls_new` (B0c of
/// `plans/implementations/typechecker-de-bruijn-core.md`'s cutover phase),
/// which is called for arbitrary modules being loaded from disk (where
/// `loaded` is whatever's been loaded so far, not the fixed default set) —
/// factored out so the real cutover entry point and this harness's own
/// `ModuleCheckEnv` share one implementation rather than drifting apart.
///
/// KNOWN GAP: this registers every def from every loaded module into one
/// flat, ungated namespace (both bare and qualified names) — there is no
/// per-consuming-module scoping here at all, so neither `use Module
/// {name}` selective-import filtering nor `priv`/`pub` visibility
/// (`visibility-declarations.md`) is enforced by this checker. (Scope
/// resolution proper — `GlobalScopeData::from_module`/`from_modules` in
/// `term/module.rs`, always used by the LSP and by every checked module's
/// own `Scope` — DOES enforce both, since it works directly off each
/// decl's own `vis` field regardless of which checker validated it — see
/// `DefRef.vis`/`Visibility::Priv` filtering there.) Closing this gap for
/// THIS checker's own flat namespace means giving it real per-module
/// scoped resolution here, which is a substantially larger, separate
/// undertaking than adding `priv`/`pub` itself — tracked as follow-up
/// work, not attempted in this pass.
pub struct GroundTruth {
  pub ctx: TyCtx,
  pub infix: Map<Operator, NamePath>,
  pub known_globals: Map<GlobalRef, Atom>,
  pub structs: StructFields,
}

pub fn ground_truth_from_loaded(loaded: &LoadedModules, atoms: &mut AtomTable) -> GroundTruth {
  let mut infix = Map::new();
  for module in loaded.modules() {
    for infix_ctx in module.infix() {
      infix.insert(infix_ctx.operator().clone(), infix_ctx.name().clone());
    }
  }
  let mut ctx: TyCtx = TyCtx::new();
  let mut known_globals: Map<GlobalRef, Atom> = Map::new();
  let mut structs = StructFields::new();
  let config = LowerConfig {
    infix: infix.clone(),
    ..Default::default()
  };
  // E7: `Type`/`Prop`/`Pred` used AS VALUES (`get_sort Type`, not just as
  // types themselves) — the OLD checker resolves these via its own,
  // entirely separate `Module::get_def_refs`/`Builtins` mechanism
  // (`term/module.rs`: "Type" -> `sort1()`, both term AND type; "Prop"/
  // "Pred" -> `sort0()`, both term and type — "Pred" is a plain alias for
  // "Prop", same value), never routed through the ordinary `.mo`-file def
  // registration this checker's own `ctx`/`known_globals` are built from.
  // Registered here so both this diagnostic harness AND the real
  // `type_check_module_decls_new` entry point (which also calls this
  // function) see them, since the runtime's own evaluation of a raised
  // `Free`/`Var` reference to "Type"/"Prop"/"Pred" already goes through
  // that same separate `Builtins` mechanism regardless of which checker
  // validated it.
  for (name, sort) in [
    ("Type", CoreTerm::Sort { level: 1 }),
    ("Prop", CoreTerm::Sort { level: 0 }),
    ("Pred", CoreTerm::Sort { level: 0 }),
  ] {
    let path = NamePath::top(name);
    let atom = atoms.intern(GlobalRef::Local(path.clone()));
    known_globals.insert(GlobalRef::Local(path), atom);
    ctx.insert(atom, sort);
  }
  for module in loaded.modules() {
    for def_ctx in module.defs() {
      let def: &Def = def_ctx;
      let atom = atoms.intern(GlobalRef::Local(def.name.clone()));
      known_globals.insert(GlobalRef::Local(def.name.clone()), atom);
      let ty_c = lower_term(
        &mut LowerContext::with_config(config.clone(), atoms),
        &def.typ,
      )
      .ok();
      if let Some(ty_c) = &ty_c {
        ctx.insert(atom, ty_c.clone());
      }
      register_def_params(&mut structs, atom, &def.term, &config, atoms);
      // A def's own name (e.g. `greet`) may be bare, without its enclosing
      // module's path prefix, but external references still qualify it
      // (`mylib.greet` legacy-dotted, `mylib::greet` qualified), which
      // `lower_term` resolves to *different* atoms (atoms are keyed by
      // the full spelling, per `GlobalRef`). Register those atoms too so
      // all forms type-check to the same type.
      let qualified_name = QualifiedName {
        module: module.path().clone(),
        name: def.name.clone(),
      };
      let flat = qualified_name.to_flat_name_path();
      if flat != def.name {
        let flat_atom = atoms.intern(GlobalRef::Local(flat.clone()));
        known_globals.insert(GlobalRef::Local(flat), flat_atom);
        if let Some(ty_c) = &ty_c {
          ctx.insert(flat_atom, ty_c.clone());
        }
        let qualified_atom = atoms.intern(GlobalRef::Qualified(qualified_name.clone()));
        known_globals.insert(GlobalRef::Qualified(qualified_name), qualified_atom);
        if let Some(ty_c) = &ty_c {
          ctx.insert(qualified_atom, ty_c.clone());
        }
      }
    }
    for ind in module.inductives() {
      register_inductive(
        &mut ctx,
        &mut known_globals,
        &mut structs,
        ind,
        &config,
        atoms,
        Some(module.path()),
      );
    }
  }
  GroundTruth {
    ctx,
    infix,
    known_globals,
    structs,
  }
}

/// Every class method's atom, across every loaded module's classes plus
/// the file's own — see `core_check::KnownClassMethods`'s doc comment.
/// Dispatch is always on the class's FIRST param (`class_param_name`)
/// alone, even for a multi-param class (`class HMul A B C {...}`) — every
/// multi-param class instance in practice is homogeneous across its
/// params (`instance HMul F64 F64 F64`, never e.g. both `HMul I64 I64
/// I64` and `HMul I64 F64 F64` for the same first arg), matching
/// `collect_known_instances`'s own key (also just the first arg). A
/// class with zero params can't be dispatched on at all — skipped, same
/// as `ind.variant() != Class`.
fn collect_known_class_methods(
  loaded: &LoadedModules,
  expanded: &[SourceContext<Decl>],
  atoms: &mut AtomTable,
) -> KnownClassMethods {
  let mut out = KnownClassMethods::new();
  let mut visit = |ind: &Inductive, atoms: &mut AtomTable| {
    if *ind.variant() != InductiveVariant::Class {
      return;
    }
    let Some(param) = ind.params().first() else {
      return;
    };
    let Some(cons) = ind.constructors().first() else {
      return;
    };
    let default_type = param.default.as_deref().and_then(term_head_path);
    for method in &cons.params {
      let method_path = ind
        .name()
        .extend_borrowed(&NamePath::single(method.name.clone()));
      let atom = atoms.intern(GlobalRef::Local(method_path));
      out.insert(
        atom,
        ClassMethodInfo {
          class_path: GlobalRef::Local(ind.name().clone()),
          class_param_name: param.name.clone(),
          class_param_names: ind.params().iter().map(|p| p.name.clone()).collect(),
          method_name: method.name.clone(),
          default_type: default_type.clone(),
        },
      );
    }
  };
  for module in loaded.modules() {
    for ind in module.inductives() {
      visit(ind, atoms);
    }
  }
  for decl in expanded {
    if let Decl::Type(ind) = &**decl {
      visit(ind, atoms);
    }
  }
  out
}

/// One class method as the checker needs it: its name (for dictionary
/// position), its declared type, and its DEFAULT body if the class supplies
/// one. A default lets `check_one_instance_new` splice an implementation into
/// an instance that omits the method -- the same rule the self-hosted
/// `promote_methods` applies.
#[derive(Debug, Clone)]
struct ClassMethodSpec {
  name: Identifier,
  typ: Term,
  default: Option<Term>,
}

/// A class's own parameter names (for specializing a default at an instance)
/// and its declared methods, in declaration order.
#[derive(Debug, Clone)]
struct ClassMethods {
  params: Vec<Identifier>,
  methods: Vec<ClassMethodSpec>,
}

/// A class's own declared methods, in declaration order — needed to
/// build a dictionary `Con` value from an `instance`'s `impls_map` (a
/// `Map<Identifier, Def>`, unordered by name): a `Con`'s `args` are
/// positional, so an instance's method implementations must be placed in
/// exactly the same order the class declared them in, not whatever order
/// they happen to be written in the `instance` block itself (which the
/// language doesn't require to match).
fn collect_class_method_order(
  loaded: &LoadedModules,
  expanded: &[SourceContext<Decl>],
) -> Map<NamePath, ClassMethods> {
  let mut out = Map::new();
  let mut visit = |ind: &Inductive| {
    if let Some(methods) = class_methods_of(ind) {
      out.insert(ind.name().clone(), methods);
    }
  };
  for module in loaded.modules() {
    for ind in module.inductives() {
      visit(ind);
    }
  }
  for decl in expanded {
    if let Decl::Type(ind) = &**decl {
      visit(ind);
    }
  }
  out
}

/// The classes reachable from a capture's module list, WITHOUT cloning the
/// declarations (this runs on every macro expansion; the capture is the whole
/// init package plus the file's dependency closure).
fn collect_classes_from_modules(
  loaded: &LoadedModules,
  modules: &[(ModulePath, Vec<SourceContext<Decl>>)],
) -> Map<NamePath, ClassMethods> {
  let mut out = Map::new();
  let mut visit = |ind: &Inductive| {
    if let Some(methods) = class_methods_of(ind) {
      out.insert(ind.name().clone(), methods);
    }
  };
  for module in loaded.modules() {
    for ind in module.inductives() {
      visit(ind);
    }
  }
  for (_, decls) in modules {
    for ctx in decls {
      if let Decl::Type(ind) = ctx.value() {
        visit(ind);
      }
    }
  }
  out
}

fn class_methods_of(ind: &Inductive) -> Option<ClassMethods> {
  if *ind.variant() != InductiveVariant::Class {
    return None;
  }
  let cons = ind.constructors().first()?;
  Some(ClassMethods {
    params: ind.params().iter().map(|p| p.name.clone()).collect(),
    methods: cons
      .params
      .iter()
      .map(|p| ClassMethodSpec {
        name: p.name.clone(),
        typ: (*p.typ).clone(),
        default: p.default.as_deref().cloned(),
      })
      .collect(),
  })
}

/// The Def that splices `spec`'s class default into an instance: the class
/// method's type and body specialized at the instance's arguments (`A` ->
/// `Bool`) — the host counterpart of the self-hosted `subst_class_params` in
/// `promote_methods`.
fn default_instance_method(
  spec: &ClassMethodSpec,
  params: &[Identifier],
  args: &[Term],
  body: &Term,
) -> Def {
  let mut typ = spec.typ.clone();
  let mut body = body.clone();
  for (param_name, arg) in params.iter().zip(args.iter()) {
    let nr = NameRef::Id(param_name.clone());
    typ = crate::eval::macro_expand::subst_var_under_forall(typ, &nr, arg);
    body = crate::eval::macro_expand::subst_var_under_forall(body, &nr, arg);
  }
  def(
    NamePath::single(spec.name.clone()),
    Vec::new(),
    typ,
    body,
    Vec::new(),
  )
}

/// Can this instance argument be injected into a class method's type by the
/// source-level substitution? Only a plain single-identifier type head is
/// safe: a dotted name (`Json.Number`) or an application (`(BTreeMap String
/// Json)`) arrives as a `Var`/`App` whose elaborated form differs from the
/// raw term, and substituting it produces a type the checker cannot unify
/// with the instance's written method. Those instances stay on the
/// pre-existing unchecked path.
fn simple_type_arg(arg: &Term) -> bool {
  match arg {
    Term::Ctx { term, .. } => simple_type_arg(term),
    Term::Var {
      name: NameRef::Id(_),
    } => true,
    _ => false,
  }
}

/// Fill every instance's missing class-DEFAULTED methods, in place, before
/// checking/evaluation — the host counterpart of the self-hosted
/// `promote_instance_defs`/`promote_methods`.
///
/// Without it, a defaulted method is absent from `Instance.impls_map` and
/// `Instance.cons`: a class-method call to it cannot be dispatched (the
/// checker falls back to the abstract signature and treats the first
/// argument as the dictionary), and the runtime dictionary has fewer fields
/// than the class declares (`value is not a constructor`). The default body
/// is specialized at the instance's type arguments (`A` -> `Bool`); a
/// one-parameter class's unparenthesized application (`BEq BTreeMap K V`) is
/// folded into the single applied type first.
pub(crate) fn expand_instance_defaults(
  loaded: &LoadedModules,
  modules: &mut [(ModulePath, Vec<SourceContext<Decl>>)],
) {
  let classes = collect_classes_from_modules(loaded, modules);
  for (_, decls) in modules.iter_mut() {
    for ctx in decls.iter_mut() {
      let Decl::Ins(ins) = ctx.value() else {
        continue;
      };
      let Some(info) = classes.get(&ins.class_name) else {
        continue;
      };
      let missing = info
        .methods
        .iter()
        .any(|m| !ins.impls_map.contains_key(&m.name) && m.default.is_some());
      if !missing {
        continue;
      }
      // Specialize only when the instance supplies exactly one argument per
      // class parameter. A dotted type name (`BEq Json.Number`) and an
      // unparenthesized application (`BEq BTreeMap K V`) both reach here as
      // MULTIPLE syntactic args for a one-parameter class, and folding them
      // is ambiguous (a qualified name is not an application). Those
      // instances stay on the pre-existing unchecked path rather than being
      // specialized at the wrong type.
      if ins.args.len() != info.params.len() || !ins.args.iter().all(simple_type_arg) {
        continue;
      }
      let mut impls: Vec<Def> = Vec::with_capacity(info.methods.len());
      for spec in &info.methods {
        if let Some(written) = ins.impls_map.get(&spec.name) {
          impls.push(written.clone());
          continue;
        }
        let Some(default_body) = &spec.default else {
          continue;
        };
        impls.push(default_instance_method(
          spec,
          &info.params,
          &ins.args,
          default_body,
        ));
      }
      let new_ins = crate::term::instance(
        Some(ins.name().clone()),
        ins.class_name.clone(),
        ins.constraints.clone(),
        ins.params.clone(),
        ins.args.clone(),
        impls,
        ins.attributes.clone(),
      );
      *ctx = ctx.with(Decl::Ins(new_ins));
    }
  }
}

/// Every `instance`'s `(class, concrete-type-head) -> instance-name`
/// entry, across every loaded module's instances plus the file's own —
/// see `core_check::KnownInstances`'s doc comment.
/// Needs `structs`/`atoms` (for `class_carries_dictionary`, to
/// compute each instance method's own `method_constraints` — see
/// `KnownInstanceInfo`'s doc comment) — called after `register_type_decls`
/// has fully populated `structs`, not at this file's original call site
/// (right after parsing, before any of those exist).
/// An instance whose first type argument's HEAD is one of its own type
/// variables (`instance {I} [IndexedMonad M] Monad (M I I)` — the
/// prelude's generic bridge) is deliberately NOT registered: this table
/// keys on the argument's concrete head path, and a variable has no path
/// — only a spelling. Registering it would silently collide with any
/// DEF's same-named type variable (`[Monad M]`, whose `M` atom resolves
/// by name to the bridge's key) and hand out the bridge as a garbage
/// dictionary, so it stays out entirely (the bridge is already documented
/// as never dispatching — see tuit.mo's `Monad (TuiT M I I)` note).
fn collect_known_instances(
  loaded: &LoadedModules,
  expanded: &[SourceContext<Decl>],
  structs: &StructFields,
  atoms: &mut AtomTable,
) -> KnownInstances {
  let mut out = KnownInstances::new();
  let mut visit = |instance: &crate::term::Instance, atoms: &mut AtomTable| {
    let Some(first_arg) = instance.args.first() else {
      return;
    };
    // A variable-headed instance can never be keyed here (see this
    // function's doc comment) — detect the instance's own declared
    // variable names (its `params` plus its constraint vars) at the head
    // of its first type argument's application spine and skip.
    // Interleave the App walk with Ctx unwrapping — a type argument's
    // spine can arrive Ctx-wrapped (`Ctx(App(Var M, Var I), Var I)`, the
    // parser attaches source context to instance arguments), and a plain
    // App-only walk stops at the wrapper without ever reaching the head
    // variable — which is exactly how the prelude's variable-headed
    // bridge (`Monad (M I) I`) previously slipped past this skip and got
    // itself registered under a variable's spelling.
    let is_own_var = |id: &Identifier| {
      instance.params.iter().any(|p| &p.name == id)
        || instance
          .constraints
          .iter()
          .any(|c| c.vars().iter().any(|v| v == id))
    };
    // A SYMMETRIC BRIDGE (`instance [Add A] HAdd A A A`): every argument
    // is a bare variable of the instance's own. Unlike the skipped shapes
    // below it needs no head to key on — it answers any call whose
    // params follow its variable pattern — so it registers under the
    // bridge key, and the selection consults it only after the direct
    // `(class, head)` lookup misses.
    let bridge_vars: Vec<Identifier> = instance
      .args
      .iter()
      .map_while(|arg| {
        let mut t = arg;
        while let Term::Ctx { term, .. } = t {
          t = term;
        }
        match t {
          Term::Var { name } => var_identifier(name).filter(|id| is_own_var(id)).cloned(),
          _ => None,
        }
      })
      .collect();
    let is_bridge = !bridge_vars.is_empty() && bridge_vars.len() == instance.args.len();
    let mut head = first_arg;
    loop {
      match head {
        Term::App { fun, .. } => head = fun,
        Term::Ctx { term, .. } => head = term,
        _ => break,
      }
    }
    if !is_bridge
      && let Term::Var { name } = head
      && let Some(id) = var_identifier(name)
      && is_own_var(id)
    {
      return;
    }
    let type_path = if is_bridge {
      crate::core_check::bridge_instance_key()
    } else {
      let Some(type_path) = term_head_path(first_arg) else {
        return;
      };
      type_path
    };
    // The same per-constraint decision `elaborate_constrained_type` makes
    // for a def — every constraint whose class carries a dictionary, on a
    // method with a real body — recorded per method so
    // `try_resolve_class_method` reads the promoted method's arity
    // instead of re-deriving it.
    let method_constraints: Map<Identifier, Vec<TypeConstraint>> = instance
      .impls_map
      .iter()
      .map(|(method_name, def)| {
        let wrapped = if body_is_real(&def.term) {
          instance
            .constraints
            .iter()
            .filter(|c| class_carries_dictionary(structs, atoms, c.class()))
            .cloned()
            .collect()
        } else {
          Vec::new()
        };
        (method_name.clone(), wrapped)
      })
      .collect();
    // Each constraint's variable, located by name in the instance's OWN
    // declared type argument's application spine (`TuiT M I I` -> `M` at
    // 0) — name equality is reliable here because the constraint variable
    // and the type argument share the instance declaration's one scope.
    // `resolve_instance_dict_args` uses this instead of guessing when the
    // constraint count and the concrete type's spine length don't line up.
    let constraint_positions: Map<Identifier, usize> = instance
      .constraints
      .iter()
      .filter_map(|c| {
        let var = c.vars().first()?.clone();
        constraint_var_position(first_arg, &var).map(|pos| (var, pos))
      })
      .collect();
    out.insert(
      (GlobalRef::Local(instance.class_name.clone()), type_path),
      KnownInstanceInfo {
        prefix: GlobalRef::Local(instance.name().clone()),
        args: instance.args.clone(),
        constraints: instance.constraints.clone(),
        method_constraints,
        constraint_positions,
        bridge_vars: if is_bridge { bridge_vars } else { Vec::new() },
      },
    );
  };
  for module in loaded.modules() {
    for instance in module.instances() {
      visit(instance, atoms);
    }
  }
  for decl in expanded {
    if let Decl::Ins(instance) = &**decl {
      visit(instance, atoms);
    }
  }
  out
}

/// The head `ModulePath` of a type-level application chain (`List A` ->
/// `List`, bare `List` -> `List`) — used to match an instance's own
/// first type argument (as written) against a concrete type's own path.
fn term_head_path(t: &Term) -> Option<GlobalRef> {
  match t {
    Term::Var { name } => match name {
      NameRef::Qn(qn) => Some(GlobalRef::Qualified((**qn).clone())),
      NameRef::Id(id) => Some(GlobalRef::Local(NamePath::single(id.clone()))),
      NameRef::Np(np) => Some(GlobalRef::Local(np.clone())),
      _ => None,
    },
    Term::App { fun, .. } => term_head_path(fun),
    Term::Ctx { term, .. } => term_head_path(term),
    _ => None,
  }
}

/// The bare identifier of a `NameRef` when it names a single, unqualified
/// thing (`Id` directly; nothing else qualifies — `Np` paths are ≥ 2
/// segments by construction, `Qn`/`Op`/... carry their own resolution
/// context). Used by `collect_known_instances` to test whether an
/// instance's first type argument is headed by one of its OWN variables.
fn var_identifier(name: &NameRef) -> Option<&Identifier> {
  match name {
    NameRef::Id(id) => Some(id),
    _ => None,
  }
}

/// The 0-based position of `var` within `first_arg`'s own application
/// spine (`TuiT M I I` -> `Some(0)` for `M`, `Some(1)` for the first `I`)
/// — how `collect_known_instances` records, per instance-level
/// constraint, which of the instance's declared type arguments the
/// constraint's variable actually is. `None` when `first_arg` isn't an
/// application at all (a bare type, `MockM` — an instance on it can't
/// have constraints on nested vars anyway) or the variable isn't a
/// top-level argument of it (the constraint is on the head itself, or
/// nested deeper than one level).
fn constraint_var_position(first_arg: &Term, var: &Identifier) -> Option<usize> {
  let mut args: Vec<&Term> = Vec::new();
  let mut head = first_arg;
  // Interleave the App walk with Ctx unwrapping, same as the variable-
  // headed-instance skip in `collect_known_instances`: instance type
  // arguments arrive Ctx-wrapped (`TuiT M I I` as
  // `Ctx(App(App(App(TuiT, M), I), I))`), and an App-only walk sees the
  // wrapper, collects no arguments at all, and reports every constraint
  // variable as unfindable — which left `KnownInstanceInfo::
  // constraint_positions` empty and forced `resolve_instance_dict_args`
  // onto its last-resort (wrong) positional guess.
  loop {
    match head {
      Term::App { fun, arg } => {
        args.push(arg);
        head = fun;
      }
      Term::Ctx { term, .. } => head = term,
      _ => break,
    }
  }
  args.reverse();
  args.iter().position(|arg| match arg {
    Term::Var {
      name: NameRef::Id(id),
    } => id == var,
    Term::Ctx { term, .. } => {
      matches!(term.as_ref(), Term::Var { name: NameRef::Id(id) } if id == var)
    }
    _ => false,
  })
}

impl Default for ModuleCheckEnv {
  fn default() -> Self {
    Self::new()
  }
}

/// Register every name a single `type` declaration introduces: ordinary
/// constructors for `Struct`/`Generic` inductives (`List`'s `empty`/
/// `cons`), or — for `class` declarations, which are themselves
/// represented as an `Inductive` with `variant() ==
/// &InductiveVariant::Class` and exactly one constructor whose `params`
/// are the class's methods (confirmed by reading
/// `Module::get_class_def_refs`, the real `Scope`'s own class-method
/// lookup helper) — each method (`BEq.beq`, `Append.append`).
/// `elaborate_decls` (already run on the whole file/on `default_modules()`
/// before this is called) has already wrapped each method's type in the
/// class's own implicit Foralls (`eval::type::elaborate_inductive`'s
/// `is_class` branch), so — same as for ordinary constructors — no
/// per-method elaboration step is needed here.
///
/// This is a coarse approximation, not real typeclass dictionary passing:
/// a method resolves to its CLASS's declared signature (e.g. `BEq.beq :
/// {A : Type} -> A -> A -> Bool`), with no check that an instance
/// actually exists for whatever `A` later gets solved to. That's enough
/// for ordinary application/unification to type-check correctly in the
/// common case (ordinary code calling a class method on a type that DOES
/// have an instance, which is the overwhelming majority of real usage) —
/// real per-instance dictionary resolution is a further, deeper gap (see
/// the module doc), not attempted here.
/// `module` is the declaring module's path when the inductive comes from
/// a LOADED module, and `None` for decls the file under check declares
/// itself. When present, the inductive and each of its constructors are
/// ALSO registered under their `Module::name` qualified spelling, so a
/// `NameRef::Qn` in a type (`std::list::List`) or in term position
/// (`std::list::List.cons`) resolves to the same atom as the bare form.
/// Defs get this treatment in `ground_truth` directly; without it here,
/// only defs were reachable qualified.
fn register_inductive(
  ctx: &mut TyCtx,
  known_globals: &mut Map<GlobalRef, Atom>,
  structs: &mut StructFields,
  ind: &Inductive,
  config: &LowerConfig,
  atoms: &mut AtomTable,
  module: Option<&ModulePath>,
) {
  // Register `name` under its qualified spelling too, sharing `local_atom`
  // so both spellings check identically.
  // Aliased onto the LOCAL atom rather than interned fresh: a type's
  // identity IS its atom, so a separate atom for the qualified spelling
  // would make `std::base::Ordering` a different type from `Ordering`.
  //
  // Applied to CONSTRUCTORS only, deliberately. The inductive's own name
  // cannot be aliased this way: `structs.inductive_paths`, `atom_paths`
  // and `compute_unqualified_aliases` are all keyed by atom and assume
  // ONE path per atom, so a second spelling makes those reverse lookups
  // return the qualified path and breaks class-method resolution
  // (`unresolved global: BEq.beq`) and inductive lookup
  // (`UnknownInductive`). A qualified TYPE reference resolves through
  // the scope's `qualified_refs` index instead (`term/module.rs`), which
  // is keyed by spelling and needs no atom aliasing.
  let register_qualified = |known_globals: &mut Option<&mut Map<GlobalRef, Atom>>,
                            atoms: &mut AtomTable,
                            name: &NamePath,
                            local_atom: Atom| {
    let Some(module) = module else { return };
    let qn = QualifiedName {
      module: module.clone(),
      name: name.clone(),
    };
    atoms.alias(GlobalRef::Qualified(qn.clone()), local_atom);
    // `known_globals` is INVERTED into `atom_paths` (one path per
    // atom) in `type_check_module_decls_new_inner`. That is safe only
    // when a `Local` entry also exists for this atom, because the
    // inversion prefers `Local`. An ordinary inductive's own bare name
    // is deliberately NOT in `known_globals` (see the
    // `inductive_paths` comment below), so adding ONLY a `Qualified`
    // entry for it makes the qualified spelling that atom's sole
    // recorded path -- which then beats `structs.inductive_paths` in
    // `core_check.rs`'s instance resolution
    // (`atom_paths.get(..).or_else(|| inductive_paths.get(..))`), the
    // `known_instances` lookup misses, and resolution degrades into a
    // pathological retry that exhausts memory on a whole-corpus check.
    if let Some(known_globals) = known_globals.as_mut() {
      known_globals.insert(GlobalRef::Qualified(qn), local_atom);
    }
  };
  if *ind.variant() == InductiveVariant::Class {
    let Some(cons) = ind.constructors().first() else {
      return;
    };
    for method in &cons.params {
      let method_path = ind
        .name()
        .extend_borrowed(&NamePath::single(method.name.clone()));
      let atom = atoms.intern(GlobalRef::Local(method_path.clone()));
      known_globals.insert(GlobalRef::Local(method_path), atom);
      if let Ok(ty_c) = lower_term(
        &mut LowerContext::with_config(config.clone(), atoms),
        &method.typ,
      ) {
        ctx.insert(atom, ty_c);
      }
    }
    // The class's own atom, registered as a "struct" type too — a
    // dictionary (an instance's own value) has exactly this shape: one
    // field per method, in declaration order — matching a `struct`'s
    // existing `StructFields` registration below almost exactly. The one
    // difference: each method's OWN surface type (`method.typ`) is
    // *individually* `Forall`-wrapped (per `elaborate_inductive`'s
    // class-branch, which wraps each method's type separately — NOT the
    // whole constructor once, the way a regular struct's `cons.typ` is),
    // over BOTH the class's own param AND, for a method like
    // `Foldable.foldr`, its own additional generics (`A`/`B`) — in no
    // guaranteed order. So instead of `peel_foralls`ing `cons.typ` as a
    // whole (the regular-struct approach, which doesn't apply here), peel
    // each method's OWN Forall chain one layer at a time, opening the
    // layer whose name matches the class's own declared param with ONE
    // shared, fresh atom (minted once, up front, so every field agrees
    // on the same concrete-type-to-be, the way a real instance's fields
    // must) — and any OTHER layer (a method-own generic, unrelated to the
    // class) with its own, independently-fresh atom.
    if let Some(class_param_name) = ind.params().first().map(|p| p.name.clone()) {
      let class_param_atom = Atom::fresh();
      let mut fields = Vec::with_capacity(cons.params.len());
      for method in &cons.params {
        if let Ok(method_ty_c) = lower_term(
          &mut LowerContext::with_config(config.clone(), atoms),
          &method.typ,
        ) {
          // Peel every leading `Forall` layer, substituting the class's
          // own param layer with the shared `class_param_atom` (dropped
          // from the result — a concrete instance fixes it) but, unlike
          // an earlier version of this loop, RE-WRAPPING any other
          // (method-own, e.g. `cons`'s own `A`) layer as a real `Forall`
          // again instead of also permanently opening it with its own
          // one-off fresh atom. That one-off atom used to leak into this
          // stored field type as if it were some fixed, already-concrete
          // type — harmless as long as only `project_dict_field` read
          // these fields (it only needs their NAMES/count, never the
          // type), but this same `fields` list also now backs `structs.
          // constructors`' `match_case_field_types` lookup (below),
          // which DOES use the type — feeding it a one-off hardcoded
          // atom instead of a real, freshly-instantiable `Forall` made
          // every use of a method with its own generic (`FromListLiteral
          // .cons`'s `A`, applied to a DIFFERENT concrete element type at
          // every list literal) fail to unify against the second and
          // subsequent call sites' own concrete argument type — two
          // unrelated rigid `Free` atoms can never unify with each other.
          let mut current = method_ty_c;
          let mut own_generics: Vec<(DebugName, CoreTerm, Atom)> = Vec::new();
          while let CoreTerm::Forall { dbg, typ, body } = current {
            if matches!(&dbg, DebugName::Named(n) if *n == class_param_name) {
              current = open_with(&body, &CoreTerm::Free(class_param_atom));
            } else {
              let atom = Atom::fresh();
              own_generics.push((dbg, *typ, atom));
              current = open_with(&body, &CoreTerm::Free(atom));
            }
          }
          let mut result = current;
          for (dbg, typ, atom) in own_generics.into_iter().rev() {
            result = CoreTerm::Forall {
              dbg,
              typ: Box::new(typ),
              body: Box::new(close(&result, atom)),
            };
          }
          fields.push((method.name.clone(), result));
        }
      }
      let class_atom = atoms.intern(GlobalRef::Local(ind.name().clone()));
      // Unlike a method (`BEq.eq`), nothing referenced the class's own
      // BARE name before D3 — a dictionary parameter's type (`BEq K`,
      // `App(Free(class_atom), ...)`) is the first thing that does, so it
      // needs `known_globals`/`atom_paths` registered here too, or
      // `raise_core` panics the moment any def's elaborated type or body
      // embeds a `Free(class_atom)` dictionary-type reference.
      known_globals.insert(GlobalRef::Local(ind.name().clone()), class_atom);
      // Also register the class's dictionary shape under `structs.
      // constructors`, keyed exactly the way `project_dict_field` builds
      // its projection (`Match{scrutinee, cases: [{name: class_path.
      // last(), ...}]}`, one field per method in this SAME declaration
      // order) — `match_case_field_types` (E2's real-field-types lookup,
      // used by `infer`'s own `Match` handling) only ever consults THIS
      // map, never `structs.structs` below. Without this, `infer`ring a
      // class-method call site's own dictionary projection (e.g. `[1, 2,
      // 3]`'s desugared `FromListLiteral.cons`, or `BEq.beq`'s instance
      // dict) always fell back to `Hole` for the projected method's type,
      // so applying it to concrete arguments never pinned down anything —
      // the class param stayed an unresolved meta with no head atom,
      // silently failing `try_resolve_class_method`'s later resolution
      // and leaving the call site un-desugared (evaluated via `eval.rs`'s
      // runtime class-dispatch fallback instead of the real instance).
      structs.inductives_with_ctors.insert(class_atom);
      structs.constructors.insert(
        (class_atom, ind.name().last().clone()),
        ConstructorInfo {
          param_atoms: vec![class_param_atom],
          field_names: fields.iter().map(|(name, _)| name.clone()).collect(),
          fields: fields.iter().map(|(_, ty)| ty.clone()).collect(),
          // A dictionary's methods are a flat record, not a dependent
          // telescope -- no method's type mentions an earlier method --
          // so there are no field binders to substitute.
          field_atoms: Vec::new(),
          // A class's own dictionary "constructor" is never index-
          // dependent the way a real GADT constructor can be (a class
          // like `BEq K` has no per-instance return-type INDEX to
          // refine) — `App(Free(class_atom), Free(class_param_atom))`
          // mirrors the class applied to its own declared param, so
          // Fix B's unification-based refinement (see
          // `ConstructorInfo::return_index_expr`'s own doc comment)
          // still succeeds trivially here without refining anything.
          return_index_expr: CoreTerm::App {
            fun: Box::new(CoreTerm::Free(class_atom)),
            arg: Box::new(CoreTerm::Free(class_param_atom)),
          },
        },
      );
      structs.structs.insert(
        class_atom,
        StructInfo {
          kind: StructKind::Class,
          opaque: ind.has_attr("opaque"),
          fields,
          defaults: Map::new(),
        },
      );
    }
  } else {
    for ctor in ind.constructors() {
      let ctor_atom = atoms.intern(GlobalRef::Local(ctor.name().clone()));
      known_globals.insert(GlobalRef::Local(ctor.name().clone()), ctor_atom);
      if let Ok(ctor_ty_c) = lower_term(
        &mut LowerContext::with_config(config.clone(), atoms),
        &ctor.typ,
      ) {
        ctx.insert(ctor_atom, ctor_ty_c);
      }
      register_qualified(&mut Some(known_globals), atoms, ctor.name(), ctor_atom);
    }
    // An ordinary (non-Class) inductive's own BARE name (`List`, `Option`)
    // never otherwise becomes a `known_globals` entry — only its
    // constructors (`List.cons`, `Option.some`) do, just above. But
    // `try_resolve_class_method` resolves a class param's concrete type by
    // looking up its atom's `ModulePath` (to key `known_instances` with —
    // e.g. `Foldable T` unifying `T := Option`), and without ANY record of
    // "Option"'s own atom, that lookup silently fails, resolution bails
    // out, and the call falls through to `eval.rs`'s OLD runtime
    // class-dispatch fallback (whichever instance happens to be tried
    // first — wrong result, not even an error). Recorded into `structs`'
    // own `inductive_paths` — NOT `known_globals` — deliberately: see
    // `StructFields::inductive_paths`'s doc comment for why inserting it
    // into `known_globals` (which also feeds `open`-based unqualified-name
    // aliasing) is the wrong place for this.
    let inductive_atom = atoms.intern(GlobalRef::Local(ind.name().clone()));
    structs
      .inductive_paths
      .insert(inductive_atom, GlobalRef::Local(ind.name().clone()));
    // An ordinary inductive's own bare name (`I64`, `Bool`, `List`) was
    // never given a `ctx` (kind) entry either, for the same "never
    // needed before" reason as the `known_globals` gap just above — but
    // unlike that one, this DOES matter for genuinely dependent explicit
    // Pi telescopes (`def f (A : Type) (a : A) : ...`), where a concrete
    // type like `I64`/`Bool` is passed as an ordinary VALUE argument for
    // `A` and needs its own kind (`Type`/`Sort n`) inferred to check that
    // argument — without this, `infer`ring `Free(inductive_atom)` here
    // always failed with `UnboundVariable`, the second half of the
    // `Eq.rec`/dependent-Pi bug (see `plans/implementations/evaluator-
    // recursion-and-eq-rec-followup.md`, Part 3 Fix A — this fix and the
    // `pi_named_with_mult` one are both needed together). `ind.typ()` is
    // the inductive's own declared kind (its own param `Pi`-chain ending
    // in `Sort n`/`Prop`/`Type`, e.g. `Sort 1 -> A -> A -> Prop` for
    // `Eq`) — lowered the same way a constructor's own type is, just
    // above.
    if let Ok(kind_c) = lower_term(
      &mut LowerContext::with_config(config.clone(), atoms),
      ind.typ(),
    ) {
      ctx.insert(inductive_atom, kind_c);
    }
    // The inductive's own name, so `(x : std::base::Ordering)` is the
    // same type as `(x : Ordering)`. Safe only because every atom-keyed
    // reverse lookup now resolves the ambiguity toward the `Local`
    // spelling -- `AtomTable::path_of`, the `known_globals` inversion in
    // `type_check_module_decls_new_inner`, and
    // `compute_unqualified_aliases` (which skips non-`Local` entries
    // outright). Without those three, this aliasing breaks class-method
    // resolution and `structs.inductive_paths` lookups.
    register_qualified(&mut None, atoms, ind.name(), inductive_atom);
    // E2: every ordinary constructor's own field types, in declaration
    // order, still referencing the inductive's own declared params freely
    // (NOT yet substituted with any specific use site's concrete type
    // arguments — `match_case_field_types`, `core_check.rs`, does that,
    // using `param_atoms` below to know which atom is which position).
    // Lets a `match` expression give its pattern-bound variables their
    // real field types instead of `Hole` — needed for a class-method call
    // inside a match arm on a pattern-bound variable (`cons a tail => ...
    // Foldable.foldr f z tail ...`) to resolve at all, since `Hole`
    // unifies with anything without binding any metavariable. Peels each
    // constructor's OWN `Forall`-wrapped type ONCE per constructor (not
    // shared across constructors, since each may bind fresh atoms) but
    // records the SAME LOGICAL param, across every constructor of this
    // ONE inductive, under a consistent position — matched positionally
    // against `ind.params()` by peel order (`elaborate_inductive` Forall-
    // wraps every constructor over the SAME declared param list, in the
    // same order, so this holds for every constructor of one inductive).
    let inductive_atom = atoms.intern(GlobalRef::Local(ind.name().clone()));
    for ctor in ind.constructors() {
      if let Ok(ctor_ty_c) = lower_term(
        &mut LowerContext::with_config(config.clone(), atoms),
        &ctor.typ,
      ) {
        let (peeled_vars, mut current) = peel_foralls(ctor_ty_c);
        let param_atoms: Vec<Atom> = peeled_vars.iter().map(|(_, atom, _)| *atom).collect();
        // Keep the atom each field binder is opened with, in field
        // order. A constructor's parameter list is a dependent
        // telescope, so field `k`'s type may mention fields `0..k`
        // through exactly these atoms -- discarding them (which this
        // loop used to do, opening with a throwaway `Atom::fresh()`)
        // left a match arm binding `v : <opaque>` instead of `v : t`,
        // so even a correct `match d { Dep.mk t v => Dep.mk t v }` was
        // rejected. `match_case_field_types`' callers substitute the
        // arm's own binders back in through these.
        let mut fields = Vec::new();
        let mut field_atoms = Vec::new();
        while let CoreTerm::Pi { arg, ret, .. } = current {
          fields.push(*arg);
          let field_atom = Atom::fresh();
          field_atoms.push(field_atom);
          current = open_with(&ret, &CoreTerm::Free(field_atom));
        }
        // `ctor.params` (the un-lowered, `Term`-world declared param list)
        // is in the exact same declaration order `ctor.typ`'s Pi-chain
        // (just peeled above) was built from (`stru()`/`constructor_parser`
        // both build one from the other) — so zipping its names onto
        // `fields`' already-positional types is safe. Named-call
        // resolution (`plans/implementations/named-field-construction.md`)
        // is the only reader of `field_names`; ordinary positional
        // construction never needed field names before.
        let field_names: Vec<Identifier> = ctor.params.iter().map(|p| p.name.clone()).collect();
        // The constructor's OWN atom (`circle`, not `Shape`) — same value
        // `known_globals`/`ctx` were already registered under just above,
        // in the sibling loop; `intern` is idempotent (see `AtomTable::
        // intern`'s doc comment), so recomputing it here is just a map
        // lookup, not a second registration.
        let ctor_atom = atoms.intern(GlobalRef::Local(ctor.name().clone()));
        structs
          .ctor_owner
          .insert(ctor_atom, (inductive_atom, ctor.name().last().clone()));
        structs.inductives_with_ctors.insert(inductive_atom);
        // An `#[opaque]` type's witness constructor is unreferenceable — no
        // valid program can name it in a pattern or destructure it (both are
        // rejected through `structs.structs`' own opaque flag) — so it must
        // stay OUT of the pattern-constructor table. Atoms are keyed by the
        // inductive's BARE name, so a witness registered here false-
        // ambiguouses every `{ .. }` pattern and field projection on an
        // unrelated same-named type elsewhere in the loaded closure (e.g.
        // `init::view::Cell`'s `cell_witness` against a consumer's own
        // `Cell`), and lets a pattern name the witness on that unrelated
        // type pass `validate_match_cases`.
        if !ind.has_attr("opaque") {
          structs.constructors.insert(
            (inductive_atom, ctor.name().last().clone()),
            ConstructorInfo {
              param_atoms,
              fields,
              field_atoms,
              field_names,
              return_index_expr: current,
            },
          );
        }
      }
    }
    // A struct-like inductive (exactly one constructor — covers both
    // `struct X {...}` declarations and any other single-constructor
    // "product" inductive) also gets its OWN atom (not its constructor's)
    // registered with its field names/types, so `core_check::check`'s
    // `Lit(StructLit)` arm can resolve `{ x := 1, y := 2 }`-style literals
    // against it — see `core_check::StructFields`'s doc comment.
    if let Some(cons) = ind.constructors().first()
      && ind.constructors().len() == 1
    {
      let struct_atom = atoms.intern(GlobalRef::Local(ind.name().clone()));
      // A generic struct's field types (e.g. `Lens S A`'s `get: S -> A`,
      // or `Any`'s constructor-level `any {A} (value: A)`) reference type
      // params that are only ever bound as part of `cons.typ`'s own
      // `Forall` wrapping (added by `elaborate_inductive`/
      // `constructor_parser` for the inductive's own declared params AND
      // any constructor-level implicit params — the latter aren't
      // recorded anywhere else `register_inductive` can see). Lowering
      // each `field.typ` on its own, with nothing bound, would see a bare
      // `S`/`A` as genuinely free, falling through to the GLOBAL atom
      // fallback and conflating every generic struct's same-named param
      // (overwhelmingly common: "A" is used everywhere) into one shared
      // atom. Instead, lower+peel `cons.typ` itself (correctly binding
      // every such param with a fresh, struct-local atom) and walk its
      // resulting Pi-chain to recover each field's now-properly-resolved
      // type, positionally matching `cons.params`' names in order.
      let mut fields = Vec::with_capacity(cons.params.len());
      if let Ok(ctor_ty_c) = lower_term(
        &mut LowerContext::with_config(config.clone(), atoms),
        &cons.typ,
      ) {
        let (_, mut current) = peel_foralls(ctor_ty_c);
        for field in &cons.params {
          let CoreTerm::Pi { arg, ret, .. } = current else {
            break;
          };
          fields.push((field.name.clone(), *arg));
          current = open_with(&ret, &CoreTerm::Free(Atom::fresh()));
        }
      }
      // E5: a field's own default value (`h: I64 := 100`) — lowered
      // separately from its type above, since a default is an ordinary
      // (usually literal, non-generic) value expression, not something
      // needing the same peeled-Forall substitution dance. NOTE: `stru()`
      // (term.rs) strips each field's `default_value` while building
      // `cons.params` (via `param_with_mult`, which has no default slot) and
      // instead collects them separately onto the `Inductive`'s own
      // `defaults: Map<Identifier, Term>` field — so the source here is
      // `ind.defaults()`, NOT `field.default` on `cons.params` (always
      // `None` for a struct's constructor).
      let defaults: Map<Identifier, CoreTerm> = ind
        .defaults
        .iter()
        .filter_map(|(name, default)| {
          let default_c = lower_term(
            &mut LowerContext::with_config(config.clone(), atoms),
            default,
          )
          .ok()?;
          Some((name.clone(), default_c))
        })
        .collect();
      structs.structs.insert(
        struct_atom,
        StructInfo {
          kind: StructKind::Struct,
          opaque: ind.has_attr("opaque"),
          fields,
          defaults,
        },
      );
    }
  }
}

/// Register the file-under-test's OWN `type` declarations (constructors
/// and, per `register_inductive`, class methods) into `ctx`/
/// `known_globals` — `ModuleCheckEnv` only covers `default_modules()`'s,
/// not ones the file itself declares.
fn register_type_decls(
  ctx: &mut TyCtx,
  known_globals: &mut Map<GlobalRef, Atom>,
  structs: &mut StructFields,
  decls: &[SourceContext<Decl>],
  config: &LowerConfig,
  atoms: &mut AtomTable,
) {
  for decl in decls {
    if let Decl::Type(ind) = &**decl {
      register_inductive(ctx, known_globals, structs, ind, config, atoms, None);
    }
  }
}

/// Register `def_atom`'s declared parameter names/defaults into `structs.
/// def_params` (see that field's own doc comment) -- a thin wrapper around
/// `lower_core::def_param_names` (which does the actual `Term::Lam`-chain
/// walk) that just decides where the result gets stored. A no-op (nothing
/// inserted) for a niladic def, mirroring `def_param_names`' own empty-Vec
/// return for that case -- an empty param list is never a realistic
/// named-call target.
/// Register every reachable TYPE-ALIAS `def` this module did not itself
/// declare, so `unify` can unfold an applied alias spelled here but declared
/// elsewhere. See the call site's comment for the measurement that needs it.
///
/// Narrow by construction: alias-ness is decided by the DECLARED TYPE (a
/// `Pi`/`Forall` telescope ending in a sort), never by body shape -- every
/// ordinary function's body is a `Lam` chain too, and unfolding one rewrites a
/// call into its body.
fn register_foreign_type_aliases(
  mctx: &mut MetaContext,
  config: LowerConfig,
  loaded: &LoadedModules,
  self_path: &ModulePath,
) {
  for module in loaded.modules() {
    // This module registers its own alias bodies as it checks each decl.
    if module.path() == self_path {
      continue;
    }
    for def_ctx in module.defs() {
      let def = def_ctx.value();
      if !def.typ.is_known() || !declared_type_is_sort(&def.typ) || !body_is_lam_chain(&def.term) {
        continue;
      }
      let atom = mctx.intern(GlobalRef::Local(def.name.clone()));
      if mctx.has_def_body(atom) {
        continue;
      }
      // Lowering into THIS context's table is the point: the declaring
      // module's atoms are foreign to everything compared here.
      let body = {
        let mut lower = LowerContext::with_config(config.clone(), mctx.atoms_mut());
        lower_term(&mut lower, &def.term).ok()
      };
      if let Some(body) = body {
        mctx.register_def_body(atom, body);
      }
    }
  }
}

/// Is this def's body a `Lam` chain (the shape of a type alias's body)?
fn body_is_lam_chain(term: &Term) -> bool {
  match term {
    Term::Lam { body, .. } => body_is_lam_chain(body),
    _ => true,
  }
}

/// Is this DECLARED TYPE a type-level one -- the signature shape of a `def`
/// alias (`def Alias (E : Type) : Type := ...`)?
///
/// Measured in `Term` space: the codomain of a `: Type` annotation arrives as
/// `Var("Type")`, NOT as a `Sort` (a `Sort` appears only when the type system
/// itself has normalized it that far). `Term::Sort` is still accepted, for a
/// signature already reduced that way.
fn declared_type_is_sort(typ: &Term) -> bool {
  let mut cur = typ;
  loop {
    match cur {
      Term::Forall { body, .. } => cur = body,
      Term::Pi { ret, .. } => cur = ret,
      _ => break,
    }
  }
  match cur {
    Term::Sort { .. } => true,
    Term::Var { name } => {
      let last = match name.to_qualified() {
        Some(qn) => qn.name.segments().last().cloned(),
        None => name
          .to_name_path()
          .and_then(|np| np.segments().last().cloned()),
      };
      matches!(
        last.map(|id| id.to_string()).as_deref(),
        Some("Type" | "Prop" | "Pred")
      )
    }
    _ => false,
  }
}

fn register_def_params(
  structs: &mut StructFields,
  def_atom: Atom,
  def_term: &Term,
  config: &LowerConfig,
  atoms: &mut AtomTable,
) {
  let mut lower_ctx = LowerContext::with_config(config.clone(), atoms);
  let params = def_param_names(&mut lower_ctx, def_term);
  if !params.is_empty() {
    structs.def_params.insert(def_atom, params);
  }
}

/// The `open`-shortened spellings `opens` make `path` reachable under.
///
/// DIRECT CHILD only (`open Json {beq}` aliases `Json.beq`, never
/// `Json.Number.beq`), mirroring the self-hosted `npath_extend path item`
/// lookup. `NamePath::open`'s own last-segment matching is deliberately not
/// used here: it let one `open` capture every same-tailed nested name.
fn direct_open_short(path: &NamePath, opens: &[&Open]) -> Vec<NamePath> {
  let mut out = Vec::new();
  for open in opens {
    let Some(tail) = path.remove_prefix(&open.path) else {
      continue;
    };
    if tail.len() != 1 {
      continue;
    }
    let allowed = match &open.filter {
      OpenFilter::All | OpenFilter::Glob => true,
      OpenFilter::Only(names) => names.contains(tail.last()),
    };
    if allowed {
      out.push(tail);
    }
  }
  out
}

/// For every known global name, work out which unqualified short forms
/// `opens` make it reachable under, and map each such short form to that
/// name's atom. Ambiguous shadowing is last-write-wins over map iteration
/// order, matching the measurement harness's existing simplification.
///
/// Ordinary inductive/struct TYPE names are deliberately absent from
/// `known_globals` (see `register_inductive`), so they are added from
/// `StructFields::inductive_paths` here -- but only where no def/class
/// binding already claimed the bare name. That is the host's half of the
/// gap-filling rule: `open Ns {Type}` supplies a name that is otherwise
/// unresolved, and never steals an existing binding.
/// Bare constructor name -> atom, for the constructors of the inductives
/// THIS FILE DECLARES.
///
/// The self-hosted compiler binds a constructor's bare name in the module
/// that declares the inductive (`lang/src/scope.mo`'s
/// `add_constructors_as_defs`), so `match o { ord_lt => ord_gt }` works on
/// a bare `ord_gt` in an ordinary (non-pattern) position. This host stores
/// a constructor only under its DOTTED name (`term::induct_constructor`
/// builds `inductive_name ++ ctor`) and never bound the bare spelling, so
/// the same expression was `unbound variable`: `infer`'s `CoreTerm::Free`
/// arm looks the atom up in `ctx` and found nothing. A `match` case name
/// was unaffected -- that resolves against the scrutinee's TYPE, a separate
/// path (`match_resolutions`).
///
/// Deliberately scoped to the file's OWN inductives. Reaching into imported
/// modules as well was tried and reverted: `TyCtx` is keyed by a globally
/// interned `Atom`, and pulling every imported constructor into one name
/// table let a constructor take a TYPE name's place -- measured, a bare
/// `Sexpr` annotation began resolving to `Json.object`'s payload
/// (`BTreeMap String Json`) once a module importing `json` entered the
/// import graph. A wrong verdict is worse than the gap this closes, so the
/// imported case is left as the pre-existing `unbound variable` it was.
///
/// A name already bound in `known_globals` / `inductive_paths` is left
/// alone, matching `compute_unqualified_aliases`'s `bound` rule below.
fn compute_bare_constructors(
  known_globals: &Map<GlobalRef, Atom>,
  structs: &StructFields,
  decls: &[SourceContext<Decl>],
  atoms: &mut AtomTable,
) -> Map<Identifier, Atom> {
  // Names already bound without an import: a single-segment declaration in
  // this file. Those must not be shadowed by a constructor.
  let mut bound: Set<Identifier> = Set::default();
  for gref in known_globals.keys() {
    if let GlobalRef::Local(path) = gref {
      if path.len() == 1 {
        bound.insert(path.last().clone());
      }
    }
  }
  for gref in structs.inductive_paths.values() {
    if let GlobalRef::Local(path) = gref {
      if path.len() == 1 {
        bound.insert(path.last().clone());
      }
    }
  }

  let mut out: Map<Identifier, Atom> = Map::new();
  for decl in decls {
    if let Decl::Type(ind) = &**decl {
      add_bare_ctors(&mut out, atoms, ind, &bound);
    }
  }
  out
}

/// Add one inductive's constructors' bare names to `out`, skipping a name in
/// `bound` (already a single-segment declaration here).
fn add_bare_ctors(
  out: &mut Map<Identifier, Atom>,
  atoms: &mut AtomTable,
  ind: &Inductive,
  bound: &Set<Identifier>,
) {
  // Only an ordinary inductive names constructors, matching
  // `declared_names_of`'s own `InductiveVariant::Generic` guard: a
  // `struct`'s synthesized `mk` and a `class`'s methods are not bare
  // term-level constructors on the self-hosted side either.
  if *ind.variant() != InductiveVariant::Generic {
    return;
  }
  for ctor in ind.constructors() {
    let bare = ctor.name().last().clone();
    if bound.contains(&bare) {
      continue;
    }
    let atom = atoms.intern(GlobalRef::Local(ctor.name().clone()));
    out.entry(bare).or_insert(atom);
  }
}

fn compute_unqualified_aliases(
  known_globals: &Map<GlobalRef, Atom>,
  structs: &StructFields,
  opens: &[&Open],
) -> Map<Identifier, Atom> {
  let opens_vec: Vec<&Open> = opens.to_vec();
  let mut aliases = Map::new();
  for (gref, atom) in known_globals {
    // Only a `Local` spelling contributes an `open`-shortened alias.
    // A `Qualified` entry is the SAME name registered a second time for
    // `::` resolution, and flattening it (`init.base.BEq`) yields the
    // same last segment (`BEq`) as some unrelated local name -- so
    // including it here let one arbitrary map-iteration order overwrite
    // a correct alias with another name's atom, breaking class-method
    // resolution (`unresolved global: BEq.beq`).
    if !matches!(gref, GlobalRef::Local(_)) {
      continue;
    }
    for short in direct_open_short(&gref.to_flat_name_path(), &opens_vec) {
      aliases.insert(short.last().clone(), *atom);
    }
  }
  // Names already bound without an `open`: a single-segment declaration
  // (def/ctor/class in `known_globals`, or a bare inductive/struct in
  // `inductive_paths`). An open type alias must not steal one -- the
  // gap-filling rule `motes/json` depends on (`use parsec::{ParseError}`
  // must keep meaning parsec's type despite `open Json {ParseError}`).
  let mut bound: Set<Identifier> = Set::default();
  for gref in known_globals.keys() {
    if let GlobalRef::Local(path) = gref {
      if path.len() == 1 {
        bound.insert(path.last().clone());
      }
    }
  }
  for gref in structs.inductive_paths.values() {
    if let GlobalRef::Local(path) = gref {
      if path.len() == 1 {
        bound.insert(path.last().clone());
      }
    }
  }
  for (atom, gref) in &structs.inductive_paths {
    if let GlobalRef::Local(path) = gref {
      for short in direct_open_short(path, &opens_vec) {
        let key = short.last().clone();
        if !aliases.contains_key(&key) && !bound.contains(&key) {
          aliases.insert(key, *atom);
        }
      }
    }
  }
  aliases
}

#[derive(Debug, Clone, PartialEq)]
pub enum DefFailure {
  LowerType(LowerError),
  LowerBody(LowerError),
  Check(InferError),
  Infer(InferError),
}

#[derive(Debug, Clone)]
pub struct DefOutcome {
  pub name: String,
  pub result: Result<(), DefFailure>,
}

#[derive(Debug, Clone, Default)]
pub struct ModuleReport {
  pub defs: Vec<DefOutcome>,
  /// Non-`Def` declarations encountered (`type`/`instance`/`use`/...),
  /// recorded by kind — not attempted, not failures.
  pub skipped: Vec<&'static str>,
  pub parse_error: Option<String>,
}

impl ModuleReport {
  pub fn passed(&self) -> usize {
    self.defs.iter().filter(|d| d.result.is_ok()).count()
  }
  pub fn failed(&self) -> usize {
    self.defs.iter().filter(|d| d.result.is_err()).count()
  }
}

fn decl_kind(decl: &Decl) -> &'static str {
  match decl {
    Decl::Use(_) => "use",
    Decl::Open(_) => "open",
    Decl::ScopedOpen { .. } => "scoped_open",
    Decl::Def(_) => "def",
    Decl::DefMacro(_) => "defmacro",
    Decl::Type(_) => "type",
    Decl::Ins(_) => "instance",
    Decl::Infix(_) => "infix",
    Decl::MacroCall { .. } => "macro_call",
    Decl::DeclGen(_) => "declgen",
    Decl::Generated(_) => "generated",
    Decl::WithBody { .. } => "with",
    Decl::MoteAttr { .. } => "mote_attr",
  }
}

/// Check every top-level `def` in `source`, in declaration order.
/// `source` is elaborated (`elaborate_decls`) and macro-expanded
/// (`expand_macros`) against `env.loaded` FIRST, exactly as the real
/// checker would — this harness's own logic only starts at lowering.
/// `ctx` starts from `env`'s baseline (every name `default_modules()`
/// knows about), pre-registers every explicitly-typed def's declared
/// type up front (so sibling defs can reference each other regardless of
/// file order — e.g. a def calling another one declared later in the
/// same file), and only then checks each def's body in turn.
/// Every leaf declaration, descending through `with` blocks. Inner names
/// already carry the block prefix, so this is the view the registration and
/// alias tables need.
fn flatten_with_bodies(decls: Vec<SourceContext<Decl>>) -> Vec<SourceContext<Decl>> {
  let mut out = Vec::new();
  for ctx in decls {
    match ctx.value() {
      Decl::WithBody { decls: inner, .. } => {
        let subs: Vec<SourceContext<Decl>> =
          inner.iter().cloned().map(SourceContext::no_ctx).collect();
        out.extend(flatten_with_bodies(subs));
      }
      _ => out.push(ctx),
    }
  }
  out
}

/// Replace each `with` block with one `ScopedOpen` per inner declaration, so
/// the existing scoped-open arm supplies the block's implicit open for exactly
/// that declaration's body. Nested blocks compose their prefixes in
/// `Decl::prefixed`; this keeps the innermost block open (no corpus case nests
/// blocks).
fn with_bodies_as_scoped(decls: Vec<SourceContext<Decl>>) -> Vec<SourceContext<Decl>> {
  let mut out = Vec::new();
  for ctx in decls {
    match ctx.value() {
      Decl::WithBody { path, decls: inner } => {
        let subs: Vec<SourceContext<Decl>> =
          inner.iter().cloned().map(SourceContext::no_ctx).collect();
        for sub in with_bodies_as_scoped(subs) {
          // A nested block has already chosen its own (innermost) open;
          // keep it rather than wrapping it again (the checker's scoped-open
          // arm checks a `Def`, not another wrapper).
          if matches!(sub.value(), Decl::ScopedOpen { .. }) {
            out.push(sub);
          } else {
            out.push(SourceContext::no_ctx(Decl::ScopedOpen {
              path: path.clone(),
              filter: OpenFilter::Glob,
              attributes: vec![],
              decl: Box::new(sub.value().clone()),
            }));
          }
        }
      }
      _ => out.push(ctx),
    }
  }
  out
}

pub fn check_module_source(env: &ModuleCheckEnv, source: &str) -> ModuleReport {
  let parsed = match parse_file(source) {
    Ok(p) => p,
    Err(e) => {
      return ModuleReport {
        parse_error: Some(format!("{e}")),
        ..Default::default()
      };
    }
  };

  // `env.loaded` only carries `default_modules()`'s fixed embedded set
  // (prelude/id/io/number/math/string/init/process). A target file's own
  // `use` declarations can reference other on-disk modules (e.g.
  // `std.test`, `std.show`) — `elaborate_decls`'s scope-building panics
  // ("uses unloaded module") if such a module isn't already present in
  // `loaded`, since it assumes (as the real compiler's own loader
  // guarantees) that all `use`d modules are loaded ahead of time. Load any
  // missing ones now, via the same real recursive loader
  // (`load_module_files`) the CLI itself uses — this also fully
  // type-checks each dependency with the OLD checker as a side effect,
  // which is required for it to be usable as `loaded` context, not just
  // convenient.
  let use_paths: Vec<ModulePath> = parsed
    .decls
    .iter()
    .filter_map(|d| match &**d {
      Decl::Use(u) => Some(u.module_path.clone()),
      _ => None,
    })
    .collect();

  let known_module_paths: crate::Set<ModulePath> = env
    .loaded
    .modules()
    .iter()
    .map(|m| m.path().clone())
    .collect();

  let mut loaded_owned;
  let loaded: &LoadedModules = if use_paths.is_empty() {
    &env.loaded
  } else {
    loaded_owned = env.loaded.clone();
    loaded_owned.set_search_paths(repo_search_paths());
    for path in use_paths {
      if loaded_owned.get_module(&path).is_none() {
        match load_module_files(&path, loaded_owned.clone()) {
          Ok(updated) => loaded_owned = updated,
          Err(e) => {
            return ModuleReport {
              parse_error: Some(format!("failed to load `use {path}`: {e}")),
              ..Default::default()
            };
          }
        }
      }
    }
    &loaded_owned
  };

  let elaborated = elaborate_decls(parsed.decls, loaded);
  let synthetic_path = ModulePath::top("__check_module_source_target__");
  let expanded = match expand_macros(elaborated, loaded, &synthetic_path) {
    Ok(d) => d,
    Err(e) => {
      return ModuleReport {
        parse_error: Some(format!("macro expansion error: {e}")),
        ..Default::default()
      };
    }
  };

  let flat_expanded: Vec<SourceContext<Decl>> = flatten_with_bodies(expanded.clone());
  let mut infix = env.infix.clone();
  for decl in &flat_expanded {
    if let Decl::Infix(i) = &**decl {
      infix.insert(i.operator().clone(), i.name().clone());
    }
  }

  // Opens active for this file: prelude's own (`open Bool`, `open Unit`,
  // ...) — always ambiently chained in by the real `GlobalScope`, since
  // this is exactly how e.g. bare `true`/`false` are meant to work
  // everywhere — plus the file's own `Decl::Open`s.
  let mut opens: Vec<&Open> = Vec::new();
  if let Some(prelude_module) = loaded.get_module(&prelude_path()) {
    opens.extend(prelude_module.get_opens().iter().map(|ctx| ctx.value()));
  }
  let file_opens: Vec<&Open> = expanded
    .iter()
    .filter_map(|decl| match &**decl {
      Decl::Open(o) => Some(o),
      _ => None,
    })
    .collect();
  opens.extend(file_opens);

  // Also pull in infix operators declared by any module loaded on-demand
  // above for this file's own `use`s (e.g. a `use`d module could define an
  // operator this file's body actually calls).
  for module in loaded.modules() {
    if known_module_paths.contains(module.path()) {
      continue;
    }
    for infix_ctx in module.infix() {
      infix.insert(infix_ctx.operator().clone(), infix_ctx.name().clone());
    }
  }

  let config_no_aliases = LowerConfig {
    infix: infix.clone(),
    ..Default::default()
  };

  let mut known_globals = env.known_globals.clone();
  let mut ctx: TyCtx = env.ctx.clone();
  let mut structs: StructFields = env.structs.clone();
  // Continues `env`'s own table (cloned, not shared — this call's own
  // registrations, below, must not leak into `env` or a sibling call)
  // so a name `env` already interned (e.g. "Bool") and the same name
  // referenced again while checking THIS file resolve to the identical
  // `Atom` — see `ModuleCheckEnv::atoms`'s doc comment.
  let mut atoms = env.atoms.clone();

  // Register every def/inductive from modules loaded on-demand above (this
  // file's own `use`s, and their transitive deps) — mirrors
  // `ModuleCheckEnv::new()`'s own registration loop over
  // `default_modules()`, just applied to whatever got loaded for this one
  // file. Without this, a `use`d module's own class methods (e.g.
  // `Foldable.foldr`) or plain defs would be present in `loaded` (so scope
  // resolution/macro expansion work) but invisible to the type checker
  // itself, surfacing as spurious `UnboundVariable`s.
  for module in loaded.modules() {
    if known_module_paths.contains(module.path()) {
      continue;
    }
    for def_ctx in module.defs() {
      let def: &Def = def_ctx;
      let atom = atoms.intern(GlobalRef::Local(def.name.clone()));
      known_globals.insert(GlobalRef::Local(def.name.clone()), atom);
      if let Ok(ty_c) = lower_term(
        &mut LowerContext::with_config(config_no_aliases.clone(), &mut atoms),
        &def.typ,
      ) {
        ctx.insert(atom, ty_c);
      }
    }
    for ind in module.inductives() {
      register_inductive(
        &mut ctx,
        &mut known_globals,
        &mut structs,
        ind,
        &config_no_aliases,
        &mut atoms,
        Some(module.path()),
      );
    }
  }

  register_type_decls(
    &mut ctx,
    &mut known_globals,
    &mut structs,
    &flat_expanded,
    &config_no_aliases,
    &mut atoms,
  );

  // Also register the file's own `def`s into `known_globals` up front (a
  // real `open` could in principle alias a sibling def) — name
  // *visibility* for aliasing isn't order-sensitive within one file,
  // matching this harness's existing whole-file-scoped treatment of
  // `infix`/`type` decls, and (see below) `ctx`'s types now aren't
  // either.
  for decl in &flat_expanded {
    if let Decl::Def(def) = &**decl {
      let atom = atoms.intern(GlobalRef::Local(def.name.clone()));
      known_globals.insert(GlobalRef::Local(def.name.clone()), atom);
    }
  }

  let aliases = compute_unqualified_aliases(&known_globals, &structs, &opens);
  // Constructors of every inductive this file IMPORTS, so a bare
  // constructor works in an ordinary position -- see
  // `compute_bare_constructors`'s doc comment.
  let bare_constructors =
    compute_bare_constructors(&known_globals, &structs, &flat_expanded, &mut atoms);
  let config = LowerConfig {
    infix,
    unqualified_aliases: aliases,
    bare_constructors: bare_constructors.clone(),
    ..Default::default()
  };

  // Pre-register every explicitly-typed def's declared (already
  // elaborated) type into `ctx` BEFORE checking any bodies — sibling
  // defs reference each other regardless of file order (e.g.
  // `list_show`, defined first, calls `show_body`, defined after it;
  // real module name resolution isn't sensitive to declaration order
  // within one file, matching how `known_globals`/`infix`/`type` decls
  // are already treated whole-file-scoped above). `check_one_def` below
  // re-registers each def's own type again as it processes it — harmless
  // (same value) — and still does the real per-def work (peeling
  // Foralls, lowering+checking the body). Defs with NO declared type
  // (using `infer` instead) can't be pre-registered this way — their
  // type isn't known until their own body is inferred — so forward
  // references to an unannotated sibling remain unsupported, a much
  // narrower and rarer case than ordinary explicitly-typed forward
  // references.
  for decl in &flat_expanded {
    if let Decl::Def(def) = &**decl
      && def.typ.is_known()
    {
      let self_atom = atoms.intern(GlobalRef::Local(def.name.clone()));
      if let Ok(typ_c) = lower_term(
        &mut LowerContext::with_config(config.clone(), &mut atoms),
        &def.typ,
      ) {
        ctx.insert(self_atom, typ_c);
      }
    }
  }
  // Parity with `type_check_module_decls_new_inner`'s own equivalent loop
  // -- see `register_def_params`'s doc comment. Unconditional (not gated
  // on `def.typ.is_known()`): param names/defaults come from a def's own
  // BODY, not its declared type.
  for decl in &flat_expanded {
    if let Decl::Def(def) = &**decl {
      let self_atom = atoms.intern(GlobalRef::Local(def.name.clone()));
      register_def_params(&mut structs, self_atom, &def.term, &config, &mut atoms);
    }
  }

  let mut mctx = MetaContext::new_with_atoms(atoms);
  let mut report = ModuleReport::default();

  let expanded_scoped = with_bodies_as_scoped(expanded.clone());
  for decl in &expanded_scoped {
    match &**decl {
      Decl::Def(def) => {
        let name = def.name.to_string();
        let result = check_one_def(&mut mctx, &mut ctx, &structs, def, &config);
        report.defs.push(DefOutcome { name, result });
      }
      Decl::ScopedOpen {
        path,
        filter,
        decl: inner,
        ..
      } => {
        // Mirrors `type_check_module_decls_new`'s `Decl::ScopedOpen`
        // handling: widen `unqualified_aliases` with the scoped open's
        // names, but only for checking this one wrapped `def`.
        let scoped_open_val = Open {
          source_location: SourceRange::default(),
          path: path.clone(),
          filter: filter.clone(),
          attributes: vec![],
        };
        let mut scoped_opens: Vec<&Open> = opens.clone();
        scoped_opens.push(&scoped_open_val);
        let scoped_aliases = compute_unqualified_aliases(&known_globals, &structs, &scoped_opens);
        let mut scoped_config = config.clone();
        scoped_config.unqualified_aliases.extend(scoped_aliases);
        match &**inner {
          Decl::Def(def) => {
            let name = def.name.to_string();
            let result = check_one_def(&mut mctx, &mut ctx, &structs, def, &scoped_config);
            report.defs.push(DefOutcome { name, result });
          }
          other => report.skipped.push(decl_kind(other)),
        }
      }
      other => report.skipped.push(decl_kind(other)),
    }
  }
  report
}

/// Strip `typ_c`'s leading `Forall`s, minting a fresh rigid atom for each
/// and returning `(name, atom, var's own type)` triples (skipping
/// anonymous binders — nothing in a body could reference those by name
/// anyway) alongside the fully-peeled residual type. Opening happens here
/// — not inside `check` — specifically so the atoms are visible to the
/// CALLER and can be threaded into a separate `lower_term` call for the
/// `def`'s body (see `LowerContext::free_overrides`'s doc comment for why
/// that's necessary: the body's own inline param-type annotations, e.g.
/// `(a : A)`, must resolve to these SAME atoms, not the unrelated
/// shared-by-name global atom `A` would otherwise get).
fn peel_foralls(typ_c: CoreTerm) -> (Vec<(Identifier, Atom, CoreTerm)>, CoreTerm) {
  let mut vars = Vec::new();
  let mut current = typ_c;
  while let CoreTerm::Forall { dbg, typ, body } = current {
    let atom = Atom::fresh();
    if let DebugName::Named(name) = dbg {
      vars.push((name, atom, *typ));
    }
    current = open_with(&body, &CoreTerm::Free(atom));
  }
  (vars, current)
}

/// Whether a class constraint is passed as a runtime DICTIONARY: the
/// class is registered (D1) with at least one method. `Copy` is one
/// (`WriterT.listen` calls `Copy.copy` on its abstract `W`); a method-less
/// marker class is not. The self-hosted half is `collect_dict_classes`
/// (lang/src/scope.mo).
fn class_carries_dictionary(
  structs: &StructFields,
  atoms: &mut AtomTable,
  class: &NamePath,
) -> bool {
  let class_atom = atoms.intern(GlobalRef::Local(class.clone()));
  is_class_atom(structs, class_atom)
    && structs
      .structs
      .get(&class_atom)
      .is_some_and(|info| !info.fields.is_empty())
}

/// Whether a def has a real body: a body-less `#[native]`/`#[extern]`/
/// `#[cubical]` declaration parses to a lambda chain ending in a native
/// (`def_with_native`), and its arity is the native's, fixed.
fn body_is_real(term: &Term) -> bool {
  match term {
    Term::Lam { body, .. } => body_is_real(body),
    Term::Ctx { term, .. } => body_is_real(term),
    Term::Ntv { .. } | Term::Hole => false,
    _ => true,
  }
}

/// D3: elaborate a constrained def's (`[BOrd A]`) already-Forall-wrapped
/// type to additionally carry a real dictionary `Pi` parameter for each
/// single-var constraint whose class carries a dictionary
/// (`class_carries_dictionary`). The decision reads the DECLARATION only,
/// never the body: a def's arity is its ABI, which every call site must
/// reach the same way, and whether a body uses the dictionary is a
/// resolution fact (`x + x` reaches `Add` only through the bridge `[Add
/// A] HAdd A A A`) no syntactic scan can see. Two shapes are exempt: a
/// body-less native (`body_is_real`), whose arity is the native's, and a
/// TYPE-level def (`Lens [Functor F] ... : Type`), which is expanded as a
/// type where it is used, never called with a dictionary.
///
/// For each such constraint: `Forall A . Pi(x:A) -> ...` becomes
/// `Forall A . Pi(dict: BOrd A) . Pi(x:A) -> ...`, the dict inserted
/// immediately after the constrained var's own `Forall` (in
/// `type_constraints`' own declaration order, first constraint ending up
/// the outermost/first dict `Pi` — matters for `#`-explicit application,
/// D6, which will fill these positionally). Constraints this phase can't
/// place (multi-var, or a class D1 never registered — multi-param class
/// support is explicitly out of scope for this pass) are silently left
/// unelaborated too, same "approximate, don't guess" fallback style used
/// throughout this checker — not an error.
///
/// MUST be applied to every constrained def's type before it's inserted
/// anywhere a caller can see it (`ctx[self_atom]`, both in this
/// function's own pre-registration passes and `check_one_def_new`'s own
/// `ctx` insert) — a caller's own `instantiate_foralls` (`core_check.rs`)
/// already knows how to auto-skip a leading dict `Pi` once it's there,
/// but only if it's actually part of the registered type; skipping this
/// step for even one of the two would desync what callers see from what
/// the def's own body was checked against.
/// Whether a (Forall-peeled) signature's final codomain is a sort.
fn returns_sort(typ: &CoreTerm) -> bool {
  match typ {
    CoreTerm::Pi { ret, .. } => returns_sort(ret),
    CoreTerm::Ctx { term, .. } => returns_sort(term),
    CoreTerm::Sort { .. } => true,
    _ => false,
  }
}

fn elaborate_constrained_type(
  typ_c: CoreTerm,
  type_constraints: &[TypeConstraint],
  body: &Term,
  structs: &StructFields,
  atoms: &mut AtomTable,
) -> (CoreTerm, bool) {
  if type_constraints.is_empty() || !body_is_real(body) {
    return (typ_c, false);
  }
  let (peeled_vars, residual) = peel_foralls(typ_c.clone());
  if returns_sort(&residual) {
    return (typ_c, false);
  }
  let mut with_dicts = residual;
  let mut wrapped_any = false;
  for constraint in type_constraints.iter().rev() {
    if constraint.vars().len() != 1 || !class_carries_dictionary(structs, atoms, constraint.class())
    {
      continue;
    }
    let Some((_, var_atom, _)) = peeled_vars
      .iter()
      .find(|(n, _, _)| *n == constraint.vars()[0])
    else {
      continue;
    };
    let class_atom = atoms.intern(GlobalRef::Local(constraint.class().clone()));
    if !is_class_atom(structs, class_atom) {
      continue;
    }
    // `dict_atom` is only minted to make `close` below a well-formed
    // (and, since it's fresh, a no-op) binder-closing step — nothing in
    // `with_dicts` ever references it; the dictionary VALUE only becomes
    // reachable from inside the body once `check_one_def_new`'s own
    // dict-peeling (mirroring this one on the OPENED type) wraps the body
    // in a matching `Lam`.
    let dict_atom = Atom::fresh();
    let dict_typ = CoreTerm::App {
      fun: Box::new(CoreTerm::Free(class_atom)),
      arg: Box::new(CoreTerm::Free(*var_atom)),
    };
    with_dicts = CoreTerm::Pi {
      dbg: DebugName::Named(Identifier::new(format!("${}", constraint.class()))),
      arg: Box::new(dict_typ),
      ret: Box::new(close(&with_dicts, dict_atom)),
    };
    wrapped_any = true;
  }
  if !wrapped_any {
    return (typ_c, false);
  }
  let mut result = with_dicts;
  for (name, atom, var_typ) in peeled_vars.iter().rev() {
    result = CoreTerm::Forall {
      dbg: DebugName::Named(name.clone()),
      typ: Box::new(var_typ.clone()),
      body: Box::new(close(&result, *atom)),
    };
  }
  (result, true)
}

fn check_one_def(
  mctx: &mut MetaContext,
  ctx: &mut TyCtx,
  structs: &StructFields,
  def: &Def,
  config: &LowerConfig,
) -> Result<(), DefFailure> {
  let self_atom = mctx.intern(GlobalRef::Local(def.name.clone()));

  if def.typ.is_known() {
    // `def.typ` is already fully elaborated (implicit Foralls included)
    // by `elaborate_decls`, called once for the whole file in
    // `check_module_source` — no per-def elaboration needed here.
    let typ_c = lower_term(
      &mut LowerContext::with_config(config.clone(), mctx.atoms_mut()),
      &def.typ,
    )
    .map_err(DefFailure::LowerType)?;
    // Register the full (still-polymorphic) type BEFORE lowering/checking
    // the body, so a recursive self-reference resolves to it — each
    // recursive call gets its own fresh instantiation via
    // `infer(App)`/`instantiate_foralls`, same as any other use of a
    // polymorphic function; this is correct, not a shortcut.
    ctx.insert(self_atom, typ_c.clone());

    // Mirrors `check_one_def_new`: proof definitions are accepted without
    // body checking by the Rust host (AGENTS.md "Compiler roles").
    if mctx.proof_only() || def.has_proof_attr() {
      return Ok(());
    }

    let (peeled_vars, residual_typ) = peel_foralls(typ_c);
    let mut overrides = Map::new();
    for (name, atom, var_typ) in &peeled_vars {
      overrides.insert(name.clone(), *atom);
      ctx.insert(*atom, var_typ.clone());
    }
    let body_config = LowerConfig {
      infix: config.infix.clone(),
      free_overrides: overrides,
      unqualified_aliases: config.unqualified_aliases.clone(),
      bare_constructors: config.bare_constructors.clone(),
    };

    let body_c = lower_term(
      &mut LowerContext::with_config(body_config, mctx.atoms_mut()),
      &def.term,
    )
    .map_err(DefFailure::LowerBody)?;
    if body_should_be_unfoldable(&body_c, &residual_typ, mctx.atoms()) {
      mctx.register_def_body(self_atom, body_c.clone());
    }
    check(mctx, ctx, structs, &body_c, &residual_typ).map_err(DefFailure::Check)
  } else {
    if mctx.proof_only() || def.has_proof_attr() {
      return Ok(());
    }
    let body_c = lower_term(
      &mut LowerContext::with_config(config.clone(), mctx.atoms_mut()),
      &def.term,
    )
    .map_err(DefFailure::LowerBody)?;
    let ty = infer(mctx, ctx, structs, &body_c).map_err(DefFailure::Infer)?;
    ctx.insert(self_atom, ty);
    Ok(())
  }
}

fn lower_error_to_type_error(e: LowerError) -> TypeError {
  TypeError::Generic(format!("{e:?}"), SourceRange::default())
}

/// Best-effort `Atom` -> readable name for error messages. Deliberately
/// NOT `raise_core` (which panics on a `Free` atom missing from its
/// `atom_paths` table) — an atom reaching here is, by construction, one
/// `infer`/`check` just failed on, so it may never have been registered
/// anywhere a full raiser would expect. Falls back to a placeholder
/// rather than ever panicking on an error-reporting path.
fn render_atom(atom: Atom, atoms: &AtomTable) -> String {
  match atoms.path_of(atom) {
    Some(path) => path.to_string(),
    None => "<unknown>".to_string(),
  }
}

/// Best-effort `CoreTerm` -> readable string for error messages, mirroring
/// `raise_core`'s traversal but never panicking: an unresolved `Meta`
/// prints as `_` (same convention as an unannotated hole) instead of
/// requiring the term to have already been zonked, and a `Free` atom
/// missing from `atoms` falls back to `render_atom`'s placeholder instead
/// of panicking. `bound_names` mirrors `raise_core::Raiser`'s own binder
/// stack (innermost last, `Bound(0)` = last-pushed).
fn render_core_term(term: &CoreTerm, atoms: &AtomTable, bound_names: &mut Vec<String>) -> String {
  match term {
    CoreTerm::Bound(i) => bound_names
      .len()
      .checked_sub(1 + *i as usize)
      .and_then(|idx| bound_names.get(idx))
      .cloned()
      .unwrap_or_else(|| "_".to_string()),
    CoreTerm::Free(atom) => render_atom(*atom, atoms),
    CoreTerm::Meta(_) => "_".to_string(),
    CoreTerm::Forall { dbg, typ, body } => {
      let name = dbg.as_str().to_string();
      let typ_s = render_core_term(typ, atoms, bound_names);
      bound_names.push(name.clone());
      let body_s = render_core_term(body, atoms, bound_names);
      bound_names.pop();
      format!("forall ({name} : {typ_s}), {body_s}")
    }
    CoreTerm::Pi { dbg, arg, ret, .. } => {
      let name = dbg.as_str().to_string();
      let arg_s = render_core_term(arg, atoms, bound_names);
      bound_names.push(name);
      let ret_s = render_core_term(ret, atoms, bound_names);
      bound_names.pop();
      format!("{arg_s} -> {ret_s}")
    }
    CoreTerm::Lam {
      dbg,
      param_typ,
      body,
    } => {
      let name = dbg.as_str().to_string();
      let typ_s = render_core_term(param_typ, atoms, bound_names);
      bound_names.push(name.clone());
      let body_s = render_core_term(body, atoms, bound_names);
      bound_names.pop();
      format!("fn ({name} : {typ_s}) => {body_s}")
    }
    CoreTerm::App { fun, arg } => {
      format!(
        "({} {})",
        render_core_term(fun, atoms, bound_names),
        render_core_term(arg, atoms, bound_names)
      )
    }
    CoreTerm::Sort { level } => {
      if *level == 0 {
        "Type".to_string()
      } else {
        format!("Type{level}")
      }
    }
    CoreTerm::Hole => "_".to_string(),
    CoreTerm::Lit(lit) => render_core_lit(lit, atoms, bound_names),
    CoreTerm::Con(c) => c.typ_name.to_string(),
    CoreTerm::Ntv(n) => n.native_name.to_string(),
    // Transparent for rendering: a `Ctx` wrapper is metadata for error
    // attribution (see `infer_error_to_type_error`, which reads it
    // separately via `strip_ctx_loc`), not part of what the term "is".
    CoreTerm::Ctx { term, .. } => render_core_term(term, atoms, bound_names),
  }
}

fn render_core_lit(lit: &CoreLit, atoms: &AtomTable, bound_names: &mut Vec<String>) -> String {
  match lit {
    CoreLit::Str { value } => format!("{value:?}"),
    CoreLit::Char { value } => format!("{value:?}"),
    CoreLit::Num { value, suffix } => format!("{value}{suffix:?}"),
    CoreLit::Float { value, suffix } => format!("{}{suffix:?}", value.0),
    CoreLit::Match { scrutinee, .. } => {
      format!(
        "match {} {{ .. }}",
        render_core_term(scrutinee, atoms, bound_names)
      )
    }
    CoreLit::If { cond, .. } => {
      format!(
        "if {} then .. else ..",
        render_core_term(cond, atoms, bound_names)
      )
    }
    CoreLit::StructLit { .. } => "{ .. }".to_string(),
    CoreLit::StructUpdate { base, .. } => {
      format!(
        "{} with {{ .. }}",
        render_core_term(base, atoms, bound_names)
      )
    }
  }
}

fn render_unify_error(e: &UnifyError, atoms: &AtomTable) -> String {
  match e {
    // `left`/`right` are just "the two sides `unify` was called with", not
    // a defined expected/actual pair (see `core_unify.rs`'s single
    // `mismatch(left, right)` call site) — phrase neutrally rather than
    // asserting a direction the type doesn't actually guarantee.
    UnifyError::Mismatch { left, right } => format!(
      "type mismatch: `{}` vs. `{}`",
      render_core_term(left, atoms, &mut Vec::new()),
      render_core_term(right, atoms, &mut Vec::new()),
    ),
    UnifyError::OccursCheck { term, .. } => format!(
      "infinite type: `{}` occurs in itself",
      render_core_term(term, atoms, &mut Vec::new()),
    ),
    UnifyError::UnsupportedPattern { left, right } => format!(
      "unsupported higher-order unification between `{}` and `{}`",
      render_core_term(left, atoms, &mut Vec::new()),
      render_core_term(right, atoms, &mut Vec::new()),
    ),
  }
}

/// A `CoreTerm`'s own best-known source location, if it (or its outermost
/// `Ctx` wrapper) has one — see `CoreTerm::strip_ctx_loc`.
fn source_range_of(t: &CoreTerm) -> Option<SourceRange> {
  t.strip_ctx_loc().1.cloned()
}

/// The most precise location available for an `InferError` — the
/// sub-expression that actually caused it, now that `CoreTerm::Ctx`
/// carries real spans through lowering/checking, not just the enclosing
/// def's whole span. `left`/`right` in a `Mismatch` are "the two sides
/// `unify` was called with" in `(actual, expected)` order (see
/// `render_unify_error`'s identical note) — the actual/inferred side is
/// more likely to trace back to a real written expression, so it's tried
/// first; falls back to `None` (the caller then falls back to the
/// enclosing decl's own location, via `TypeError::Context`) for error
/// kinds with no associated term at all (`UnboundVariable`, ...).
fn infer_error_location(e: &InferError) -> Option<SourceRange> {
  match e {
    InferError::Unify(UnifyError::Mismatch { left, right }) => {
      source_range_of(left).or_else(|| source_range_of(right))
    }
    InferError::Unify(UnifyError::OccursCheck { term, .. }) => source_range_of(term),
    InferError::Unify(UnifyError::UnsupportedPattern { left, right }) => {
      source_range_of(left).or_else(|| source_range_of(right))
    }
    InferError::ExpectedFunctionType(t) | InferError::CannotInfer(t) => source_range_of(t),
    InferError::LiteralOutOfRange { lit, .. } | InferError::LiteralNegativeNat { lit } => {
      source_range_of(lit)
    }
    InferError::UnboundVariable(_)
    | InferError::UnknownMeta(_)
    | InferError::UnexpectedBound(_)
    | InferError::CannotInferHole
    | InferError::NamedCallUnknownField { .. }
    | InferError::NamedCallMissingField { .. }
    | InferError::FieldPatternUnresolvedScrutinee
    | InferError::FieldPatternAmbiguousConstructor { .. }
    | InferError::FieldPatternUnknownConstructor { .. }
    | InferError::MatchUnknownConstructor { .. }
    | InferError::FieldPatternConstructorNotAllNamed { .. }
    | InferError::FieldPatternUnknownField { .. }
    | InferError::FieldPatternDuplicateField { .. }
    | InferError::FieldPatternMissingFields { .. }
    | InferError::OpaqueMatch(_)
    | InferError::OpaqueConstructor(_) => None,
  }
}

fn infer_error_to_type_error(e: InferError, atoms: &AtomTable) -> TypeError {
  let location = infer_error_location(&e);
  let message = match &e {
    InferError::Unify(u) => render_unify_error(u, atoms),
    InferError::UnboundVariable(atom) => {
      format!("unbound variable `{}`", render_atom(*atom, atoms))
    }
    InferError::UnknownMeta(_) => {
      "internal error: reference to an unknown metavariable".to_string()
    }
    InferError::UnexpectedBound(_) => {
      "internal error: unexpected bound variable in inference".to_string()
    }
    InferError::CannotInferHole => {
      "cannot infer the type of a hole; add a type annotation".to_string()
    }
    InferError::ExpectedFunctionType(t) => format!(
      "expected a function type, found `{}`",
      render_core_term(t, atoms, &mut Vec::new())
    ),
    InferError::CannotInfer(t) => format!(
      "cannot infer the type of `{}`; add a type annotation",
      render_core_term(t, atoms, &mut Vec::new())
    ),
    InferError::NamedCallUnknownField { target, field } => format!(
      "`{}` has no field named `{}`",
      render_atom(*target, atoms),
      field.as_str()
    ),
    InferError::NamedCallMissingField { target, field } => format!(
      "`{}` is missing required field `{}`",
      render_atom(*target, atoms),
      field.as_str()
    ),
    InferError::LiteralOutOfRange { target, .. } => {
      format!("integer literal out of range for `{}`", target.as_str())
    }
    InferError::LiteralNegativeNat { .. } => "a `Nat` literal cannot be negative".to_string(),
    InferError::FieldPatternUnresolvedScrutinee => {
      "cannot resolve `{ .. }`: the matched value's type isn't known here".to_string()
    }
    InferError::FieldPatternAmbiguousConstructor {
      inductive,
      candidates,
    } => {
      if candidates.is_empty() {
        format!(
          "`{}` has no constructors to destructure with `{{ .. }}`",
          render_atom(*inductive, atoms)
        )
      } else {
        let names = candidates
          .iter()
          .map(|n| n.as_str())
          .collect::<Vec<_>>()
          .join(", ");
        format!(
          "`{{ .. }}` requires exactly one constructor, but `{}` has several ({}); use `ConsName {{ .. }}` instead",
          render_atom(*inductive, atoms),
          names
        )
      }
    }
    InferError::FieldPatternUnknownConstructor { inductive, name } => format!(
      "`{}` is not a constructor of `{}`",
      name.as_str(),
      render_atom(*inductive, atoms)
    ),
    // The self-hosted checker's own wording for this rule
    // (`ambiguous constructor`/`is not a constructor of`), so a program
    // rejected by both compilers reads the same either way.
    InferError::MatchUnknownConstructor { inductive, name } => format!(
      "`{}` is not a constructor of `{}`",
      name.as_str(),
      render_atom(*inductive, atoms)
    ),
    InferError::FieldPatternConstructorNotAllNamed { constructor } => format!(
      "constructor `{}` has an unnamed field; use the positional pattern instead of `{{ .. }}`",
      constructor.as_str()
    ),
    InferError::FieldPatternUnknownField { constructor, field } => format!(
      "constructor `{}` has no field named `{}`",
      constructor.as_str(),
      field.as_str()
    ),
    InferError::FieldPatternDuplicateField { constructor, field } => format!(
      "field `{}` listed more than once in this `{}` pattern",
      field.as_str(),
      constructor.as_str()
    ),
    InferError::FieldPatternMissingFields {
      constructor,
      fields,
    } => format!(
      "`{}` pattern is missing field(s) {} (add `..` to discard them)",
      constructor.as_str(),
      fields
        .iter()
        .map(|f| format!("`{}`", f.as_str()))
        .collect::<Vec<_>>()
        .join(", ")
    ),
    InferError::OpaqueMatch(atom) => format!(
      "cannot match on the opaque type `{}`; its values have a native representation and no constructor to dispatch on",
      render_atom(*atom, atoms)
    ),
    InferError::OpaqueConstructor(name) => format!(
      "`{}` is an `#[opaque]` witness constructor; it may be neither constructed nor matched (values come from the type's natives)",
      name.as_str()
    ),
  };
  TypeError::Generic(message, location.unwrap_or_default())
}

/// Insert a checked def into `CoreProgram.defs` under `capture_path`
/// (the CALLER's own choice -- module-qualified for an ordinary
/// top-level def, instance-and-method-qualified for an instance
/// method), AND, when it differs, ALSO under `def_name` bare.
///
/// Why both: `capture_path` alone isn't enough once two INDEPENDENT
/// modules declare the same bare name (`list_contains` in both
/// `lang.module` and `string`, confirmed for real in this corpus) --
/// each module's own SELF/sibling references resolve via the qualified
/// atom (`type_check_module_decls_new_inner`'s own `global_atom_paths`
/// override forces this), so the qualified entry must exist. But
/// `def_name` bare alone isn't enough EITHER: an ORDINARY,
/// non-colliding cross-module reference (`fib`, in one module, calling
/// `I64.add`, a native declared in a totally different, unrelated
/// module) resolves via the BARE atom (nothing forces it to qualify a
/// name it never itself declares), and an EXPLICIT, programmer-written
/// qualified reference (`lang.parser.core.op_char_member`, spelled out
/// in source) resolves via the QUALIFIED atom regardless of whether
/// `op_char_member` happens to collide with anything (confirmed real:
/// `ground_truth_from_loaded` dual-registers every def under both
/// forms unconditionally, so a fully-qualified reference is valid
/// syntax even for names nobody else declares). Inserting under BOTH
/// keys, unconditionally, means whichever atom a given reference
/// (bare or qualified, colliding or not, self or cross-module) happens
/// to resolve to, some entry is there to find -- the only case left
/// genuinely ambiguous is a THIRD file bare-referencing a name that
/// collides between two OTHER modules it doesn't itself declare, where
/// the bare slot ends up whichever colliding module happened to be
/// checked last (unchanged from the pre-existing, accepted behavior).
/// `#[opaque]` types declare exactly one NULLARY witness constructor, and
/// a native/extern may not return an empty inductive (the empty type is
/// `False`). Mirrors the self-hosted `opaque_rules.mo`; see its module doc
/// for why both halves are necessary.
fn check_opaque_and_native_returns(
  decls: &[SourceContext<Decl>],
  loaded: &LoadedModules,
) -> Result<(), TypeError> {
  // 1. `#[opaque]` validation.
  for decl in decls {
    if let Decl::Type(ind) = &**decl {
      if ind.has_attr("opaque") {
        // A `struct` literal would construct the constructor without
        // naming it, bypassing the witness ban; opaque types must be
        // `type` declarations.
        if *ind.variant() == InductiveVariant::Struct {
          return Err(TypeError::Generic(
            format!(
              "opaque struct `{}`: an opaque type must be declared as a `type` with one nullary witness constructor, not a struct (a struct literal would bypass the witness ban)",
              ind.name()
            ),
            decl.loc.clone(),
          ));
        }
        let ok = match ind.constructors().as_slice() {
          [only] => only.params.is_empty(),
          _ => false,
        };
        if !ok {
          return Err(TypeError::Generic(
            format!(
              "opaque type `{}` must declare exactly one nullary witness constructor (an empty inductive is False)",
              ind.name()
            ),
            decl.loc.clone(),
          ));
        }
      }
    }
  }
  // 2. Every empty inductive's last name, for the native-return check.
  let mut empty_names: std::collections::HashSet<String> = decls
    .iter()
    .filter_map(|decl| match &**decl {
      Decl::Type(ind) if ind.constructors().is_empty() => {
        Some(ind.name().last().as_str().to_string())
      }
      _ => None,
    })
    .collect();
  // The return type may name an empty inductive from a LOADED module
  // (`Void` lives in the prelude), not just this file. The self-hosted
  // rule resolves through the scope; this mirrors it.
  for module in loaded.modules() {
    for ind in module.inductives() {
      if ind.constructors().is_empty() {
        empty_names.insert(ind.name().last().as_str().to_string());
      }
    }
  }
  for decl in decls {
    let Decl::Def(def) = &**decl else { continue };
    // A native declaration's body is the `Ntv` stub built by
    // `def_with_native` (no written body), NOT a `Hole`, so the attribute
    // OR the stub identifies it.
    let is_native = def
      .attributes
      .iter()
      .any(|a| matches!(a.name.as_str(), "native" | "extern"))
      || surface_term_is_native_decl(&def.term);
    if !is_native {
      continue;
    }
    let result = surface_io_payload(surface_peel_binders(&def.typ));
    if let Some(head) = surface_type_head_name(result) {
      if empty_names.contains(&head) {
        return Err(TypeError::Generic(
          format!(
            "native `{}` returns the empty type `{}` (no constructors); a native may not construct an empty/False type -- give it a witness constructor or return an inhabited wrapper",
            def.name, head
          ),
          decl.loc.clone(),
        ));
      }
    }
  }
  Ok(())
}

fn surface_peel_binders(term: &Term) -> &Term {
  match term {
    Term::Forall { body, .. } => surface_peel_binders(body),
    Term::Pi { ret, .. } => surface_peel_binders(ret),
    Term::Ctx { term, .. } => surface_peel_binders(term),
    _ => term,
  }
}

fn surface_io_payload(term: &Term) -> &Term {
  match term {
    Term::App { fun, arg } if surface_head_is_io(fun) => arg,
    Term::Ctx { term, .. } => surface_io_payload(term),
    _ => term,
  }
}

fn surface_head_is_io(term: &Term) -> bool {
  match term {
    Term::App { fun, .. } => surface_head_is_io(fun),
    Term::Ctx { term, .. } => surface_head_is_io(term),
    Term::Var { name } => matches!(
      surface_name_last(name).as_deref(),
      Some("IO") | Some("RawIO")
    ),
    _ => false,
  }
}

fn surface_type_head_name(term: &Term) -> Option<String> {
  match term {
    Term::App { fun, .. } => surface_type_head_name(fun),
    Term::Ctx { term, .. } => surface_type_head_name(term),
    Term::Var { name } => surface_name_last(name),
    _ => None,
  }
}

fn surface_name_last(name: &NameRef) -> Option<String> {
  name
    .to_name_path()
    .map(|p| p.last().as_str().to_string())
    .or_else(|| {
      name
        .to_qualified()
        .map(|q| q.name.last().as_str().to_string())
    })
}

fn surface_term_is_native_decl(term: &Term) -> bool {
  match term {
    Term::Ntv { native } => native.num_args == 0 && native.args.iter().all(|a| a.is_none()),
    Term::Ctx { term, .. } => surface_term_is_native_decl(term),
    _ => false,
  }
}

/// Ensure every captured `Match` resolution's inductive atom is in this
/// def's `atom_paths`: `lower_match` resolves the resolution atom through
/// that map, but an ordinary inductive's own bare name is deliberately not
/// a `known_globals` entry (see `register_inductive`). A type that appears
/// only in an INFERRED type -- the base of a `{ base with ... }` update
/// whose type the def's own source never names, say -- is therefore in
/// neither `global_atom_paths` nor the def's own lowering resolutions, and
/// lowering fails with `UnresolvedAtom`. Non-inductive resolutions (a
/// class's dictionary projection) are already in `global_atom_paths`.
fn seed_match_resolution_paths(
  atom_paths: &mut AtomPathMap,
  structs: &StructFields,
  resolutions: &[(Vec<Identifier>, Atom)],
) {
  for (_, atom) in resolutions {
    if atom_paths.contains_key(atom) {
      continue;
    }
    if let Some(path) = structs.inductive_paths.get(atom) {
      atom_paths.insert(*atom, path.clone());
    }
  }
}

fn insert_checked_def(
  program: &mut CoreProgram,
  capture_path: &NamePath,
  def_name: &NamePath,
  checked: CheckedCoreDef,
) {
  if capture_path != def_name {
    program.defs.insert(def_name.clone(), checked.clone());
  }
  program.defs.insert(capture_path.clone(), checked);
}

/// Same bare-and-qualified double-insert as `insert_checked_def`, for
/// `CoreProgram::match_resolutions` -- needed for the exact same reason:
/// `lower_program`'s per-def loop iterates `program.defs`'s own keys
/// (now both bare and qualified, per `insert_checked_def`) and looks up
/// `match_resolutions` using THAT SAME key for each one, so both need
/// an entry or the bare-keyed duplicate lowers with an empty resolution
/// queue.
fn insert_match_resolutions(
  program: &mut CoreProgram,
  capture_path: &NamePath,
  def_name: &NamePath,
  resolutions: Vec<(Vec<Identifier>, Atom)>,
) {
  if capture_path != def_name {
    program
      .match_resolutions
      .insert(def_name.clone(), resolutions.clone());
  }
  program
    .match_resolutions
    .insert(capture_path.clone(), resolutions);
}

/// Like `check_one_def`, but for the real production entry point
/// (`type_check_module_decls_new`) rather than this file's own diagnostic
/// harness: returns a fully checked, RAISED `Def` (its `.term`/`.typ`
/// replaced with the real `Term`s the rest of the pipeline consumes,
/// matching `eval::type::type_check_def`'s own contract exactly) instead
/// of a bare pass/fail outcome.
#[allow(clippy::too_many_arguments)]
fn check_one_def_new(
  mctx: &mut MetaContext,
  ctx: &mut TyCtx,
  structs: &StructFields,
  def: &Def,
  config: &LowerConfig,
  global_atom_paths: &AtomPathMap,
  known_class_methods: &KnownClassMethods,
  known_instances: &KnownInstances,
  // Phase 0 of `plans/implementations/core-term-closure-evaluator.md`:
  // opt-in capture of this def's pre-`raise_core` `CoreTerm`, keyed by
  // `capture_path` (usually `&def.name`, but instance-qualified for a
  // per-instance method — see `check_one_instance_new`). `None` (every
  // pre-existing call site) costs nothing extra.
  mut core_out: Option<&mut CoreProgram>,
  capture_path: &NamePath,
) -> Result<Def, TypeError> {
  let self_atom = mctx.intern(GlobalRef::Local(def.name.clone()));
  let mut new_def = def.clone();
  // Starts empty: no dictionary is bound yet at the top of a def's own
  // body — `desugar_struct_literals`'s `Lam` arm extends a local copy of
  // this the moment it opens a dictionary parameter (D3/D5).
  let dict_scope = DictScope::new();

  if def.typ.is_known() {
    let typ_lower_resolved = {
      let mut typ_lower_ctx = LowerContext::with_config(config.clone(), mctx.atoms_mut());
      let typ_c_result = lower_term(&mut typ_lower_ctx, &def.typ);
      (typ_c_result, typ_lower_ctx.resolved_atoms().clone())
    };
    let typ_c = typ_lower_resolved.0.map_err(lower_error_to_type_error)?;
    let typ_lower_resolved = typ_lower_resolved.1;
    let (typ_c, was_elaborated) = elaborate_constrained_type(
      typ_c,
      def.type_constraints(),
      &def.term,
      structs,
      mctx.atoms_mut(),
    );
    ctx.insert(self_atom, typ_c.clone());

    // `raise_core` needs to turn a `Free` occurrence of one of THESE
    // atoms back into a reference to the def's own Forall parameter name
    // (e.g. "A"), not a global — extend the reverse lookup with a
    // single-segment `ModulePath` per peeled var (`name.to_path()`, the
    // same "resolved bare name" shape `NameRef::P` already uses elsewhere
    // in this codebase — see `raise_core.rs`'s module doc) so one uniform
    // `AtomPathMap` covers both cases. Also fold in every atom
    // THIS lowering call resolved via the global fallback — `type_c` can
    // reference a name (e.g. an inductive's own bare name used as a type,
    // not just its constructors) that was never explicitly registered in
    // `known_globals`/`global_atom_paths`, since name resolution during
    // lowering never validates a path is "known" ahead of time (see
    // `LowerContext::resolved_atoms`'s doc comment).
    let mut atom_paths = global_atom_paths.clone();
    // `global_atom_paths` is authoritative for any atom it already knows
    // about (its own per-module override -- see `type_check_module_
    // decls_new_inner`'s own doc comment -- specifically needs to WIN
    // here, not get silently re-overwritten back to a bare path by a
    // fresh, ordinary resolution for the exact same, already-known
    // atom); only genuinely NEW atoms `global_atom_paths` has no entry
    // for at all get filled in from this lowering's own resolution.
    atom_paths.extend(
      typ_lower_resolved
        .iter()
        .filter(|(a, _)| !global_atom_paths.contains_key(a))
        .map(|(a, p)| (*a, p.clone())),
    );
    if was_elaborated {
      // D3 may have inserted a dictionary `Pi` this def's SURFACE `.typ`
      // (still the literal, un-elaborated source annotation) doesn't
      // mention — re-raise the elaborated `CoreTerm` back into `.typ` so
      // it stays consistent with `.term` (which DOES get a matching
      // extra `Lam`, below). Anything downstream that reads `.typ` to
      // know how many arguments `.term` actually expects — another def's
      // annotation expanding this one, `eval.rs`'s runtime application —
      // would otherwise silently desync the moment this def has any real
      // constraint, exactly the bug that motivated this: `Lens`'s own
      // `.typ` staying the unelaborated 4-Pi source annotation while its
      // `.term` gained a 5th, leading dict `Lam` broke every OTHER def
      // that expands `Lens`'s type to check against it.
      new_def.typ = raise_core(&typ_c, &atom_paths);
    }

    // Declaration-only checking for a proof module (`[host] verify =
    // "declarations"`, i.e. `proofs/`) or a `#[proof]` def in any mote. The
    // parse/resolve/elaborate/register work above stays; the body and its
    // proof term are the SELF-HOSTED compiler's job. This is deliberately an
    // acceptance policy, not verification — see AGENTS.md "Compiler roles".
    if mctx.proof_only() || def.has_proof_attr() {
      return Ok(new_def);
    }

    let (peeled_vars, residual_typ) = peel_foralls(typ_c);
    let mut overrides = Map::new();
    for (name, atom, var_typ) in &peeled_vars {
      overrides.insert(name.clone(), *atom);
      ctx.insert(*atom, var_typ.clone());
      atom_paths.insert(*atom, GlobalRef::Local(NamePath::single(name.clone())));
    }
    let body_config = LowerConfig {
      infix: config.infix.clone(),
      free_overrides: overrides,
      unqualified_aliases: config.unqualified_aliases.clone(),
      bare_constructors: config.bare_constructors.clone(),
    };

    let mut body_lower_ctx = LowerContext::with_config(body_config, mctx.atoms_mut());
    let body_c = lower_term(&mut body_lower_ctx, &def.term).map_err(lower_error_to_type_error)?;
    // `global_atom_paths` wins over a fresh resolution for an
    // already-known atom here too -- see the identical filter above,
    // on `typ_lower_resolved`, for why.
    atom_paths.extend(
      body_lower_ctx
        .resolved_atoms()
        .iter()
        .filter(|(a, _)| !global_atom_paths.contains_key(a))
        .map(|(a, p)| (*a, p.clone())),
    );
    // D3: `residual_typ` may start with one or more dictionary `Pi`s
    // (`elaborate_constrained_type`, above) that `def.term` — lowered
    // straight from source, which never spells out a dictionary
    // parameter the user didn't write — has no matching `Lam` for. Probe
    // (without disturbing `residual_typ` itself: `check`'s own `Lam`
    // arm needs to see the ORIGINAL dict `Pi`s to open in lockstep with
    // the `Lam`s wrapped in below) how many lead the chain, then prepend
    // that many synthetic `Lam`s to `body_c` — mirrors how a source-level
    // `(x y z : A)` parameter list already becomes a `Lam` chain during
    // lowering, just synthesized here instead of parsed.
    let mut dict_arg_types: Vec<CoreTerm> = Vec::new();
    let mut probe = residual_typ.clone();
    while let CoreTerm::Pi { arg, ret, .. } = probe {
      let Some(head) = head_atom_of(mctx, &arg) else {
        break;
      };
      if !is_class_atom(structs, head) {
        break;
      }
      dict_arg_types.push((*arg).clone());
      probe = open_with(&ret, &CoreTerm::Free(Atom::fresh()));
    }
    let mut body_c = body_c;
    for arg_typ in dict_arg_types.iter().rev() {
      let dict_atom = Atom::fresh();
      body_c = CoreTerm::Lam {
        // `DebugName::Anonymous` specifically means "raise to an
        // index-based `Par::I`" (`raise_core`'s own rule, there to
        // preserve a native def's positional-argument-absorption shape)
        // — NOT "give this parameter a placeholder name." An ordinary,
        // non-native `Lam` like this synthesized dictionary parameter
        // needs a real `DebugName::Named` so it raises as an ordinary
        // named `Par::P` and substitutes correctly at application time;
        // using `Anonymous` here made the evaluator silently fail to
        // bind it (`scope: _anon#N not found`) since it was raised as if
        // it were a native's own absorbed argument instead.
        dbg: DebugName::Named(Identifier::gensym("$dict")),
        param_typ: Box::new(arg_typ.clone()),
        body: Box::new(close(&body_c, dict_atom)),
      };
    }
    check(mctx, ctx, structs, &body_c, &residual_typ)
      .map_err(|e| infer_error_to_type_error(e, mctx.atoms()))?;
    // `check` never mutates the term it's checking (see `raise_core`'s
    // module doc), but the evaluator refuses to run a bare struct literal
    // (see `desugar_struct_literals`'s doc comment) — so unlike other
    // `Term`s here, `body_c` DOES need a rewrite pass before raising, not
    // just the raw checked term. `def.typ` is already the real,
    // already-elaborated `Term` — no need to raise a type we already have.
    let body_c = desugar_struct_literals(
      mctx,
      ctx,
      structs,
      &mut atom_paths,
      known_class_methods,
      known_instances,
      &dict_scope,
      &body_c,
      Some(&residual_typ),
    );
    // Drain this def's own Match/if resolutions right now (AFTER
    // desugar_struct_literals, not right after `check` — that pass is
    // what injects dictionary-projection Match nodes and produces the
    // FINAL body_c a lowering pass sees, so its traversal order is what
    // needs to be captured, not check's own pre-desugar one — see
    // `desugar_struct_literals`'s doc comment), before the NEXT def's
    // check appends more onto the same shared MetaContext — see
    // `CoreProgram::match_resolutions`'s doc comment for why this must
    // stay scoped per-def, not merged at the end of the whole module's
    // check.
    if let Some(program) = core_out.as_deref_mut() {
      let resolutions = mctx.take_match_resolutions();
      seed_match_resolution_paths(&mut atom_paths, structs, &resolutions);
      insert_match_resolutions(program, capture_path, &def.name, resolutions);
    }
    if let Some(program) = core_out {
      insert_checked_def(
        program,
        capture_path,
        &def.name,
        CheckedCoreDef {
          term: body_c.clone(),
          typ: residual_typ.clone(),
          atom_paths: atom_paths.clone(),
        },
      );
    }
    // See `AtomTable::iter`'s own doc comment: a sub-term this branch's
    // `body_c` was desugared/checked through (e.g. `desugar_struct_
    // literals`, which can itself run inference internally) may
    // reference an atom `mctx` interned along the way that lowering the
    // def's own source text never captured — extend `atom_paths` with
    // `mctx`'s full table as a fallback so `raise_core` below never sees
    // an atom it can't resolve.
    let fallback_atoms: Vec<(Atom, GlobalRef)> = mctx
      .atoms()
      .iter()
      .filter(|(_, a)| !atom_paths.contains_key(a))
      .map(|(p, a)| (*a, p.clone()))
      .collect();
    atom_paths.extend(fallback_atoms);
    if body_should_be_unfoldable(&body_c, &residual_typ, mctx.atoms()) {
      mctx.register_def_body(self_atom, body_c.clone());
    }
    new_def.term = raise_core(&body_c, &atom_paths);
    Ok(new_def)
  } else {
    // Same declaration-only policy as the annotated branch above; nothing
    // can be checked here without an inferred body type anyway.
    if mctx.proof_only() || def.has_proof_attr() {
      return Ok(new_def);
    }
    let mut body_lower_ctx = LowerContext::with_config(config.clone(), mctx.atoms_mut());
    let body_c = lower_term(&mut body_lower_ctx, &def.term).map_err(lower_error_to_type_error)?;
    let mut atom_paths = global_atom_paths.clone();
    // `global_atom_paths` wins over a fresh resolution for an
    // already-known atom here too -- see the identical filter in the
    // `if def.typ.is_known()` branch above, for why.
    atom_paths.extend(
      body_lower_ctx
        .resolved_atoms()
        .iter()
        .filter(|(a, _)| !global_atom_paths.contains_key(a))
        .map(|(a, p)| (*a, p.clone())),
    );
    let ty =
      infer(mctx, ctx, structs, &body_c).map_err(|e| infer_error_to_type_error(e, mctx.atoms()))?;
    ctx.insert(self_atom, ty.clone());
    let body_c = desugar_struct_literals(
      mctx,
      ctx,
      structs,
      &mut atom_paths,
      known_class_methods,
      known_instances,
      &dict_scope,
      &body_c,
      Some(&ty),
    );
    // See the annotated branch above: drain this def's own resolutions
    // now (AFTER desugar_struct_literals), before the next def's check
    // appends more.
    if let Some(program) = core_out.as_deref_mut() {
      let resolutions = mctx.take_match_resolutions();
      seed_match_resolution_paths(&mut atom_paths, structs, &resolutions);
      insert_match_resolutions(program, capture_path, &def.name, resolutions);
    }
    // Unlike the annotated branch, there's no pre-existing `Term` for an
    // inferred type — it has to be raised too, and (unlike the checked
    // term) it CAN contain unresolved metavariables at this point, so
    // `zonk` + `generalize` (re-closing any still-unresolved meta as a
    // fresh `Forall`) must run first — see `raise_core`'s module doc for
    // why this is the one case that needs it. No peeled vars exist in
    // this branch (nothing to peel from — the type isn't declared).
    let ty_zonked = zonk(mctx, &ty);
    let ty_generalized = generalize(mctx, &ty_zonked, |_m| {
      DebugName::Named(Identifier::new("T".to_string()))
    });
    if let Some(program) = core_out {
      insert_checked_def(
        program,
        capture_path,
        &def.name,
        CheckedCoreDef {
          term: body_c.clone(),
          typ: ty_generalized.clone(),
          atom_paths: atom_paths.clone(),
        },
      );
    }
    // See `AtomTable::iter`'s own doc comment — the actual fix for the
    // REPL's "Free(atom) missing from atom_paths" crash: `ty_generalized`
    // is an INFERRED type (this branch runs when `def.typ` is `Hole` —
    // no declared type to lower from source text at all), so it can
    // reference an atom `mctx` interned during `infer` itself (e.g.
    // `core_check.rs`'s `primitive_type`, for a literal's default type)
    // that neither `global_atom_paths` (an early snapshot) nor
    // `body_lower_ctx.resolved_atoms()` (lowering-pass-only) ever saw.
    // Reliably reproduced by ANY REPL input before this fix (`cargo run
    // -- repl` wraps each entered expression in exactly this kind of
    // no-declared-type synthetic `def`) — confirmed via `1`, `"hello"`,
    // `true` all panicking identically, and via a temporary debug print
    // showing the missing atom was always `ty_generalized`'s own `Free`
    // reference, freshly interned and absent from `atom_paths` even
    // though `mctx.atoms()` already knew it.
    let fallback_atoms: Vec<(Atom, GlobalRef)> = mctx
      .atoms()
      .iter()
      .filter(|(_, a)| !atom_paths.contains_key(a))
      .map(|(p, a)| (*a, p.clone()))
      .collect();
    atom_paths.extend(fallback_atoms);
    if body_is_reducible_eliminator(&body_c) {
      mctx.register_def_body(self_atom, body_c.clone());
    }
    new_def.typ = raise_core(&ty_generalized, &atom_paths);
    new_def.term = raise_core(&body_c, &atom_paths);
    Ok(new_def)
  }
}

/// Turns an `instance` declaration into a real, checked dictionary value —
/// D2 of `plans/implementations/dictionary-passing-instance-resolution.md`'s
/// new-checker retargeting. A dictionary is just a value of the class's own
/// "class-as-single-constructor-inductive" type (see `register_inductive`'s
/// `Class` branch): each method in `instance.impls_map` is checked
/// independently via `check_one_def_new` (its own declared type, if any,
/// already fully monomorphic — e.g. `I64` substituted for the class's `A` —
/// so no dictionary-specific checking is needed here), then the checked
/// method bodies are assembled into a `Term::Con` in the class's own
/// DECLARED method order (`class_method_order`) — NOT `impls_map`'s
/// iteration order, which is unordered by name, and NOT `instance.cons`'s
/// own order, which follows the `instance` block's own (unspecified
/// relative to the class's) written order.
///
/// Returns `Ok(None)` (rather than erroring) for shapes this phase doesn't
/// yet handle — the class isn't a known class, or a method the class declares
/// has NEITHER an override in `impls_map` NOR a class default — so callers
/// fall back to the pre-existing unchecked pass-through for those instances
/// instead of hard-failing the whole module. A DEFAULTED missing method is
/// spliced here (`ClassMethodSpec.default`), matching the self-hosted
/// `promote_methods`.
#[allow(clippy::too_many_arguments)]
fn check_one_instance_new(
  mctx: &mut MetaContext,
  ctx: &mut TyCtx,
  structs: &StructFields,
  instance: &Instance,
  config: &LowerConfig,
  global_atom_paths: &AtomPathMap,
  known_class_methods: &KnownClassMethods,
  known_instances: &KnownInstances,
  class_method_order: &Map<NamePath, ClassMethods>,
  // Phase 0 capture — see `check_one_def_new`'s doc comment. Each
  // method's OWN `Def.name` is a bare, non-instance-qualified identifier
  // (`instance_inner_parser` parses each method with an ordinary
  // `def_parser`, same as a ordinary top-level def) — passing it through
  // to `check_one_def_new` unqualified would collide across different
  // instances' same-named methods (every `BEq` instance has a `beq`), so
  // each method is captured under `instance.name().append([method_name])`
  // instead, and the instance's own dictionary shape (which method path
  // implements which class, in declared order) is recorded separately —
  // no `CoreTerm::Con` for the instance's own assembled dictionary value
  // is built or captured here; a lowering pass reconstructs it on demand
  // from the per-method paths this records.
  mut core_out: Option<&mut CoreProgram>,
) -> Result<Option<Def>, TypeError> {
  let Some(class_info) = class_method_order.get(&instance.class_name) else {
    return Ok(None);
  };
  let method_specs = &class_info.methods;
  // See `expand_instance_defaults`: a dotted type name or an unparenthesized
  // application arrives as multiple syntactic args for a one-parameter
  // class, so specializing would use the wrong type. Decline (unchecked
  // pass-through) rather than mis-specializing.
  let args_match_params =
    instance.args.len() == class_info.params.len() && instance.args.iter().all(simple_type_arg);
  let mut args: Vec<Option<Term>> = Vec::with_capacity(method_specs.len());
  for spec in method_specs {
    // A method the instance omits but the CLASS defaults is spliced in here,
    // exactly as the self-hosted `promote_methods` does at the source level:
    // the class's own body is checked against the class's declared method
    // type. A genuinely unimplemented AND undefaulted method still falls
    // back to the unchecked pass-through, as before.
    let synthesized;
    let method_def = match instance.impls_map.get(&spec.name) {
      Some(method_def) => method_def,
      None => match &spec.default {
        Some(body) if args_match_params => {
          synthesized = default_instance_method(spec, &class_info.params, &instance.args, body);
          &synthesized
        }
        _ => return Ok(None),
      },
    };
    // An instance is a def which is a value instance of the class — its
    // own constraints (`[BEq A]` in `instance [BEq A] BEq (List A) {...}`)
    // apply to every one of its methods too, even though each method's
    // OWN `Def.type_constraints` is always empty (the `[BEq A]` was
    // written on the `instance` line, not the individual `def beq (...)`
    // line). Without this, a method that recursively calls a class method
    // on the instance's own constrained type variable (e.g. `beq`'s
    // `BEq.beq x_tail y_tail`, needing a `BEq A` dictionary while `A` is
    // still abstract) can never resolve it. The synthesized default gets
    // the same treatment.
    let mut method_def = method_def.clone();
    method_def
      .type_constraints
      .extend(instance.constraints.iter().cloned());
    let method_capture_path = instance.name().clone().append(vec![spec.name.clone()]);
    let checked = check_one_def_new(
      mctx,
      ctx,
      structs,
      &method_def,
      config,
      global_atom_paths,
      known_class_methods,
      known_instances,
      core_out.as_deref_mut(),
      &method_capture_path,
    )?;
    args.push(Some(checked.term));
  }
  if let Some(program) = core_out {
    program.instances.insert(
      instance.name().clone(),
      CoreInstanceInfo {
        class_name: instance.class_name.clone(),
        method_paths: method_specs
          .iter()
          .map(|m| instance.name().clone().append(vec![m.name.clone()]))
          .collect(),
      },
    );
  }
  let cons = constructor(
    instance.class_name.last().clone(),
    instance.class_name.clone(),
    args,
  );
  // Forall-wrap over the instance's own generic params before publishing
  // this dictionary def's `.typ` — this is what OTHER modules/files
  // actually read back (via `module.get_def`/`ground_truth_from_loaded`)
  // to build their OWN `ctx` entry for this instance atom, a separate
  // path from (and just as important as) the same Forall-wrap this
  // module's own pre-registration loop above applies for in-file forward
  // references. Without it, a still-generic instance's (`instance {A :
  // Type} Append (List A) {...}`) declared type publishes with "A" as a
  // bare, un-Forall-bound free identifier — every consumer's `lower_term`
  // then resolves it through the same fallback any other unbound
  // lowercase name gets, permanently fixing "A" to ONE shared,
  // non-reinstantiable atom instead of something `instantiate_foralls`
  // can freshly re-instantiate per use site.
  let typ_with_foralls = instance
    .params
    .iter()
    .rev()
    .fold(instance.typ().clone(), |body, param| {
      forall(param.clone(), body)
    });
  Ok(Some(def(
    instance.name().clone(),
    Vec::new(),
    typ_with_foralls,
    Term::Con(cons),
    instance.attributes.clone(),
  )))
}

/// The real, production module-level entry point for the checker — B0c of
/// `plans/implementations/typechecker-de-bruijn-core.md`'s cutover phase,
/// now the sole checker (the old name-keyed-unifier checker it replaced,
/// `eval::type::type_check_module_decls`, has been removed — see
/// `plans/implementations/core-term-closure-evaluator.md`). Reuses
/// `elaborate_decls`/`check_strict_positivity`/`check_termination_all`
/// from the old checker's module (none of which are implicated in the
/// name-collision bug this whole redesign targets — they don't touch
/// unification) rather than reimplementing them.
///
/// Known, documented gap relative to full parity: `Decl::Ins` (instance)
/// bodies are NOT checked by this path — passed through unchanged, same
/// as `Decl::DefMacro`/`Decl::DeclGen`/`Decl::MacroCall`/`Decl::Infix`/
/// `Decl::Open` already are in the OLD checker too. This mirrors the
/// "coarse class-method approximation" already documented at the top of
/// this file — real per-instance validation is
/// `implementations/dictionary-passing-instance-resolution.md`'s job (a
/// later phase this cutover is a prerequisite for), not attempted here.
pub fn type_check_module_decls_new(
  path: &ModulePath,
  decls: Vec<SourceContext<Decl>>,
  loaded: &LoadedModules,
) -> Result<Vec<SourceContext<Decl>>, TypeError> {
  type_check_module_decls_new_inner(path, decls, loaded, None)
}

/// Same as `type_check_module_decls_new`, plus opt-in whole-program
/// `CoreTerm` retention (Phase 0 of
/// `plans/implementations/core-term-closure-evaluator.md`) — every
/// checked def's/instance-method's pre-`raise_core` body, plus enough
/// `Match`/inductive/instance metadata for a `CoreTerm -> IR` lowering
/// pass to consume, are captured into `core_out` when `Some`. `None`
/// (via `type_check_module_decls_new`'s thin wrapper, every existing
/// call site) is behaviorally and cost-wise identical to before this was
/// added.
pub fn type_check_module_decls_new_inner(
  path: &ModulePath,
  decls: Vec<SourceContext<Decl>>,
  loaded: &LoadedModules,
  mut core_out: Option<&mut CoreProgram>,
) -> Result<Vec<SourceContext<Decl>>, TypeError> {
  let decls: Vec<SourceContext<Decl>> = if loaded.config.test_mode {
    decls
  } else {
    decls
      .into_iter()
      .filter(|ctx| match ctx.value() {
        Decl::Use(u) if u.has_cfg_test_attr() => false,
        Decl::Open(o) if o.has_cfg_test_attr() => false,
        _ => true,
      })
      .collect()
  };

  let elaborated = elaborate_decls(decls, loaded);
  let expanded = expand_macros(elaborated, loaded, path).map_err(TypeError::MacroExpansion)?;
  check_opaque_and_native_returns(&expanded, loaded)?;
  // Registration/alias view: `with`-block declarations flattened to leaves,
  // so their block-prefixed names are in `known_globals` and the block open
  // can alias them. The checking loop below re-wraps them in `ScopedOpen`.
  let flat_expanded: Vec<SourceContext<Decl>> = flatten_with_bodies(expanded.clone());
  // Phase 0 capture: each inductive's constructors, in declaration order
  // (order *is* the constructor's tag, matching the recursor-compilation
  // convention `lower.rs`/`eval_term.rs` already use) — read directly off
  // the surface `Decl::Type` data, no dependency on `register_inductive`'s
  // internal `StructFields` bookkeeping.
  if let Some(program) = core_out.as_deref_mut() {
    // EVERY loaded module first, then the captured ones below override with
    // their own (unchecked -> checked, but the same names/tags).
    //
    // `loaded` is where an IMPORTED module's types live: `init::copy` is in
    // the default module set, so a captured def that projects a `Copy`
    // dictionary (`Copy.copy x`, lowered as the instance's own single-
    // constructor `Con`) needs `Copy` in `program.inductives` or lowering
    // stops with `UnknownInductive(ModulePath([Copy]))`. Seeding only from
    // `flat_expanded` covered this file's OWN declarations and nothing else,
    // which is why a `Copy.copy` in a user def lowered (the class is reached
    // through `use init {*}`, whose decls ARE captured for `'prelude`) while
    // the same call in `init/src/prelude.mo` itself did not.
    for module in loaded.modules() {
      for ind in module.inductives() {
        let struct_field_names = match ind.constructors().as_slice() {
          [only] => Some(only.params.iter().map(|p| p.name.clone()).collect()),
          _ => None,
        };
        program.inductives.insert(
          ind.name().clone(),
          CoreInductiveInfo {
            constructors: ind
              .constructors()
              .iter()
              .map(|c| CoreConstructorInfo {
                name: c.name().last().clone(),
                arity: c.params.len() as u32,
              })
              .collect(),
            struct_field_names,
          },
        );
      }
    }
    for decl in &flat_expanded {
      if let Decl::Type(ind) = &**decl {
        // A single-constructor ("struct-shaped") inductive's sole
        // constructor's params, in declaration order — needed to
        // re-order a `CoreLit::StructLit`/`StructUpdate` (keyed by field
        // name, unordered) into an ordinary positional `Con` at lowering
        // time.
        let struct_field_names = match ind.constructors().as_slice() {
          [only] => Some(only.params.iter().map(|p| p.name.clone()).collect()),
          _ => None,
        };
        program.inductives.insert(
          ind.name().clone(),
          CoreInductiveInfo {
            constructors: ind
              .constructors()
              .iter()
              .map(|c| CoreConstructorInfo {
                name: c.name().last().clone(),
                arity: c.params.len() as u32,
              })
              .collect(),
            struct_field_names,
          },
        );
      }
    }
  }
  let mut atoms = AtomTable::new();
  let known_class_methods = collect_known_class_methods(loaded, &flat_expanded, &mut atoms);
  let class_method_order = collect_class_method_order(loaded, &flat_expanded);

  let GroundTruth {
    mut ctx,
    mut infix,
    mut known_globals,
    mut structs,
  } = ground_truth_from_loaded(loaded, &mut atoms);
  for decl in &flat_expanded {
    if let Decl::Infix(i) = &**decl {
      infix.insert(i.operator().clone(), i.name().clone());
    }
  }

  let mut opens: Vec<&Open> = Vec::new();
  if let Some(prelude_module) = loaded.get_module(&prelude_path()) {
    opens.extend(prelude_module.get_opens().iter().map(|ctx| ctx.value()));
  }
  let file_opens: Vec<&Open> = expanded
    .iter()
    .filter_map(|decl| match &**decl {
      Decl::Open(o) => Some(o),
      _ => None,
    })
    .collect();
  opens.extend(file_opens);

  let config_no_aliases = LowerConfig {
    infix: infix.clone(),
    ..Default::default()
  };
  register_type_decls(
    &mut ctx,
    &mut known_globals,
    &mut structs,
    &flat_expanded,
    &config_no_aliases,
    &mut atoms,
  );
  // Needs `structs`/`infix` fully populated (see `collect_known_instances`'s
  // own doc comment) -- moved here from right after parsing, before
  // `register_type_decls` had run.
  let known_instances = collect_known_instances(loaded, &flat_expanded, &structs, &mut atoms);
  for decl in &flat_expanded {
    if let Decl::Def(def) = &**decl {
      let atom = atoms.intern(GlobalRef::Local(def.name.clone()));
      known_globals.insert(GlobalRef::Local(def.name.clone()), atom);
    }
  }
  // An instance becomes an ordinary def too (see the `Decl::Ins` arm
  // below) — pre-register its own name/type here, same as an ordinary
  // `Decl::Def` just above, so a sibling def processed earlier in file
  // order can still forward-reference it (e.g. a class method call site
  // resolved before the instance producing its dictionary is reached).
  for decl in &flat_expanded {
    if let Decl::Ins(instance) = &**decl {
      let atom = atoms.intern(GlobalRef::Local(instance.name().clone()));
      known_globals.insert(GlobalRef::Local(instance.name().clone()), atom);
      // An instance's own generic params (`instance {A : Type} Append
      // (List A) {...}`) never go through `elaborate_decls`'s Forall-
      // elaboration the way a `Decl::Def`'s declared type does (that pass
      // only looks at `Decl::Def`s) — lowering `instance.typ()` as-is
      // (just `Append (List A)`, "A" a free lowercase identifier with no
      // binder) resolves "A" through the same global-name fallback every
      // OTHER unbound lowercase identifier gets, permanently fixing it to
      // ONE shared, non-reinstantiable atom for this instance's ENTIRE
      // registered type. Every later `infer` of this instance's own
      // dictionary value (e.g. `xs ++ ys`, needing `Append (List I64)`'s
      // concrete element type to pin down an outer `BEq.beq` call) then
      // tries to unify a real concrete type against this frozen
      // placeholder atom and fails, instead of freshly re-instantiating
      // it per use the way any other polymorphic def's type would.
      // Forall-wrap over the instance's own declared params first so
      // `instantiate_foralls` can do exactly that.
      let typ_with_foralls = instance
        .params
        .iter()
        .rev()
        .fold(instance.typ().clone(), |body, param| {
          forall(param.clone(), body)
        });
      if let Ok(typ_c) = lower_term(
        &mut LowerContext::with_config(config_no_aliases.clone(), &mut atoms),
        &typ_with_foralls,
      ) {
        ctx.insert(atom, typ_c);
      }
    }
  }
  let aliases = compute_unqualified_aliases(&known_globals, &structs, &opens);
  // Owned copy of `opens`, independent of `expanded`'s borrow (`opens`
  // itself holds `&Open`s borrowed from `expanded`'s `Decl::Open` decls) —
  // needed below since `Decl::ScopedOpen` handling in the per-decl loop
  // must build an augmented opens list while `expanded` is being moved
  // into that same loop.
  let owned_opens: Vec<Open> = opens.iter().map(|o| (*o).clone()).collect();
  // Constructors of every inductive this file IMPORTS, so a bare
  // constructor works in an ordinary position -- see
  // `compute_bare_constructors`'s doc comment for the measurement
  // against the self-hosted compiler.
  let bare_constructors =
    compute_bare_constructors(&known_globals, &structs, &flat_expanded, &mut atoms);
  let config = LowerConfig {
    infix,
    unqualified_aliases: aliases,
    bare_constructors: bare_constructors.clone(),
    ..Default::default()
  };

  for decl in &flat_expanded {
    if let Decl::Def(def) = &**decl
      && def.typ.is_known()
    {
      let self_atom = atoms.intern(GlobalRef::Local(def.name.clone()));
      if let Ok(typ_c) = lower_term(
        &mut LowerContext::with_config(config.clone(), &mut atoms),
        &def.typ,
      ) {
        let (typ_c, _) = elaborate_constrained_type(
          typ_c,
          def.type_constraints(),
          &def.term,
          &structs,
          &mut atoms,
        );
        ctx.insert(self_atom, typ_c);
      }
    }
  }
  // Unconditional -- unlike the type-registration loop just above (gated
  // on `def.typ.is_known()`), a def's param NAMES/defaults come from its
  // own BODY's `Lam` chain (`def_param_names`), not its declared type, so
  // an inferred-type def still registers its param names here.
  for decl in &flat_expanded {
    if let Decl::Def(def) = &**decl {
      let self_atom = atoms.intern(GlobalRef::Local(def.name.clone()));
      register_def_params(&mut structs, self_atom, &def.term, &config, &mut atoms);
    }
  }

  let mut mctx = MetaContext::new_with_atoms(atoms);
  // `[host] verify = "declarations"` on the module's mote (`proofs/`): parse,
  // resolve, register — but do not check proof bodies or proof terms. Monad
  // is the verification gate; see AGENTS.md "Compiler roles".
  let proof_only = path.segments().first().is_some_and(|mote| {
    crate::term::module::mote_host_verify(mote.as_str())
      == crate::term::mote::HostVerify::Declarations
  });
  mctx.set_proof_only(proof_only);
  if core_out.is_some() {
    mctx.enable_match_capture();
  }
  // A `use`d TYPE ALIAS must unfold during THIS module's unification too: a
  // consumer spells `def Command (E : Type) (Msg : Type) : Type :=
  // trunk::Command E Msg ItsOwn` over a shared generic core, and every module
  // writing `Command E Msg` has to see through it. `def_bodies` is populated
  // per-def while a module checks its own decls, so a foreign alias has no
  // body anywhere the consumer can see (measured: `nbodies=0`).
  register_foreign_type_aliases(&mut mctx, config_no_aliases.clone(), loaded, path);
  let mut errors: Vec<TypeError> = Vec::new();
  let mut checked: Vec<SourceContext<Decl>> = Vec::with_capacity(expanded.len());
  let module_context = std::sync::Arc::new(ModuleContext::new(path.clone(), None));
  // `raise_core`'s reverse `Atom -> ModulePath` lookup for global names —
  // built once from the now-fully-populated `known_globals` (every
  // default/loaded-module name plus this file's own), reused for every
  // def (each def additionally extends its OWN copy with its peeled
  // Forall params — see `check_one_def_new`).
  // Inverting `known_globals` is many-to-one: a qualified spelling
  // (`std::base::Ordering`) deliberately shares its atom with the local
  // one (`Ordering`) so both are the same type. The LOCAL spelling must
  // win this inversion -- it is the canonical path global assembly
  // (`lower_core_ir`) and `raise_core` key on, and map iteration order
  // must not decide which one a def is recorded under.
  let mut global_atom_paths: AtomPathMap = AtomPathMap::new();
  for (path, atom) in known_globals.iter() {
    let local_wins = matches!(path, GlobalRef::Local(_));
    match global_atom_paths.get(atom) {
      Some(GlobalRef::Local(_)) if !local_wins => {}
      _ => {
        global_atom_paths.insert(*atom, path.clone());
      }
    }
  }
  // Cross-module bare-name collision guard: `known_globals`'s BARE entry
  // for a given name (`list_contains`, say) is shared across every
  // MODULE that happens to declare something under that same bare name
  // (`ground_truth_from_loaded` interns every loaded module's defs under
  // their own bare `def.name`, one flat map for the whole program) --
  // two genuinely independent modules (`lang.module`/`string`, in the
  // real corpus) both declaring `list_contains` end up sharing ONE bare
  // atom. `ctx`'s own TYPE lookup for THIS module's own self-references
  // is already correct regardless (the `for decl in &expanded { ...
  // known_globals.insert(def.name.clone(), atom) ... }` loop above, and
  // `ctx`'s equivalent, re-register LAST, winning over whatever
  // `ground_truth_from_loaded`'s cross-module iteration left there) --
  // but `global_atom_paths` (this atom's PATH, not its type -- used by
  // `lower_program`'s whole-program `GlobalInterner` to assign a GLOBAL
  // SLOT during lowering) was still built from `known_globals`'s raw,
  // still-bare KEY. Force THIS module's own defs'/instances' bare atoms
  // to resolve through their OWN qualified path here, UNCONDITIONALLY
  // (not just for names that happen to collide -- an earlier, narrower
  // version of this fix needed to know which names were "genuinely
  // colliding," but that's no longer necessary now that
  // `insert_checked_def` inserts every def under BOTH its bare and
  // qualified `CoreProgram.defs` keys unconditionally: a non-colliding
  // name's bare and qualified slots simply hold the same body, so
  // forcing every self-reference through the qualified one is free and
  // always correct, colliding or not). This is what makes
  // `insert_checked_def`'s qualified slot reachable at all from a
  // same-module self-reference -- without it, `lang.module.mo`'s own
  // `list_contains` and `string.mo`'s own `list_contains` would both
  // still resolve their own bare self-references through the SAME
  // shared bare slot (whichever module's body was inserted last).
  // `Decl::Ins` (instance dictionaries) deliberately excluded here: an
  // instance's own name is already a synthesized, near-globally-unique
  // identifier ("instance-Similar-Identifier", one per (class, type)
  // pair) — qualifying it too would force its self-references through
  // the qualified path while `program.instances`/`check_one_instance_
  // new` still register it under the bare name only, unconditionally
  // (never double-inserted the way `insert_checked_def` handles
  // `program.defs`) -- a real regression found running lang's own
  // `Similar`-class tests (14 instances, one per lang.types.mo type)
  // through this exact override before it was narrowed to `Decl::Def`.
  //
  // Gated on `core_out.is_some()`: this override's ENTIRE purpose is
  // making `insert_checked_def`'s qualified `CoreProgram.defs` slot
  // reachable from a same-module self-reference, which only matters
  // when a `CoreProgram` is actually being captured (whole-program
  // lowering, `lower_program`'s `GlobalInterner`). When `core_out` is
  // `None` (`type_check_module_decls_new`'s ordinary single-module
  // path, e.g. every `load_module_from_text` call), this function's
  // OUTPUT is a raised old-style `Term` (`raise_core`, below, using this
  // same `global_atom_paths`/`atom_paths`), consumed by the OLD
  // Scope-based tree-walker -- which registers every def under its BARE
  // name, never a module-qualified one. Forcing `atom_paths` to the
  // qualified path here unconditionally made `raise_core` emit a
  // `Term::Global` the old scope could never resolve (confirmed
  // regression: `init/string.mo`'s `String.is_empty` calling its own
  // sibling `String.length` raised to `Global("string.String.length")`,
  // "not found" at runtime -- the old scope only knows `"String.length"`).
  if core_out.is_some() {
    for decl in &expanded {
      match &**decl {
        Decl::Def(def) => {
          let bare_atom = mctx.atoms_mut().intern(GlobalRef::Local(def.name.clone()));
          global_atom_paths.insert(
            bare_atom,
            GlobalRef::Local(NamePath::from(path.clone()).extend_borrowed(&def.name)),
          );
        }
        _ => {}
      }
    }
  }
  let expanded_scoped = with_bodies_as_scoped(expanded.clone());
  for decl_ctx in expanded_scoped {
    let decl = decl_ctx.value().clone();
    let result: Result<Decl, TypeError> = match decl {
      Decl::Use(ref u) => {
        if loaded.get_module(&u.module_path).is_none() {
          Err(TypeError::Scope(
            ScopeError::PathNotFound(u.module_path.clone().into()),
            SourceRange::default(),
          ))
        } else {
          Ok(decl.clone())
        }
      }
      Decl::Def(def) => {
        // Module-qualified -- `insert_checked_def` (called from
        // `check_one_def_new`) additionally stores this under `def.name`
        // bare too, so either form finds it.
        let capture_path = NamePath::from(path.clone()).extend_borrowed(&def.name);
        check_one_def_new(
          &mut mctx,
          &mut ctx,
          &structs,
          &def,
          &config,
          &global_atom_paths,
          &known_class_methods,
          &known_instances,
          core_out.as_deref_mut(),
          &capture_path,
        )
        .map(Decl::Def)
      }
      Decl::Type(ref ind) => check_strict_positivity(path, ind).map(|()| decl.clone()),
      Decl::Ins(ref instance) => {
        // `Module`'s own `instances` field (`term/module.rs`'s `module()`
        // constructor) is built by a plain top-level filter over these
        // checked decls for `Decl::Ins` — the OLD checker's runtime
        // class-dispatch fallback (`eval.rs`'s `resolve_class_method_instance`)
        // and `find_instance` both depend on finding it there. So the
        // original `Decl::Ins` MUST keep passing through unchanged (never
        // replaced by the dictionary `Decl::Def` below) — the dictionary is
        // pushed as an ADDITIONAL, separate top-level decl instead.
        match check_one_instance_new(
          &mut mctx,
          &mut ctx,
          &structs,
          instance,
          &config,
          &global_atom_paths,
          &known_class_methods,
          &known_instances,
          &class_method_order,
          core_out.as_deref_mut(),
        ) {
          Ok(Some(dict_def)) => {
            checked.push(decl_ctx.with(Decl::Def(dict_def)));
            Ok(decl.clone())
          }
          // The instance doesn't fit the single-param-class dictionary
          // model this phase handles (e.g. its class isn't in
          // `class_method_order`, or an expected method is missing from
          // `impls_map` — a default-method override, out of scope for
          // now) — fall back to the pre-existing unchecked pass-through
          // rather than erroring on cases this phase doesn't cover yet.
          Ok(None) => Ok(decl.clone()),
          Err(e) => Err(e),
        }
      }
      Decl::ScopedOpen {
        ref path,
        ref filter,
        ref decl,
        ..
      } => {
        // Widen `unqualified_aliases` with names the scoped `open` makes
        // reachable, but ONLY for checking this one wrapped declaration —
        // `config`/`opens` outside this arm are left untouched, so the
        // widening never leaks to sibling decls. Re-wrap the checked inner
        // decl back into `ScopedOpen` (rather than unwrapping it here) so
        // this function's `Vec<SourceContext<Decl>> -> Vec<SourceContext<Decl>>`
        // contract stays intact; `Module::add_decl` unwraps it later.
        let scoped_open_val = Open {
          source_location: SourceRange::default(),
          path: path.clone(),
          filter: filter.clone(),
          attributes: vec![],
        };
        let mut scoped_opens: Vec<&Open> = owned_opens.iter().collect();
        scoped_opens.push(&scoped_open_val);
        let scoped_aliases = compute_unqualified_aliases(&known_globals, &structs, &scoped_opens);
        let mut scoped_config = config.clone();
        scoped_config.unqualified_aliases.extend(scoped_aliases);

        let rewrap = |inner: Decl| Decl::ScopedOpen {
          path: path.clone(),
          filter: filter.clone(),
          attributes: vec![],
          decl: Box::new(inner),
        };
        match &**decl {
          Decl::Def(def) => {
            // Module-qualified -- see the identical comment at the
            // ordinary `Decl::Def` arm above. A `with`-block inner name
            // already carries the block prefix, so it must not be prefixed
            // a second time.
            let capture_path = if def.name.remove_prefix(path).is_some() {
              def.name.clone()
            } else {
              NamePath::from(path.clone()).extend_borrowed(&def.name)
            };
            check_one_def_new(
              &mut mctx,
              &mut ctx,
              &structs,
              def,
              &scoped_config,
              &global_atom_paths,
              &known_class_methods,
              &known_instances,
              core_out.as_deref_mut(),
              &capture_path,
            )
            .map(|d| rewrap(Decl::Def(d)))
          }
          other_inner => Ok(rewrap(other_inner.clone())),
        }
      }
      Decl::Generated(inner) => {
        // Mirrors the OLD checker's own `Decl::Generated` handling
        // (`type_check_decl`'s `Generated` arm): check each nested decl
        // the same way, stopping at the first error.
        let mut checked_inner = Vec::with_capacity(inner.len());
        let mut first_err = None;
        for d in inner {
          match d {
            Decl::Def(def) => {
              // Module-qualified -- see the identical comment at the
              // ordinary `Decl::Def` arm above.
              let capture_path = NamePath::from(path.clone()).extend_borrowed(&def.name);
              match check_one_def_new(
                &mut mctx,
                &mut ctx,
                &structs,
                &def,
                &config,
                &global_atom_paths,
                &known_class_methods,
                &known_instances,
                core_out.as_deref_mut(),
                &capture_path,
              ) {
                Ok(nd) => checked_inner.push(Decl::Def(nd)),
                Err(e) => {
                  first_err = Some(e);
                  break;
                }
              }
            }
            other => checked_inner.push(other),
          }
        }
        match first_err {
          Some(e) => Err(e),
          None => Ok(Decl::Generated(checked_inner)),
        }
      }
      // `Decl::Ins`/`DefMacro`/`DeclGen`/`MacroCall`/`Infix`/`Open` all
      // pass through unchecked — see this function's doc comment.
      other => Ok(other),
    };
    match result {
      Ok(d) => checked.push(decl_ctx.with(d)),
      Err(e) => errors.push(TypeError::Context {
        name: Some(decl_ctx.value().to_ref().into_owned()),
        loc: decl_ctx.loc.clone(),
        err: Box::new(e),
        module: module_context.clone(),
      }),
    }
  }

  if !errors.is_empty() {
    return Err(TypeError::Many(errors));
  }

  let defs: Vec<&Def> = checked
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::Def(d) => Some(d),
      _ => None,
    })
    .collect();
  if !defs.is_empty() {
    check_termination_all(&defs).map_err(TypeError::Termination)?;
  }

  Ok(checked)
}

/// Build a whole-program `CoreProgram` by checking `modules` (each an
/// already-parsed, unchecked module's own `(path, decls)`) against
/// `loaded` — Phase 0's driver.
///
/// `loaded` must already be a fully-loaded `LoadedModules` (built via the
/// normal `default_modules()`/`load_module_from_text`/`load_module_files`
/// pipeline, unmodified — this driver does not mutate it) so every
/// module's own `check_one_def_new`/`check_one_instance_new` calls can
/// resolve names against the complete set of already-checked siblings.
/// Deliberately does NOT read `loaded.modules()`'s own stored decls —
/// those are already the CHECKED, raised `Term`-based output of the
/// normal loading pipeline, not the unchecked surface syntax this
/// function's `type_check_module_decls_new_inner` calls need as input.
/// Callers supply each module's raw decls directly (e.g. via
/// `term::module::load_decls`/`load_decls_from_text_with_path`), which
/// they already had in hand before the normal pipeline consumed and
/// replaced them.
///
/// Modules can be checked in any order: each call only reads `loaded`
/// (already fully populated, order-independent) for name resolution and
/// writes its own independent output into `program` — there's no
/// cross-call ordering dependency the way the real loading pipeline has
/// via `load_decl_uses_modules`.
pub fn check_all_modules_capturing_core(
  modules: &[(ModulePath, Vec<SourceContext<Decl>>)],
  loaded: &LoadedModules,
) -> Result<CoreProgram, TypeError> {
  let mut program = CoreProgram::new();
  for (path, decls) in modules {
    type_check_module_decls_new_inner(path, decls.clone(), loaded, Some(&mut program))?;
  }
  Ok(program)
}

#[cfg(test)]
mod test {
  use super::*;

  fn print_report(file: &str, report: &ModuleReport) {
    eprintln!(
      "== {file}: {}/{} defs checked, {} skipped decls ==",
      report.passed(),
      report.defs.len(),
      report.skipped.len()
    );
    if let Some(e) = &report.parse_error {
      eprintln!("  PARSE/LOAD ERROR: {e}");
    }
    for outcome in &report.defs {
      match &outcome.result {
        Ok(()) => eprintln!("  PASS {}", outcome.name),
        Err(e) => eprintln!("  FAIL {} — {:?}", outcome.name, e),
      }
    }
  }

  // -------------------------------------------------------------------
  // Small, controlled fixtures first — confirm the harness itself
  // works before pointing it at real files with unknown content.
  // -------------------------------------------------------------------

  #[test]
  fn test_harness_checks_simple_monomorphic_def() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def one : I64 := 1\n");
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_harness_supports_cross_def_reference() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def one : I64 := 1\ndef two : I64 := one\n");
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  #[test]
  fn test_harness_supports_forward_reference_to_later_sibling_def() {
    // `first` (checked FIRST, in file order) calls `second`, declared
    // AFTER it — matches std/list.mo's real list_show/show_body shape
    // exactly (list_show, defined first, calls show_body, defined
    // after it). Both are explicitly typed, so `ctx`'s pre-registration
    // pass covers this regardless of processing order.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def first : I64 := second\ndef second : I64 := 1\n");
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  /// Type-check one probe source through the PRODUCTION entry. The
  /// harness above (`check_module_source`) never calls
  /// `check_opaque_and_native_returns`, so an opaque-rule probe written
  /// against it would pass on broken code.
  fn check_opaque_source(source: &str) -> Result<usize, TypeError> {
    let env = ModuleCheckEnv::new();
    let parsed = parse_file(source).expect("probe source parses");
    let path = ModulePath::top("'opaque_rules_probe");
    let checked = type_check_module_decls_new(&path, parsed.decls, &env.loaded)?;
    Ok(checked.len())
  }

  // ── `#[opaque]` declarations: exactly one nullary witness ──
  //
  // An opaque type is native-backed, so a native can produce a value of
  // it; with zero constructors that value would inhabit what would
  // otherwise be the empty type (`False`). The rule is therefore
  // "exactly one NULLARY witness", not "at least one".

  #[test]
  fn test_opaque_type_with_no_constructors_is_rejected() {
    let err = check_opaque_source("#[opaque] type T { }\n")
      .expect_err("an #[opaque] type with zero constructors must be rejected");
    let msg = err.to_string();
    assert!(msg.contains("opaque type `T`"), "got: {msg}");
    assert!(
      msg.contains("must declare exactly one nullary witness constructor"),
      "got: {msg}"
    );
  }

  #[test]
  fn test_opaque_witness_must_be_nullary() {
    let err = check_opaque_source("#[opaque] type T { w (x : I64) }\n")
      .expect_err("a non-nullary #[opaque] witness must be rejected");
    let msg = err.to_string();
    assert!(msg.contains("opaque type `T`"), "got: {msg}");
    assert!(
      msg.contains("must declare exactly one nullary witness constructor"),
      "got: {msg}"
    );
  }

  #[test]
  fn test_opaque_type_with_two_constructors_is_rejected() {
    let err = check_opaque_source("#[opaque] type T { a, b }\n")
      .expect_err("an #[opaque] type with two constructors must be rejected");
    assert!(
      err
        .to_string()
        .contains("must declare exactly one nullary witness constructor"),
      "got: {err}"
    );
  }

  #[test]
  fn test_opaque_single_nullary_witness_is_accepted() {
    let count = check_opaque_source("#[opaque] type T { w }\ndef id_t (x : T) : T := x\n")
      .expect("one nullary witness is the legal shape");
    assert_eq!(count, 2, "type + def");
  }

  // ── Module-qualified references (`NameRef::Qn`) ──
  //
  // `plans/implementations/qualified-names.md` makes `::` qualification
  // valid in expression AND type-annotation position. Phase 1's gate
  // asked for these tests and they were never written, which is why a
  // half-wired feature shipped green: no corpus file uses `::` outside a
  // `use` path, so nothing else exercises any of this.

  /// The regression that motivated the whole pass: a qualified name in a
  /// TYPE annotation used to panic (`free_vars` unwrapping a `Qn`'s
  /// `to_name_path()`, which is always `None`), aborting a whole-
  /// directory `monad check` with exit 101. Must be an ordinary check.
  #[test]
  fn test_qualified_name_in_type_annotation_does_not_panic() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::base {}\n\ndef o : std::base::Ordering := std::base::Ordering.lt\n",
    );
    assert_eq!(report.defs.len(), 1, "report: {report:?}");
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  /// A qualified reference to a plain `def`.
  #[test]
  fn test_qualified_def_reference_resolves() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::process {}\n\ndef p : I64 := std::process::process_id\n",
    );
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  /// The DOTTED name half (`IO.println`) behind a `::` module half --
  /// the fully-qualified spelling the design doc calls canonical, and
  /// the shape most of std actually declares (`pub def IO.println`, not
  /// `println`). The host used to leave `.println` unconsumed and read
  /// it as an infix `.` operator.
  #[test]
  fn test_qualified_reference_with_dotted_name_half_resolves() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::io {}\n\ndef greet (args : List String) : IO Unit := std::io::IO.println \"hi\"\n",
    );
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  /// A qualified name that resolves to nothing is a normal diagnostic,
  /// not a panic and not a silent pass.
  #[test]
  fn test_unknown_qualified_name_reports_cleanly() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def bad : I64 := std::nosuch::thing\n");
    assert_eq!(report.defs.len(), 1, "report: {report:?}");
    assert!(
      report.defs[0].result.is_err(),
      "an unresolvable qualified name must be an error"
    );
  }

  /// The module half must be LOAD-BEARING. Resolving a `Qn` by its name
  /// half alone would make `std::totally::bogus::String.concat` silently
  /// mean `String.concat`, turning the qualifier into decoration and
  /// letting a typo through as a working reference.
  #[test]
  fn test_qualified_name_with_wrong_module_is_unbound() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def a : String := std::totally::bogus::String.concat \"a\" \"b\"\n",
    );
    assert_eq!(report.defs.len(), 1, "report: {report:?}");
    assert!(
      report.defs[0].result.is_err(),
      "a qualified name whose MODULE half is wrong must not resolve"
    );
  }

  /// Both spellings of one name must be the SAME type, not two. Atoms
  /// are keyed by spelling, so the qualified form is deliberately
  /// aliased onto the local form's atom -- without that, this reports
  /// "type mismatch: `Ordering` vs. `std::base::Ordering`", a name
  /// failing to match itself.
  #[test]
  fn test_qualified_and_bare_spellings_are_one_type() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::base {Ordering}\n\ndef o : Ordering := std::base::Ordering.lt\n",
    );
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_harness_catches_real_type_error() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def bad : I64 := \"not a number\"\n");
    assert_eq!(report.defs.len(), 1);
    assert!(report.defs[0].result.is_err());
  }

  // -------------------------------------------------------------------
  // Over-application: more arguments than the callee declares.
  //
  // `f a b d` for `f : A -> B -> C` applies `d` to `C`, which is not a
  // function. The host has always rejected this (`expect_pi` ->
  // `ExpectedFunctionType`); the SELF-HOSTED checker did not, and a program
  // it accepted compiled into a call through a non-function and died with
  // SIGSEGV (`plans/implementations/2026-11-15-over-applied-def-miscompiles.md`).
  // The self-hosted rule now matches this one, and these pins hold the host's
  // half of the pair: without them a change that loosened `expect_pi` would
  // leave the two checkers disagreeing again, with no test saying so.
  //
  // Each rejection is paired with the acceptance that makes the rule mean
  // "over-applied" rather than "the result is not a Pi": `f 1 2` also leaves
  // `I64` behind and is legal, and so is a surplus argument when the RESULT is
  // a function.

  /// The plan's own reproduction, reduced to its essentials.
  #[test]
  fn test_an_over_applied_def_is_rejected() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def two (a : I64) (b : I64) : I64 := a + b\ndef bad : I64 := two 1 2 3\n",
    );
    assert_eq!(report.defs.len(), 2, "report: {report:?}");
    assert_eq!(report.passed(), 1, "the callee itself checks: {report:?}");
    assert!(
      report.defs[1].result.is_err(),
      "`two 1 2 3` applies a third argument to an `I64`: {report:?}"
    );
  }

  /// The diagnostic is the RULE, not merely an error: the surplus argument is
  /// applied to the call's RESULT, so `ExpectedFunctionType` is what carries
  /// that type (`infer_error_to_type_error` renders it as
  /// ``expected a function type, found `I64` ``). Asserting the variant rather
  /// than the rendered string keeps this pin off the atom table: the report
  /// carries the structured error, and rendering it is the CLI's job.
  #[test]
  fn test_an_over_applied_def_reports_an_expected_function_type() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def two (a : I64) (b : I64) : I64 := a + b\ndef bad : I64 := two 1 2 3\n",
    );
    let msg = format!("{:?}", report.defs[1].result);
    assert!(
      msg.contains("ExpectedFunctionType"),
      "the surplus argument is applied to the result, which is not a function: got {msg}"
    );
  }

  /// A NULLARY def has no parameter at all, so its first argument is surplus.
  #[test]
  fn test_an_applied_nullary_def_is_rejected() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def n0 : I64 := 7\ndef bad : I64 := n0 1\n");
    assert!(
      report.defs[1].result.is_err(),
      "`n0 1` applies a value of type `I64`: {report:?}"
    );
  }

  /// The control: a SATURATED call of the same def is accepted. `f 1 2` leaves
  /// `I64` behind exactly as the over-applied call does, so a rule keyed only
  /// on "the residual is not a Pi" would reject this too.
  #[test]
  fn test_a_saturated_def_call_is_accepted() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def two (a : I64) (b : I64) : I64 := a + b\ndef good : I64 := two 1 2\n",
    );
    assert_eq!(report.failed(), 0, "report: {report:?}");
  }

  /// The other control: a callee whose RESULT is a function legitimately
  /// absorbs a third argument.
  #[test]
  fn test_a_surplus_argument_is_accepted_when_the_result_is_a_function() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def twof (a : I64) (b : I64) : I64 -> I64 := fn (z : I64) => a + b + z\n\
       def good : I64 := twof 1 2 3\n",
    );
    assert_eq!(report.failed(), 0, "report: {report:?}");
  }

  // -------------------------------------------------------------------
  // `Path` is a declared newtype over `String` (`std/src/path.mo`), not a
  // `String`. `++` is `Append.append`, a class method applied through the
  // ordinary application path, so the host rejects a `Path` operand. These
  // are the parity pins for `plans/implementations/
  // 2026-11-14-infix-concat-accepts-a-path.md`: the self-hosted checker
  // shipped this hole and compiled the docs-site binary into a segfault.
  // -------------------------------------------------------------------

  #[test]
  fn test_rejects_a_path_operand_of_string_concat() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::path {Path, Path.to_string}\n\
       def show_path (p : Path) : String := \"at \" ++ p\n",
    );
    assert_eq!(report.defs.len(), 1, "report: {report:?}");
    assert!(
      report.defs[0].result.is_err(),
      "expected the host to reject a Path operand, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_accepts_a_rendered_path_operand_of_string_concat() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::path {Path, Path.to_string}\n\
       def show_path (p : Path) : String := \"at \" ++ Path.to_string p\n",
    );
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_rejects_a_string_argument_to_a_path_parameter() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::path {Path, Path.to_string}\n\
       def take_path (dir : Path) : String := \"x\"\n\
       def probe_arg (p : Path) : String := take_path (Path.to_string p)\n",
    );
    assert_eq!(report.defs.len(), 2, "report: {report:?}");
    assert!(
      report.defs[1].result.is_err(),
      "expected the host to reject a String argument for a Path parameter, got {:?}",
      report.defs[1].result
    );
  }

  /// The same rule ACROSS a module boundary: `Path.normalize` takes a
  /// `Path`, so the rendered form cannot be passed back in. `motes/docgen`'s
  /// original incident was this shape through `Mote.manifest_at`; that
  /// module's closure drags in the workspace's `toml` mote, which the
  /// `check_module_source` harness cannot load, so `std::path` stands in for
  /// the cross-module callee.
  #[test]
  fn test_rejects_a_rendered_path_argument_to_a_cross_module_path_parameter() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::path {Path, Path.to_string, Path.normalize}\n\
       def probe_manifest (dir : Path) : Path := Path.normalize (Path.to_string dir)\n",
    );
    assert_eq!(report.defs.len(), 1, "report: {report:?}");
    assert!(
      report.defs[0].result.is_err(),
      "expected the host to reject a String argument to a Path parameter, got {:?}",
      report.defs[0].result
    );
  }

  /// The class-method argument rule must not fire where the declared
  /// parameter is still a class variable (`Monad.bind`'s `A -> M B`,
  /// `HAdd`'s two-parameter `+`), which every do-block relies on.
  #[test]
  fn test_accepts_class_method_arguments_at_a_class_variable() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def append_ok (s : String) : String := Append.append \"a\" s\n\
       def bind_ok {A B : Type} (m : IO A) (f : A -> IO B) : IO B := Monad.bind m f\n\
       def do_ok : IO I64 := do { let x <- IO.pure 1; return x }\n\
       def add_ok (a b : I64) : I64 := a + b\n",
    );
    assert_eq!(report.passed(), 4, "report: {report:?}");
  }

  #[test]
  fn test_accepts_a_path_argument_to_a_path_parameter() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "use std::path {Path}\n\
       def take_path (dir : Path) : String := \"x\"\n\
       def probe_arg (p : Path) : String := take_path p\n",
    );
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  #[test]
  fn test_harness_skips_non_def_decls() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "type Foo { bar }\ndef ok : I64 := 1\n");
    assert_eq!(report.skipped, vec!["type"]);
    assert_eq!(report.passed(), 1);
  }

  // -------------------------------------------------------------------
  // Dependent explicit Pi telescopes — `plans/implementations/
  // evaluator-recursion-and-eq-rec-followup.md`, Part 3 Fix A. Before
  // this fix, a LATER explicit param's declared type referencing an
  // EARLIER explicit param's name (e.g. `(a : A)` after `(A : Type)`)
  // failed with `type mismatch: <unknown> vs. <unknown>` at the DEF
  // site — root cause: `parser.rs`'s `def`-param-list desugaring built
  // each param's `Pi` via `pi_with_mult`, which always set
  // `arg_name: None`, so `lower_core.rs`'s `Term::Pi` lowering had no
  // name to push into scope for a later domain to reference via
  // `Bound` (unlike `Term::Forall`, which always carries a real name).
  // A SEPARATE, second fix was needed for the APPLICATION side: an
  // ordinary inductive's own bare name (`Bool`, `I64`) used as a VALUE
  // argument (not just a type annotation) had no `ctx` kind entry
  // (`core_check_module.rs`'s ordinary-inductive registration) and no
  // runtime `GlobalDef` (`lower_core_ir.rs`), plus `unify` needed a
  // narrow special case treating the "Type" keyword's `Free` reference
  // as interchangeable with a raw `Sort` literal (bare "Type" surface
  // syntax, unlike explicit "Sort N", resolves to `Free(atom)` via
  // ordinary name lookup, not directly to `CoreTerm::Sort`).
  // -------------------------------------------------------------------

  #[test]
  fn test_dependent_explicit_pi_telescope_definition_checks() {
    // A later explicit param's type referencing an earlier one, even
    // when the body never uses that later param at all (isolates the
    // signature-checking bug from any body-checking concern).
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def id_ty (A : Type) (a : A) : A := a\n");
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_dependent_explicit_pi_telescope_application_checks() {
    // Applying such a function to a concrete type VALUE (`I64`), not
    // just declaring it — exercises the application-side fix
    // (`core_check_module.rs`'s inductive kind registration,
    // `core_unify.rs`'s Sort-keyword special case) on top of the
    // definition-side one above.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def id_ty (A : Type) (a : A) : A := a\ndef applied : I64 := id_ty I64 5\n",
    );
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  /// A generic alias of a DEPENDENT inductive (`def Exists (A : Type) (P : A
  /// -> Prop) : Prop := Sigma A P`) used to fail with `type mismatch:
  /// <unknown> vs. A`: the inductive's kind Pi binders were anonymous, so the
  /// dependent `A` in `B : A -> Sort v` lowered to a hole. The kind's binders
  /// are named now (mirroring the def-param fix above), and a bare symbolic
  /// result sort approximates to the bottom universe, so the alias checks.
  #[test]
  fn test_generic_dependent_inductive_alias_checks() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "type DSigma (A : Sort 1) (B : A -> Sort 1) : Sort w {\n  dpair (fst : A) (snd : B fst)\n}\n\
       def DExists (A : Type) (P : A -> Prop) : Prop := DSigma A P\n",
    );
    assert_eq!(report.defs.len(), 1, "report: {report:?}");
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_dependent_explicit_pi_telescope_over_gadt_index_checks() {
    // The harder case from the same investigation: a `Vec (len : Nat) A`
    // GADT-indexed argument, where the dependency is carried through an
    // inductive's own declared index rather than a bare type variable.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def dep (n : Nat) (v : Vec n I64) : I64 := 0\n\
       def applied : I64 := dep Nat.zero Vec.nil\n",
    );
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  #[test]
  fn test_match_on_gadt_refines_field_type_to_constructors_own_index() {
    // `plans/implementations/evaluator-recursion-and-eq-rec-followup.md`,
    // Part 3 Fix B: `match_case_field_types`'s previous naive approach
    // (zip the constructor's own `param_atoms` positionally against the
    // scrutinee's own top-level type args) gave `Vec.cons`'s `tail`
    // field the WRONG refined type — silently leaving it at the
    // scrutinee's own (unrefined) length index (`Nat.succ Nat.zero`)
    // instead of the correct, one-shorter index (`Nat.zero`). Only
    // surfaces as a real type error once something actually needs the
    // PRECISE refined type (an ordinary re-match on `tail` tolerates
    // either, since matching a Vec doesn't require an exact length) —
    // this passes `tail` to a function whose param type is EXACTLY
    // `Vec Nat.zero I64`, which only type-checks if the refinement was
    // done correctly. Confirmed to fail (`type mismatch: (Nat.succ
    // Nat.zero) vs. Nat.zero`) on the pre-fix code via a partial git
    // stash revert.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def needs_empty_vec (v : Vec Nat.zero I64) : I64 := 0\n\
       def test_precise (v : Vec (Nat.succ Nat.zero) I64) : I64 :=\n  \
       match v { Vec.cons h t => needs_empty_vec t, Vec.nil => 0 }\n",
    );
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  #[test]
  fn test_harness_supports_recursive_def() {
    // A def whose body calls itself (matches the shape of most real
    // recursive functions, e.g. std/list.mo's List.any) must resolve the
    // self-reference to the SAME atom the def is registered under.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def loop : I64 := loop\n");
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  // -------------------------------------------------------------------
  // Phase 0 of `plans/implementations/named-field-construction.md`:
  // regression pins for the new `StructFields.ctor_owner`/`field_names`/
  // `def_params` registration tables, before Phase 1/2's named-call
  // resolution comes to depend on them.
  // -------------------------------------------------------------------

  #[test]
  fn test_register_type_decls_populates_ctor_owner_and_field_names() {
    let env = ModuleCheckEnv::new();
    let source = "type Shape {\n  circle (radius : F64),\n  rectangle (width : F64) (height : F64)\n}\ndef make_r (w : F64) (h : F64) : Shape := rectangle w h\n";
    let parsed = parse_file(source).expect("parse");
    let elaborated = elaborate_decls(parsed.decls, &env.loaded);
    let synthetic_path = ModulePath::top("__test_named_call_registration__");
    let expanded = expand_macros(elaborated, &env.loaded, &synthetic_path).expect("macro expand");

    let mut ctx = env.ctx.clone();
    let mut known_globals = env.known_globals.clone();
    let mut structs = env.structs.clone();
    let mut atoms = env.atoms.clone();
    let config = LowerConfig {
      infix: env.infix.clone(),
      ..Default::default()
    };

    register_type_decls(
      &mut ctx,
      &mut known_globals,
      &mut structs,
      &expanded,
      &config,
      &mut atoms,
    );

    // Find `Shape`'s own atom and `rectangle`'s constructor directly from
    // the parsed decl, rather than reconstructing a `ModulePath` by hand —
    // keeps this test honest about what registration actually produced.
    let mut shape_atom = None;
    let mut rectangle_atom = None;
    let mut rectangle_short_name = None;
    for decl in &expanded {
      if let Decl::Type(ind) = &**decl {
        shape_atom = Some(atoms.intern(GlobalRef::Local(ind.name().clone())));
        for ctor in ind.constructors() {
          if ctor.name().last().as_str() == "rectangle" {
            rectangle_atom = Some(atoms.intern(GlobalRef::Local(ctor.name().clone())));
            rectangle_short_name = Some(ctor.name().last().clone());
          }
        }
      }
    }
    let shape_atom = shape_atom.expect("Shape registered");
    let rectangle_atom = rectangle_atom.expect("rectangle constructor found");
    let rectangle_short_name = rectangle_short_name.expect("rectangle constructor found");

    assert_eq!(
      structs.ctor_owner.get(&rectangle_atom),
      Some(&(shape_atom, rectangle_short_name.clone())),
      "rectangle's own atom should map back to (Shape, rectangle)"
    );
    let info = structs
      .constructors
      .get(&(shape_atom, rectangle_short_name))
      .expect("rectangle registered under (Shape, rectangle)");
    assert_eq!(
      info.field_names,
      vec![
        Identifier::new("width".to_string()),
        Identifier::new("height".to_string())
      ],
      "field_names should carry rectangle's declared param names in order"
    );
    assert_eq!(info.fields.len(), 2, "positional field types unaffected");

    // A multi-constructor `type`'s constructors have no default mechanism
    // (see this plan's Current State) — `Shape`'s own atom should NOT be
    // registered in `structs.structs` (that table is single-constructor-
    // struct only), confirming `circle`/`rectangle` really do have no
    // reachable `Inductive.defaults` a named call could fall back on.
    assert!(
      !structs.structs.contains_key(&shape_atom),
      "a multi-constructor `type` must not be registered as a struct"
    );

    // def_params: `make_r`'s two params, in order, neither with a default
    // (ordinary `def_param` parsing has no `:=` support yet — Phase 3).
    for decl in &expanded {
      if let Decl::Def(def) = &**decl {
        let atom = atoms.intern(GlobalRef::Local(def.name.clone()));
        register_def_params(&mut structs, atom, &def.term, &config, &mut atoms);
      }
    }
    let make_r_atom = atoms.intern(GlobalRef::Local(NamePath::top("make_r")));
    let params = structs
      .def_params
      .get(&make_r_atom)
      .expect("make_r's params registered");
    assert_eq!(
      params
        .iter()
        .map(|(name, _)| name.clone())
        .collect::<Vec<_>>(),
      vec![
        Identifier::new("w".to_string()),
        Identifier::new("h".to_string())
      ]
    );
    assert!(
      params.iter().all(|(_, default)| default.is_none()),
      "no def param has a default mechanism before Phase 3"
    );
  }

  // -------------------------------------------------------------------
  // Phase 1 of `plans/implementations/named-field-construction.md`:
  // constructor-target named calls (`NAME { field := value, ... }`).
  // -------------------------------------------------------------------

  const SHAPE_SOURCE: &str =
    "type Shape {\n  circle (radius : F64),\n  rectangle (width : F64) (height : F64)\n}\n";

  /// A bare constructor in an ORDINARY (non-pattern) position. This is the
  /// shape `motes/lean` uses throughout (`match o { ord_lt => ord_gt }`)
  /// and which used to be `unbound variable` here: the host stores a
  /// constructor only under its dotted name, so the bare spelling had no
  /// atom. The self-hosted compiler accepts it (its scope binds the bare
  /// name in the declaring module), so the host must too -- CI checks the
  /// corpus with both.
  #[test]
  fn test_bare_constructor_in_expression_position() {
    let env = ModuleCheckEnv::new();
    let source = "type Ord3 { ord_lt, ord_gt }\n\
                  def flip (o : Ord3) : Ord3 := match o { ord_lt => ord_gt, ord_gt => ord_lt }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  /// The dotted spelling keeps working, so the fix ADDS a spelling rather
  /// than replacing one.
  #[test]
  fn test_dotted_constructor_in_expression_position_still_works() {
    let env = ModuleCheckEnv::new();
    let source = "type Ord3 { ord_lt, ord_gt }\n\
                  def mk : Ord3 := Ord3.ord_gt\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  /// The fix must not become a blanket acceptance: a name that is not a
  /// constructor of any inductive in scope is still a failure. Without this
  /// the "make the error go away" version of the change (accept any bare
  /// name) would pass the two tests above.
  #[test]
  fn test_unknown_bare_name_is_still_rejected() {
    let env = ModuleCheckEnv::new();
    let source = "type Ord3 { ord_lt, ord_gt }\n\
                  def bad : Ord3 := ord_nonexistent\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_err(),
      "an unknown bare name must still be rejected, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_named_call_single_field_constructor() {
    let env = ModuleCheckEnv::new();
    // Same-file constructor references need their type-qualified path
    // (`Shape.circle`) -- confirmed against the real CLI (`monad-rs run`)
    // that an unqualified `circle` is an `unbound variable` error even for
    // an ORDINARY positional call, so this is unrelated to named-call
    // resolution itself; matches how `Point.mk`/`Outer.mk` are addressed
    // in this same test module's other named-call tests.
    let source = format!("{SHAPE_SOURCE}def c : Shape := Shape.circle {{ radius := 2.0 }}\n");
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_named_call_multi_field_constructor_reordered() {
    let env = ModuleCheckEnv::new();
    // Braces list `height` before `width` -- the opposite of `rectangle`'s
    // own declared order (`width`, then `height`) -- order-independence
    // is the whole point of this feature.
    let source =
      format!("{SHAPE_SOURCE}def r : Shape := Shape.rectangle {{ height := 3.0, width := 4.0 }}\n");
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_named_call_struct_own_mk_addressed_by_name() {
    let env = ModuleCheckEnv::new();
    let source =
      "struct Point { x : I64, y : I64 }\ndef p : Point := Point.mk { y := 2, x := 1 }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_named_call_unknown_field_is_an_error() {
    let env = ModuleCheckEnv::new();
    let source = format!("{SHAPE_SOURCE}def bad : Shape := Shape.circle {{ radis := 2.0 }}\n");
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("NamedCallUnknownField"),
      "a typo'd field name must be rejected by the NEW named-call check \
       specifically (not e.g. a stray unbound-variable error), got {debug}"
    );
  }

  #[test]
  fn test_named_call_missing_field_no_default_is_an_error() {
    let env = ModuleCheckEnv::new();
    // `rectangle` is an ordinary multi-constructor `type`'s own
    // constructor -- no default mechanism exists for it at all (only a
    // single-constructor `struct`'s `mk` has `Inductive.defaults`) --
    // omitting `height` must always be an error, never silently filled.
    let source = format!("{SHAPE_SOURCE}def bad : Shape := Shape.rectangle {{ width := 4.0 }}\n");
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("NamedCallMissingField"),
      "a required field with no default must be rejected by the NEW \
       named-call check specifically, got {debug}"
    );
  }

  #[test]
  fn test_named_call_missing_field_with_struct_default_is_filled() {
    let env = ModuleCheckEnv::new();
    let source = "struct Point { x : I64, y : I64 := 0 }\ndef p : Point := Point.mk { x := 1 }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "a missing field with a struct default should be filled in, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_struct_literal_unknown_field_is_an_error() {
    let env = ModuleCheckEnv::new();
    // The LITERAL spelling, not the named-call one: the walk used to visit
    // only the struct's own declared names, so a written name matching none
    // of them was silently dropped (`implementations/2026-10-05-unknown-
    // struct-field-name-silently-dropped.md`).
    let source =
      "struct Point { x : I64, y : I64 }\ndef p : Point := { x := 1, y := 2, nosuch := 3 }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("NamedCallUnknownField"),
      "an unknown field in a struct LITERAL must be rejected, got {debug}"
    );
  }

  #[test]
  fn test_struct_literal_missing_required_field_is_an_error() {
    let env = ModuleCheckEnv::new();
    let source = "struct Point { x : I64, y : I64 }\ndef p : Point := { x := 1 }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("NamedCallMissingField"),
      "a struct literal missing a non-defaulted field must be rejected, got {debug}"
    );
  }

  #[test]
  fn test_struct_literal_omitted_defaulted_field_is_accepted() {
    let env = ModuleCheckEnv::new();
    let source = "struct Box2 { w : I64, h : I64 := 7 }\ndef b : Box2 := { w := 1 }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "an omitted field with a `:=` default must be filled, not rejected: {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_struct_update_unknown_field_is_an_error() {
    let env = ModuleCheckEnv::new();
    let source = "struct Point { x : I64, y : I64 }\n\
                  def base : Point := { x := 1, y := 2 }\n\
                  def bad (p : Point) : Point := { p with nosuch := 3 }\n";
    let report = check_module_source(&env, source);
    let last = report.defs.last().expect("three defs are checked");
    let debug = format!("{:?}", last.result);
    assert!(
      debug.contains("NamedCallUnknownField"),
      "an unknown field in a struct UPDATE must be rejected, got {debug}"
    );
  }

  #[test]
  fn test_named_call_nested_unannotated_struct_literal_field_value() {
    // Regression pin for `check_named_call_fields` checking each present
    // field's value against its OWN declared type (rather than handing
    // the assembled term to `infer`'s `Con` arm, which only unifies
    // already-inferred types and cannot infer a bare, unannotated nested
    // struct literal at all -- see this plan's Current State).
    let env = ModuleCheckEnv::new();
    let source = "struct Inner { n : I64 }\nstruct Outer { inner : Inner }\ndef o : Outer := Outer.mk { inner := { n := 1 } }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_named_call_does_not_change_existing_single_struct_argument_calls() {
    // Zero-behavior-change regression pin (Rules step 1): a function
    // taking exactly one struct-typed argument, called with an ordinary
    // (non-annotated) struct literal, must still resolve via the SAME
    // pre-existing single-argument interpretation -- not accidentally
    // reinterpreted as a named call against `consume`'s own params.
    let env = ModuleCheckEnv::new();
    let source = "struct Point { x : I64, y : I64 }\ndef consume (p : Point) : I64 := 1\ndef r : I64 := consume { x := 1, y := 2 }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 2);
    assert!(
      report.defs.iter().all(|d| d.result.is_ok()),
      "expected both defs to pass, got {:?}",
      report.defs
    );
  }

  // -------------------------------------------------------------------
  // Phase 2 of `plans/implementations/struct-field-destructuring.md`:
  // type-checker elaboration for match-case field patterns. Runtime
  // correctness (binder ORDER actually landing on the right values, not
  // just type-checking) is covered separately by
  // `core/tests/field_pattern_integration_test.rs`, which runs the full
  // check -> lower -> evaluate pipeline -- these tests only exercise
  // `check_module_source`, same scope as this file's other type-check
  // unit tests.
  // -------------------------------------------------------------------

  const FP_SHAPE_SOURCE: &str =
    "type Shape {\n  circle (radius : F64),\n  rectangle (width : F64) (height : F64)\n}\n";

  #[test]
  fn test_field_pattern_bare_struct_destructure_all() {
    let env = ModuleCheckEnv::new();
    let source = "struct Point { x : I64, y : I64 }\ndef sum (p : Point) : I64 := match p { { x, y } => x + y }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_field_pattern_bare_rename_and_rest() {
    let env = ModuleCheckEnv::new();
    let source = "struct Rect { width : I64, height : I64 }\ndef left (r : Rect) : I64 := match r { { width := w, .. } => w }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_field_pattern_named_multi_constructor() {
    let env = ModuleCheckEnv::new();
    let source = format!(
      "{FP_SHAPE_SOURCE}def area (s : Shape) : F64 := match s {{ circle {{ radius }} => radius, rectangle {{ width, height }} => width }}\n"
    );
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_field_pattern_bare_form_on_multi_constructor_is_an_error() {
    let env = ModuleCheckEnv::new();
    // Bare `{ .. }` requires exactly one constructor -- `Shape` has two.
    let source = format!(
      "{FP_SHAPE_SOURCE}def bad (s : Shape) : F64 := match s {{ {{ radius }} => radius }}\n"
    );
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("FieldPatternAmbiguousConstructor"),
      "a bare pattern against a multi-constructor type must be rejected \
       by the NEW field-pattern check specifically, got {debug}"
    );
  }

  #[test]
  fn test_field_pattern_unknown_field_is_an_error() {
    let env = ModuleCheckEnv::new();
    let source =
      "struct Point { x : I64, y : I64 }\ndef bad (p : Point) : I64 := match p { { x, z } => x }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("FieldPatternUnknownField"),
      "a typo'd field name must be rejected by the NEW field-pattern \
       check specifically, got {debug}"
    );
  }

  // ---------------------------------------------------------------
  // Dependent constructor telescopes: a constructor's parameter list
  // binds, so a later field's type may mention an earlier field.
  // `constructor_parser` used to build the chain with `pi_typs`, whose
  // binders are anonymous, which left the mention DANGLING --
  // `elaborate_inductive` then silently generalized it into a bogus
  // `forall (t : Sort 1)` unrelated to the field, and the checker
  // solved that fresh implicit from whatever was passed. The result
  // was unsound, not merely imprecise.
  // ---------------------------------------------------------------

  #[test]
  fn test_dependent_constructor_field_accepts_well_typed_value() {
    let env = ModuleCheckEnv::new();
    let source = "type Two { t0, t1 }\n\
                  type Dep { mk (t : Type) (v : t) }\n\
                  def d : Dep := Dep.mk Two Two.t0\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_dependent_constructor_field_rejects_ill_typed_value() {
    // `v` is declared `t`, and `t` is given as `Two`, so an `Other`
    // must be rejected. Before constructor binders were named this was
    // ACCEPTED: `t` had become a free implicit the checker cheerfully
    // solved to `Other`.
    let env = ModuleCheckEnv::new();
    let source = "type Two { t0, t1 }\n\
                  type Other { o0 }\n\
                  type Dep { mk (t : Type) (v : t) }\n\
                  def d : Dep := Dep.mk Two Other.o0\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_err(),
      "an ill-typed dependent field must be rejected, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_dependent_match_arm_binds_later_field_at_earlier_binder() {
    // The arm must bind `v : t`, where `t` is the arm's OWN binder.
    // Field binders used to be opened with a throwaway atom that was
    // never recorded, so `v` got a type nothing could name -- and even
    // this correct rebuild failed with `<unknown> vs. <unknown>`.
    let env = ModuleCheckEnv::new();
    let source = "type Dep { mk (t : Type) (v : t) }\n\
                  def rebuild (d : Dep) : Dep := match d { Dep.mk t v => Dep.mk t v }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_dependent_match_arm_still_rejects_wrong_use_of_field() {
    // `v : t`, not `Two` -- returning it as a `Two` stays an error.
    let env = ModuleCheckEnv::new();
    let source = "type Two { t0, t1 }\n\
                  type Dep { mk (t : Type) (v : t) }\n\
                  def bad (d : Dep) : Two := match d { Dep.mk t v => v }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_err(),
      "got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_match_refines_expected_type_through_projection() {
    // `b : B a`, while the declared result type mentions the scrutinee
    // (`B (sfirst p)`). The arm refines `p := Sigma.dpair a b`, and the
    // narrow beta/delta/iota normalizer unfolds `sfirst`'s body and
    // iota-reduces it to `a`, so `B a` is the expected type. Before this,
    // the host checked the body against `B (sfirst p)` and rejected it.
    // The projection is declared in the SAME module on purpose:
    // `MetaContext::def_bodies` is per-module (see its field doc comment).
    let env = ModuleCheckEnv::new();
    let source = "def sfirst {A : Type} {B : A -> Type} (p : Sigma A B) : A := \
                    match p { Sigma.dpair a _ => a }\n\
                  def second {A : Type} {B : A -> Type} (p : Sigma A B) : B (sfirst p) := \
                    match p { Sigma.dpair a b => b }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  #[test]
  fn test_match_refinement_still_rejects_wrong_arm_value() {
    // The refinement must not turn the arm into "anything goes": `a` has
    // type `A`, not the refined `B a`.
    let env = ModuleCheckEnv::new();
    let source = "def sfirst {A : Type} {B : A -> Type} (p : Sigma A B) : A := \
                    match p { Sigma.dpair a _ => a }\n\
                  def second {A : Type} {B : A -> Type} (p : Sigma A B) : B (sfirst p) := \
                    match p { Sigma.dpair a b => a }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 2);
    assert!(
      report.defs[1].result.is_err(),
      "got {:?}",
      report.defs[1].result
    );
  }

  #[test]
  fn test_proof_def_body_is_accepted_unchecked_by_host() {
    // The Rust host is an acceptance gate for proof declarations, not their
    // verifier (AGENTS.md "Compiler roles"). An ill-typed body under
    // `#[proof]` is the self-hosted compiler's problem.
    let env = ModuleCheckEnv::new();
    let source = "#[proof] def bogus_but_proof : Bool := 1\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_unmarked_def_body_is_still_checked() {
    let env = ModuleCheckEnv::new();
    let source = "def bogus : Bool := 1\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_err(),
      "a non-proof def must stay checked, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_field_pattern_duplicate_field_is_an_error() {
    let env = ModuleCheckEnv::new();
    let source =
      "struct Point { x : I64, y : I64 }\ndef bad (p : Point) : I64 := match p { { x, x } => x }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("FieldPatternDuplicateField"),
      "a field listed twice must be rejected, got {debug}"
    );
  }

  #[test]
  fn test_field_pattern_missing_field_without_rest_is_an_error() {
    let env = ModuleCheckEnv::new();
    // `y` is neither listed nor discarded via `..`.
    let source =
      "struct Point { x : I64, y : I64 }\ndef bad (p : Point) : I64 := match p { { x } => x }\n";
    let report = check_module_source(&env, source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("FieldPatternMissingFields"),
      "an uncovered field without `..` must be rejected, got {debug}"
    );
  }

  #[test]
  fn test_field_pattern_on_anonymous_param_constructor_is_an_error() {
    let env = ModuleCheckEnv::new();
    // `write`'s sole param is anonymous (tuple-like) -- `{ .. }` isn't
    // legal against it at all; use the positional pattern instead.
    let source = "type Cmd {\n  write (String)\n}\ndef bad (c : Cmd) : String := match c { write { .. } => \"\" }\n";
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("FieldPatternConstructorNotAllNamed"),
      "a field pattern against a constructor with an anonymous param must \
       be rejected, got {debug}"
    );
  }

  #[test]
  fn test_field_pattern_unknown_constructor_is_an_error() {
    let env = ModuleCheckEnv::new();
    let source = format!(
      "{FP_SHAPE_SOURCE}def bad (s : Shape) : F64 := match s {{ triangle {{ radius }} => radius, rectangle {{ width, height }} => width, circle {{ radius }} => radius }}\n"
    );
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 1);
    let debug = format!("{:?}", report.defs[0].result);
    assert!(
      debug.contains("FieldPatternUnknownConstructor"),
      "a named field pattern against a nonexistent constructor must be \
       rejected, got {debug}"
    );
  }

  // -------------------------------------------------------------------
  // Phase 2 of `plans/implementations/named-field-construction.md`:
  // def-function-target named calls.
  // -------------------------------------------------------------------

  const CONSFUN_SOURCE: &str = "struct StructType { structfield : I64 }\ndef consfun (arg : StructType) (arg1 : I64) (arg2 : String) : I64 := 1\n";

  #[test]
  fn test_named_call_def_target_goal_example() {
    // The Goal example from the design doc itself: three params, given
    // out of order, one of them (`arg`) a nested, EXPLICITLY annotated
    // struct literal.
    let env = ModuleCheckEnv::new();
    let source = format!(
      "{CONSFUN_SOURCE}def r : I64 := consfun {{ arg2 := \"a\", arg1 := 123, arg := {{ structfield := 7 : StructType }} }}\n"
    );
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 2);
    assert!(
      report.defs.iter().all(|d| d.result.is_ok()),
      "expected both defs to pass, got {:?}",
      report.defs
    );
  }

  #[test]
  fn test_named_call_def_target_unannotated_nested_struct_literal() {
    let env = ModuleCheckEnv::new();
    let source = format!(
      "{CONSFUN_SOURCE}def r : I64 := consfun {{ arg2 := \"a\", arg1 := 123, arg := {{ structfield := 7 }} }}\n"
    );
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 2);
    assert!(
      report.defs.iter().all(|d| d.result.is_ok()),
      "expected both defs to pass, got {:?}",
      report.defs
    );
  }

  #[test]
  fn test_named_call_def_target_missing_field_no_default_is_an_error() {
    // No default mechanism exists for ordinary `def` params before
    // Phase 3 -- every field is always required.
    let env = ModuleCheckEnv::new();
    let source = format!(
      "{CONSFUN_SOURCE}def r : I64 := consfun {{ arg2 := \"a\", arg := {{ structfield := 7 : StructType }} }}\n"
    );
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 2);
    let debug = format!("{:?}", report.defs[1].result);
    assert!(
      debug.contains("NamedCallMissingField"),
      "a required def param with no value must be rejected by the NEW \
       named-call check specifically, got {debug}"
    );
  }

  #[test]
  fn test_named_call_def_target_unknown_field_is_an_error() {
    let env = ModuleCheckEnv::new();
    let source = format!(
      "{CONSFUN_SOURCE}def r : I64 := consfun {{ arg2 := \"a\", arg1 := 123, arg9 := {{ structfield := 7 : StructType }} }}\n"
    );
    let report = check_module_source(&env, &source);
    assert_eq!(report.defs.len(), 2);
    let debug = format!("{:?}", report.defs[1].result);
    assert!(
      debug.contains("NamedCallUnknownField"),
      "a typo'd def-param field name must be rejected by the NEW \
       named-call check specifically, got {debug}"
    );
  }

  #[test]
  fn test_harness_resolves_prelude_constructors_by_qualified_path() {
    // `Bool.true`/`Bool.false` are ordinary constructors from
    // default_modules()'s prelude — resolve via the real ground truth
    // (ModuleCheckEnv, built from default_modules()'s loaded modules),
    // not a hardcoded name list.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def t : Bool := Bool.true\n");
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_harness_resolves_prelude_constructors_unqualified_via_open() {
    // Bare `true` relies on prelude.mo's own internal `open Bool` — the
    // real `GlobalScope` always chains prelude's opens into every
    // module's resolution, so this file (which itself declares no
    // `open`) still sees `true` as `Bool.true` via
    // `compute_unqualified_aliases`'s prelude-opens handling.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def t : Bool := true\n");
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_harness_resolves_via_own_open_decl() {
    // The file's OWN `open` (not just prelude's ambient ones) must also
    // widen what a bare name can resolve to — `Nat.zero`/`Nat.succ`
    // opened here, referenced unqualified.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "open Nat\ndef z : Nat := zero\ndef one : Nat := succ zero\n",
    );
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  #[test]
  fn test_harness_open_aliases_an_otherwise_unresolved_type() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "pub type Ns.T { ns_t }\nopen Ns {T}\ndef f (x : T) : T := x\n",
    );
    assert_eq!(report.failed(), 0, "report: {report:?}");
  }

  #[test]
  fn test_harness_open_type_alias_does_not_shadow_a_bare_type() {
    let env = ModuleCheckEnv::new();
    // If the open stole `T`, the match's `t_bare` would not be a constructor
    // of `Ns.T`.
    let report = check_module_source(
      &env,
      "pub type T { t_bare }\npub type Ns.T { ns_t }\nopen Ns {T}\ndef f (x : T) : I64 := match x { t_bare => 1 }\n",
    );
    assert_eq!(report.failed(), 0, "report: {report:?}");
  }

  #[test]
  fn test_harness_with_block_opens_its_sibling_names() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "with Ns { def a : I64 := 1\ndef b : I64 := a }\n");
    assert_eq!(report.passed(), 2, "report: {report:?}");
    assert_eq!(report.failed(), 0, "report: {report:?}");
  }

  #[test]
  fn test_harness_with_block_open_does_not_leak_past_the_brace() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "with Ns { def a : I64 := 1 }\ndef c : I64 := a\n");
    assert_eq!(report.passed(), 1, "report: {report:?}");
    assert_eq!(report.failed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_harness_with_block_binder_shadows_a_sibling() {
    let env = ModuleCheckEnv::new();
    // If the block alias won over the binder, `a` here would be Bool.
    let report = check_module_source(
      &env,
      "with Ns { def a : Bool := true\ndef b (a : I64) : I64 := a }\n",
    );
    assert_eq!(report.passed(), 2, "report: {report:?}");
    assert_eq!(report.failed(), 0, "report: {report:?}");
  }

  #[test]
  fn test_harness_nested_with_block_resolves_its_own_sibling() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "with A { with B { def c : I64 := 1\ndef d : I64 := c } }\n",
    );
    // The innermost block opens its own names (A.B.c). An OUTER block's
    // names inside a nested block are not opened by the host's per-decl
    // scoped-open model (no corpus case nests blocks).
    assert_eq!(report.failed(), 0, "report: {report:?}");
  }

  #[test]
  fn test_harness_scoped_open_applies_only_to_its_own_decl() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "open Nat in def z : Nat := zero\n");
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_harness_scoped_open_does_not_leak_to_sibling_defs() {
    // `zero`/`succ` are only reachable inside the scoped-open'd `z` — the
    // sibling `bad` def (outside the scope) must NOT see them unqualified.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "open Nat in def z : Nat := zero\ndef bad : Nat := succ zero\n",
    );
    assert_eq!(report.passed(), 1, "report: {report:?}");
    assert_eq!(report.failed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_harness_scoped_open_with_filter() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "open Nat {zero} in def z : Nat := zero\n");
    assert_eq!(report.passed(), 1, "report: {report:?}");
  }

  #[test]
  fn test_harness_resolves_class_method_by_qualified_path() {
    // `BEq.beq` is a class method (from `class BEq A { def beq : A -> A
    // -> Bool }` in init/prelude.mo), not an ordinary def or constructor
    // — must resolve via register_inductive's class-method handling.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(&env, "def eq_two : Bool := BEq.beq 1 2\n");
    assert_eq!(report.defs.len(), 1);
    assert!(
      report.defs[0].result.is_ok(),
      "expected pass, got {:?}",
      report.defs[0].result
    );
  }

  #[test]
  fn test_harness_class_method_instantiates_independently_per_call() {
    // Two calls to the same class method at different concrete types
    // (I64 vs String) must resolve independently — the actual bug class
    // this whole redesign targets, now exercised through a real
    // typeclass method reference rather than an ordinary generic def.
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def a : Bool := BEq.beq 1 2\ndef b : Bool := BEq.beq \"x\" \"y\"\n",
    );
    assert_eq!(report.passed(), 2, "report: {report:?}");
  }

  // -------------------------------------------------------------------
  // Real files. These are a MEASUREMENT, not a pass/fail gate — per the
  // module doc, some failure here is still expected (native-op
  // signatures, cross-module `use` beyond default_modules()'s fixed set)
  // and the point is to see and record exactly where real coverage
  // currently stands.
  // -------------------------------------------------------------------

  #[test]
  fn test_real_file_std_process() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../std/src/process.mo");
    let report = check_module_source(&env, source);
    print_report("std/src/process.mo", &report);
  }

  #[test]
  fn test_real_file_init_id() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../init/src/id.mo");
    let report = check_module_source(&env, source);
    print_report("init/src/id.mo", &report);
  }

  #[test]
  fn test_real_file_init_io() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../init/src/io.mo");
    let report = check_module_source(&env, source);
    print_report("init/src/io.mo", &report);
  }

  #[test]
  fn test_real_file_init_prelude() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../init/src/prelude.mo");
    let report = check_module_source(&env, source);
    print_report("init/src/prelude.mo", &report);
  }

  #[test]
  fn test_real_file_std_list() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../std/src/list.mo");
    let report = check_module_source(&env, source);
    print_report("std/src/list.mo", &report);
  }

  // -------------------------------------------------------------------
  // Expanding real-file coverage further (no known gap left to chase —
  // see if a wider sample of std/ finds the next one).
  // -------------------------------------------------------------------

  #[test]
  fn test_real_file_std_base() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../std/src/base.mo");
    let report = check_module_source(&env, source);
    print_report("std/src/base.mo", &report);
  }

  #[test]
  fn test_real_file_std_show() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../std/src/show.mo");
    let report = check_module_source(&env, source);
    print_report("std/src/show.mo", &report);
  }

  #[test]
  fn test_real_file_std_map() {
    // The file at the center of this whole session's original
    // BTreeMap.with_node regression, fixed in the OLD checker via a
    // narrow concreteness guard — a meaningful real test of whether the
    // new checker handles the same recursive-generic-function shape
    // correctly without needing that patch at all.
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../std/src/map.mo");
    let report = check_module_source(&env, source);
    print_report("std/src/map.mo", &report);
  }

  #[test]
  fn test_real_file_std_test() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../std/src/test.mo");
    let report = check_module_source(&env, source);
    print_report("std/src/test.mo", &report);
  }

  #[test]
  fn test_real_file_std_list_tests1() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../std/src/list_tests1.mo");
    let report = check_module_source(&env, source);
    print_report("std/src/list_tests1.mo", &report);
  }

  #[test]
  fn test_real_file_examples_hello() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/hello.mo");
    let report = check_module_source(&env, source);
    print_report("examples/hello.mo", &report);
  }

  #[test]
  fn test_real_file_examples_factorial() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/factorial.mo");
    let report = check_module_source(&env, source);
    print_report("examples/factorial.mo", &report);
  }

  #[test]
  fn test_real_file_examples_do_block() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/do_block.mo");
    let report = check_module_source(&env, source);
    print_report("examples/do_block.mo", &report);
  }

  #[test]
  fn test_real_file_examples_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/tests.mo");
    let report = check_module_source(&env, source);
    print_report("examples/tests.mo", &report);
  }

  #[test]
  fn test_real_file_examples_indexed_monads() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/indexed_monads.mo");
    let report = check_module_source(&env, source);
    print_report("examples/indexed_monads.mo", &report);
  }

  #[test]
  fn test_real_file_examples_pattern_matching() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/pattern_matching.mo");
    let report = check_module_source(&env, source);
    print_report("examples/pattern_matching.mo", &report);
  }

  #[test]
  fn test_real_file_examples_iteration() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/iteration.mo");
    let report = check_module_source(&env, source);
    print_report("examples/iteration.mo", &report);
  }

  #[test]
  fn test_real_file_examples_iteration_advanced() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/iteration_advanced.mo");
    let report = check_module_source(&env, source);
    print_report("examples/iteration_advanced.mo", &report);
  }

  #[test]
  fn test_real_file_examples_structs() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/structs.mo");
    let report = check_module_source(&env, source);
    print_report("examples/structs.mo", &report);
  }

  #[test]
  fn test_real_file_examples_optics() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../examples/optics.mo");
    let report = check_module_source(&env, source);
    print_report("examples/optics.mo", &report);
  }

  #[test]
  fn test_real_file_lang_types() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/types.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/types.mo", &report);
  }

  #[test]
  fn test_real_file_lang_elaborate() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/elaborate.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/elaborate.mo", &report);
  }

  #[test]
  fn test_real_file_lang_pretty() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/pretty.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/pretty.mo", &report);
  }

  #[test]
  fn test_real_file_lang_scope() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/scope.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/scope.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser.mo", &report);
  }

  #[test]
  fn test_real_file_lang_module() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/module.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/module.mo", &report);
  }

  #[test]
  fn test_real_file_lang_main() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../cli/src/main.mo");
    let report = check_module_source(&env, source);
    print_report("cli/src/main.mo", &report);
  }

  #[test]
  fn test_real_file_lang_codegen_emit() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../codegen/src/emit.mo");
    let report = check_module_source(&env, source);
    print_report("codegen/src/emit.mo", &report);
  }

  #[test]
  fn test_real_file_lang_codegen_ir() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../llvm/src/ir.mo");
    let report = check_module_source(&env, source);
    print_report("llvm/src/ir.mo", &report);
  }

  #[test]
  fn test_real_file_lang_codegen_link() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../codegen/src/link.mo");
    let report = check_module_source(&env, source);
    print_report("codegen/src/link.mo", &report);
  }

  #[test]
  fn test_real_file_lang_codegen_test_compile_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../codegen/src/test/compile_tests.mo");
    let report = check_module_source(&env, source);
    print_report("codegen/src/test/compile_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_codegen_test_e2e_typecheck_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../codegen/src/test/e2e_typecheck_tests.mo");
    let report = check_module_source(&env, source);
    print_report("codegen/src/test/e2e_typecheck_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_codegen_test_ir_emission_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../codegen/src/test/ir_emission_tests.mo");
    let report = check_module_source(&env, source);
    print_report("codegen/src/test/ir_emission_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_codegen_test_test_e2e() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../codegen/src/test/test_e2e.mo");
    let report = check_module_source(&env, source);
    print_report("codegen/src/test/test_e2e.mo", &report);
  }

  #[test]
  fn test_real_file_lang_codegen_test_test_link_e2e() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../codegen/src/test/test_link_e2e.mo");
    let report = check_module_source(&env, source);
    print_report("codegen/src/test/test_link_e2e.mo", &report);
  }

  #[test]
  fn test_real_file_motes_parsec_char_preds() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../motes/parsec/src/char_preds.mo");
    let report = check_module_source(&env, source);
    print_report("motes/parsec/src/char_preds.mo", &report);
  }

  #[test]
  fn test_real_file_motes_parsec_combinators() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../motes/parsec/src/combinators.mo");
    let report = check_module_source(&env, source);
    print_report("motes/parsec/src/combinators.mo", &report);
  }

  #[test]
  fn test_real_file_motes_parsec_core() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../motes/parsec/src/core.mo");
    let report = check_module_source(&env, source);
    print_report("motes/parsec/src/core.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser_keywords() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser/keywords.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser/keywords.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser_numeric_literal() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser/numeric_literal.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser/numeric_literal.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser_op_table() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser/op_table.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser/op_table.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser_identifier() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser/identifier.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser/identifier.mo", &report);
  }

  #[test]
  fn test_real_file_motes_parsec_number() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../motes/parsec/src/number.mo");
    let report = check_module_source(&env, source);
    print_report("motes/parsec/src/number.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser_position() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser/position.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser/position.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser_string() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser/string.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser/string.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser_tests_test_string_get() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser/tests/test_string_get.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser/tests/test_string_get.mo", &report);
  }

  #[test]
  fn test_real_file_lang_parser_whitespace() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/parser/whitespace.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/parser/whitespace.mo", &report);
  }

  #[test]
  fn test_real_file_lang_tests_elaborate_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/tests/elaborate_tests.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/tests/elaborate_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_tests_infer_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/tests/infer_tests.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/tests/infer_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_tests_module_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/tests/module_tests.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/tests/module_tests.mo", &report);
  }

  #[test]
  fn test_real_file_slow_tests_parser_file_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../slow_tests/src/parser_file_tests.mo");
    let report = check_module_source(&env, source);
    print_report("slow_tests/src/parser_file_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_tests_pretty_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/tests/pretty_tests.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/tests/pretty_tests.mo", &report);
  }

  #[test]
  fn test_real_file_slow_tests_scope_all_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../slow_tests/src/scope_all_tests.mo");
    let report = check_module_source(&env, source);
    print_report("slow_tests/src/scope_all_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_tests_scope_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/tests/scope_tests.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/tests/scope_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_tests_typecheck_examples_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/tests/typecheck_examples_tests.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/tests/typecheck_examples_tests.mo", &report);
  }

  #[test]
  fn test_real_file_slow_tests_typecheck_init_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../slow_tests/src/typecheck_init_tests.mo");
    let report = check_module_source(&env, source);
    print_report("slow_tests/src/typecheck_init_tests.mo", &report);
  }

  #[test]
  fn test_real_file_slow_tests_typecheck_lang_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../slow_tests/src/typecheck_lang_tests.mo");
    let report = check_module_source(&env, source);
    print_report("slow_tests/src/typecheck_lang_tests.mo", &report);
  }

  #[test]
  fn test_real_file_slow_tests_typecheck_std_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../slow_tests/src/typecheck_std_tests.mo");
    let report = check_module_source(&env, source);
    print_report("slow_tests/src/typecheck_std_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_tests_types_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/tests/types_tests.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/tests/types_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_tests_unify_tests() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/tests/unify_tests.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/tests/unify_tests.mo", &report);
  }

  #[test]
  fn test_real_file_lang_typecheck_infer() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/typecheck/infer.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/typecheck/infer.mo", &report);
  }

  #[test]
  fn test_real_file_lang_typecheck_unify() {
    let env = ModuleCheckEnv::new();
    let source = include_str!("../../../lang/src/typecheck/unify.mo");
    let report = check_module_source(&env, source);
    print_report("lang/src/typecheck/unify.mo", &report);
  }

  /// A `match` whose cases cohere to NO single inductive is an ERROR, and the
  /// reference agrees: `monad` rejects this shape with `constructor not found
  /// in inductive`. Before `validate_match_cases` the host accepted it, typing
  /// the binders `Hole` (an unregistered `(inductive, name)` pair makes
  /// `match_case_field_types` return `None`).
  #[test]
  fn test_incoherent_match_cases_are_rejected() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "type AA { aa1 }\ntype BB { bb1 }\n\ndef f (x : AA) : I64 :=\n    match x {\n        BB.bb1 => 0,\n        AA.aa1 => 1,\n    }\n",
    );
    assert_eq!(report.failed(), 1, "report: {report:?}");
  }

  /// Cases that cohere to a DIFFERENT inductive than the scrutinee's are
  /// ACCEPTED, because `monad` accepts them: its
  /// `validate_cases_against_inductive` is how a match's inductive is CHOSEN,
  /// and every case here belongs to `Option`, so a resolution exists. An
  /// earlier version of the host check tested each case against the
  /// SCRUTINEE's inductive and rejected this -- a false positive in the wrong
  /// direction for a bootstrap checker. This is the exact shape the weaver's
  /// `gh_api_method` got wrong, so it must stay diagnosable, not fatal.
  #[test]
  fn test_cross_inductive_but_coherent_cases_are_accepted() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def f (xs : List String) : I64 :=\n    match xs {\n        Option.none => 0,\n        Option.some _ => 1,\n    }\n",
    );
    assert_eq!(
      report.failed(),
      0,
      "`monad` accepts a match whose cases cohere to another inductive; report: {report:?}"
    );
  }

  /// ...but a WILDCARD case is always legal, and must stay legal. `_` is not
  /// a constructor name; the parser reads it as an ordinary identifier, so a
  /// catch-all case reaches `validate_match_cases` spelled `"_"`. The first
  /// version of that check tested it against the inductive's constructor set
  /// and therefore rejected EVERY wildcard match -- the host could not check
  /// its own prelude (`List.is_empty`, `List.append`, `List.first`,
  /// `List.last`, ...), which broke `check init std sys` wholesale. This test
  /// is the guard against reintroducing that.
  #[test]
  fn test_wildcard_match_case_is_accepted() {
    let env = ModuleCheckEnv::new();
    let report = check_module_source(
      &env,
      "def f (xs : List String) : I64 :=\n    match xs {\n        List.cons _ _ => 1,\n        _ => 0,\n    }\n",
    );
    assert_eq!(
      report.failed(),
      0,
      "a wildcard case must never be rejected; report: {report:?}"
    );
  }
}
