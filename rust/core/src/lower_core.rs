//! Names → `CoreTerm` lowering pass — Phase 2 of
//! `plans/implementations/typechecker-de-bruijn-core.md`.
//!
//! Converts a parser/macro-facing `crate::term::Term` (named) into a
//! `crate::core_term::CoreTerm` (locally nameless). Must run strictly
//! after macro expansion — `Quote`/macro hygiene fundamentally need
//! names (see the plan's Architecture section), so this pass treats an
//! unresolved `Quote` as an error, exactly mirroring how
//! `core/src/lower.rs` (the existing, separate `Term` → `EvalTerm` pass)
//! already refuses to lower `Quote` (`lower.rs:170`).
//!
//! Modeled directly on `core/src/lower.rs`'s `LowerContext`/`bound_vars`
//! stack + `find_bound` linear scan — same discipline, extended to push a
//! binder slot for `Forall`/`Pi` too (that pass only pushes for `Lam`,
//! and erases `Forall`/`Pi` outright, since its target `EvalTerm` has no
//! type-level binders; this pass must preserve them, since the type
//! checker needs the dependent-type structure).
//!
//! Scope for this increment: everything `CoreTerm` now represents
//! (`Forall`/`Pi`/`Lam`/`App`/`Var`/`Sort`/`Hole`/`Lit`/`Con`/`Ntv`, plus
//! the transparent `Ctx`/`Ann` wrappers). `Quote` and macro references
//! stay surface-only (see this module's and `core_term`'s doc comments) —
//! this pass rejects them with a descriptive `LowerError` rather than
//! guessing.

use crate::Map;
use crate::core_term::{
  Atom, AtomTable, CoreConstructor, CoreLit, CoreMatchCase, CoreNative, CoreTerm, DebugName,
};
use crate::term::{
  FieldPattern, GlobalRef, Identifier, Literal, NamePath, NameRef, Operator, Par, Term, id,
};

#[derive(Debug, Clone, PartialEq)]
pub enum LowerError {
  /// A `Term` variant this increment doesn't yet lower — not a bug, a
  /// scope boundary (see module doc).
  Unsupported(String),
  /// A `NameRef::Index` reached lowering directly. That mechanism is
  /// unrelated positional constructor/native-argument threading (see the
  /// plan's research notes on `Par::I`/`NameRef::Index`), not general de
  /// Bruijn indexing — it should never appear in a term handed to this
  /// pass.
  UnexpectedIndex(usize),
}

/// Everything a `LowerContext` needs besides the (always-fresh,
/// always-empty-at-the-start) local-binder stack — bundled into one
/// struct rather than adding a new `LowerContext::with_*` constructor
/// per field, since module-level callers (`core_check_module`) routinely
/// need several of these at once.
#[derive(Debug, Default, Clone)]
pub struct LowerConfig {
  /// `infix (op) := path` declarations in scope, so a `NameRef::Op`
  /// occurrence (e.g. `(++)`) resolves to the same global atom its
  /// underlying function (`path`) does — without this, every infix
  /// operator reference is an unconditional `LowerError::Unsupported`
  /// (see `lower_var`). Empty by default — populated by module-level
  /// callers that scan a file's `infix` decls first.
  pub infix: Map<Operator, NamePath>,
  /// Pre-bound free-name → `Atom` overrides, checked before falling back
  /// to `global_atom`. Needed when a name must resolve to one SPECIFIC
  /// atom for THIS lowering call rather than the process-wide shared
  /// global — e.g. `core_check_module` peels a `def`'s (separately
  /// elaborated) type's leading `Forall`s itself, minting fresh rigid
  /// atoms for its implicit type parameters, and must lower the `def`'s
  /// BODY with those exact same atoms for e.g. `(a : A)`'s inline
  /// annotation — otherwise the body's own bare `A` would resolve to the
  /// unrelated shared-by-name global atom instead, and checking the body
  /// against the elaborated type would spuriously fail (two different
  /// atoms that happen to both be spelled "A").
  pub free_overrides: Map<Identifier, Atom>,
  /// Unqualified-name → `Atom` aliases contributed by `open` declarations
  /// (e.g. `open Bool` makes bare `true` resolve to `Bool.true`'s atom).
  /// Checked after `free_overrides` but before the `global_atom(bare
  /// name)` fallback — `open` widens what a short name *can* mean, it
  /// doesn't override a more specific binding. Building this table (by
  /// working out, for every known global path, which unqualified forms
  /// the currently-active `open`s make it reachable under) is a
  /// module-level concern, not this lowering pass's — see
  /// `core_check_module`'s doc comment on why `Decl::Open` itself is
  /// never inspected here.
  pub unqualified_aliases: Map<Identifier, Atom>,
  /// Bare CONSTRUCTOR name -> its atom, for the constructors of every
  /// inductive this file IMPORTS.
  ///
  /// The self-hosted compiler binds a constructor's bare name in the
  /// module that declares the inductive (`lang/src/scope.mo`'s
  /// `add_constructors_as_defs`), so `match o { ord_lt => ord_gt }`
  /// works on a bare `ord_gt` in an ordinary (non-pattern) position.
  /// This host instead stores a constructor only under its DOTTED name
  /// (`term::induct_constructor` builds `inductive_name ++ ctor`), so
  /// the same expression failed with `unbound variable`. Measured
  /// against the reference compiler, which decides it by whether the
  /// TYPE is imported: with `use aaa::lib {O}` in scope a bare `o_gt`
  /// resolves, and with no `use` at all it is `unknown variable`.
  ///
  /// Deliberately scoped to IMPORTED inductives, not every loaded
  /// module's: `TyCtx` is keyed by a globally interned `Atom`, so
  /// putting every loaded module's bare constructor names there would
  /// make `cons`, `none`, `nil`, `some` -- names dozens of motes reuse
  /// -- all fight over one key, and the winner would be decided by load
  /// order. Restricting it to the inductives THIS file imports keeps
  /// the name meaning what the source says it means.
  ///
  /// Checked after `free_overrides` but before `unqualified_aliases`, so
  /// a local binder and a pinned atom both still win, and an `open`
  /// still beats a constructor of the same name (matching the
  /// self-hosted side's own precedence, where `open T {some}` binds the
  /// bare name over the constructor).
  pub bare_constructors: Map<Identifier, Atom>,
}

/// Local-binder stack (innermost last). Global references resolve via
/// `atoms` — an explicit, caller-owned `AtomTable` (see `core_term.rs`),
/// borrowed for this `LowerContext`'s lifetime rather than a table
/// private to it — so that two occurrences of the same global name
/// *across separate lowering calls* (e.g. two different `def`s both
/// referencing `List.any`) still resolve to the same `Atom`, not just two
/// occurrences within one call, as long as callers thread the SAME
/// `AtomTable` through every `LowerContext` constructed for one checking
/// run (exactly as `core_check_module.rs` does).
#[derive(Debug)]
pub struct LowerContext<'a> {
  bound: Vec<Identifier>,
  config: LowerConfig,
  atoms: &'a mut AtomTable,
  /// Every `ModulePath` this call resolved to a global `Atom` (via any of
  /// the three `Self::global_atom` call sites in this file —
  /// `resolve_free_name`'s fallback, a `NameRef::P` occurrence, or an
  /// infix operator's target), recorded as it happens. Global name
  /// resolution never validates that a path is "known" ahead of time — it
  /// always succeeds, minting or reusing an atom for whatever path it's
  /// given — so a lowered term's `Free` atoms aren't limited to whatever a
  /// caller's own `known_globals`-style registry happened to track in
  /// advance. `raise_core` needs the REVERSE of exactly this, atom by
  /// atom, to turn a `Free` occurrence back into a name — this is the
  /// explicit-parameter source for that (see `raise_core.rs`'s module doc
  /// for why it's a parameter, not a global lookup): callers fold
  /// `into_resolved_atoms()`'s result into whatever `atom_paths` map
  /// they're building, after each `lower_term` call.
  resolved_atoms: Map<Atom, GlobalRef>,
}

impl<'a> LowerContext<'a> {
  pub fn new(atoms: &'a mut AtomTable) -> Self {
    Self::with_config(LowerConfig::default(), atoms)
  }

  pub fn with_config(config: LowerConfig, atoms: &'a mut AtomTable) -> Self {
    Self {
      bound: Vec::new(),
      config,
      atoms,
      resolved_atoms: Map::new(),
    }
  }

  fn push(&mut self, name: Identifier) {
    self.bound.push(name);
  }

  fn pop(&mut self) {
    self.bound.pop();
  }

  /// De Bruijn index of `name` if it's currently bound locally — a linear
  /// scan from the innermost (last-pushed) binder outward, exactly
  /// `core/src/lower.rs::find_bound`'s discipline.
  fn find_bound(&self, name: &Identifier) -> Option<u32> {
    self
      .bound
      .iter()
      .rev()
      .position(|n| n == name)
      .map(|i| i as u32)
  }

  /// Resolve `path` to a global atom, recording the mapping in
  /// `resolved_atoms` as a side effect — the single choke point every
  /// atom-interning call in this file goes through, so `resolved_atoms`
  /// is guaranteed complete for whatever this `LowerContext` actually
  /// resolved.
  fn global_atom(&mut self, path: GlobalRef) -> Atom {
    let atom = self.atoms.intern(path.clone());
    self.resolved_atoms.insert(atom, path);
    atom
  }

  /// Every `Atom` this context resolved to a global `ModulePath` over its
  /// lifetime (across however many `lower_term` calls used it) — see this
  /// struct's `resolved_atoms` doc comment for why callers need this.
  pub fn resolved_atoms(&self) -> &Map<Atom, GlobalRef> {
    &self.resolved_atoms
  }
}

/// Recover an ordinary `def`'s declared parameter names (and any default
/// value each carries) from its own BODY's leading `Term::Lam` chain --
/// see `core_check::StructFields::def_params`'s doc comment (in
/// `core_check.rs`, this pass's downstream consumer) for why this is the
/// only place a def's real param names survive at all (`pi_with_mult`
/// always erases them from the def's registered `Pi` TYPE, `arg_name:
/// None`) and why no field TYPE needs recovering here, only names +
/// defaults. Stops at the first non-`Lam` node (the def's real body) or
/// the first `Par::I` (implicit) layer -- `def_parser` only ever wraps a
/// def's own EXPLICIT param list in `Lam`s (`lams(params, term)`); an
/// implicit param is `Forall`-wrapped on the TYPE side instead and never
/// produces a `Lam` layer at all, so a `Par::I` here would mean this walk
/// started somewhere other than a def's own top-level body -- stop
/// defensively rather than assume. Returns an empty `Vec` for a niladic
/// def (no `Lam` layers at all). Pushes/pops `ctx`'s own binder stack the
/// same way `lower_term`'s own `Term::Lam` arm does, restoring it to
/// exactly where it started before returning -- callers may reuse `ctx`
/// afterward.
pub fn def_param_names(
  ctx: &mut LowerContext,
  def_term: &Term,
) -> Vec<(Identifier, Option<CoreTerm>)> {
  let mut current = def_term;
  let mut params: Vec<(Identifier, Option<CoreTerm>)> = Vec::new();
  while let Term::Lam { param, body } = current {
    let Par::P(p) = param else { break };
    let default_c = p.default.as_deref().and_then(|d| lower_term(ctx, d).ok());
    params.push((p.name.clone(), default_c));
    ctx.push(p.name.clone());
    current = body.as_ref();
  }
  for _ in 0..params.len() {
    ctx.pop();
  }
  params
}

pub fn lower_term(ctx: &mut LowerContext, term: &Term) -> Result<CoreTerm, LowerError> {
  match term {
    Term::Var { name } => lower_var(ctx, name),

    Term::Forall { name, typ, body } => {
      let typ_c = lower_term(ctx, typ)?;
      ctx.push(name.clone());
      let body_c = lower_term(ctx, body);
      ctx.pop();
      Ok(CoreTerm::Forall {
        dbg: DebugName::Named(name.clone()),
        typ: Box::new(typ_c),
        body: Box::new(body_c?),
      })
    }

    Term::Pi { arg_name, arg, ret } => {
      let arg_c = lower_term(ctx, arg)?;
      let dbg = match arg_name {
        Some(n) => DebugName::Named(n.clone()),
        None => DebugName::Anonymous,
      };
      // Every Pi occupies a binder slot in CoreTerm, dependent or not —
      // `ret` is always one level deeper than `arg` (see core_term.rs's
      // depth convention) — so push a placeholder name even when there's
      // no user-facing name, purely to keep depth-tracking correct.
      let push_name = arg_name
        .clone()
        .unwrap_or_else(|| Identifier::new("_".to_string()));
      ctx.push(push_name);
      let ret_c = lower_term(ctx, ret);
      ctx.pop();
      Ok(CoreTerm::Pi {
        dbg,
        arg: Box::new(arg_c),
        ret: Box::new(ret_c?),
      })
    }

    Term::Lam { param, body } => match param {
      Par::P(p) => {
        let param_typ_c = lower_term(ctx, &p.typ)?;
        ctx.push(p.name.clone());
        let body_c = lower_term(ctx, body);
        ctx.pop();
        Ok(CoreTerm::Lam {
          dbg: DebugName::Named(p.name.clone()),
          param_typ: Box::new(param_typ_c),
          body: Box::new(body_c?),
        })
      }
      Par::I { typ, .. } => {
        let param_typ_c = lower_term(ctx, typ)?;
        ctx.push(Identifier::new("_".to_string()));
        let body_c = lower_term(ctx, body);
        ctx.pop();
        Ok(CoreTerm::Lam {
          dbg: DebugName::Anonymous,
          param_typ: Box::new(param_typ_c),
          body: Box::new(body_c?),
        })
      }
    },

    Term::App { fun, arg } => {
      // `(expr).f g` -- the parser's precedence-12 right-associative `.` over a
      // NON-variable receiver. `p.f` on a plain variable is parsed as one
      // dotted `NameRef::Np` path and lowers to a field-access chain above;
      // every other receiver takes the ordinary infix route and arrives here
      // as `App(App(Var(Op(".")), receiver), field...)`, where the operator has
      // no infix-table entry and used to fail with "infix operator (.) has no
      // entry in the lowering pass's infix table".
      //
      // The reference compiler accepts `(p).x` and `(mk a a).x`, so the host
      // must too (AGENTS.md: the self-hosted answer is the authority). The two
      // shapes lower to the SAME field-access chain, which is the point -- a
      // parenthesized receiver is a grouping, not a different operation.
      //
      // The rhs is required to be a plain dotted name (`x`, `x.y`): that is
      // exactly what the parser produces for a well-formed field access, and
      // it is the only shape with an unambiguous reading as a field list.
      // Anything else is a genuine misuse of `.` and keeps the old, honest
      // error -- notably `(mk a a).x + 1`, which `.`'s precedence makes
      // `(mk a a).(x + 1)`. The reference rejects that spelling too.
      if let Some((receiver, fields)) = paren_dot_access(fun, arg) {
        let scrutinee = lower_term(ctx, receiver)?;
        return Ok(lower_field_access_chain(scrutinee, &fields));
      }
      let fun_c = lower_term(ctx, fun)?;
      let arg_c = lower_term(ctx, arg)?;
      Ok(CoreTerm::App {
        fun: Box::new(fun_c),
        arg: Box::new(arg_c),
      })
    }

    Term::Sort { level } => Ok(CoreTerm::Sort { level: *level }),
    Term::Hole => Ok(CoreTerm::Hole),

    // Carry the source location into CoreTerm's own `Ctx` wrapper (added
    // for `plans/implementations/typechecker-de-bruijn-core.md`'s
    // Diagnostics follow-up) rather than discarding it — every function
    // that inspects a `CoreTerm`'s shape strips this transparently (see
    // `CoreTerm::strip_ctx`/`strip_ctx_loc`/`into_stripped_ctx`), so
    // wrapping here doesn't change what anything downstream sees, only
    // what error-reporting can recover.
    Term::Ctx { loc, term, .. } => Ok(CoreTerm::Ctx {
      loc: loc.clone(),
      term: Box::new(lower_term(ctx, term)?),
    }),
    // `(term : typ)` desugars to `App(Lam{param_typ: typ, body: Bound(0)},
    // term)` — the exact same "immediately-applied identity function"
    // shape `let x : T := v in x` already lowers to — rather than simply
    // discarding `typ` (as an earlier version of this arm did). Both
    // `check`'s and `desugar_struct_literals`'s own `App(Lam, _)` ("let")
    // handling already know how to check/desugar `term` against a KNOWN
    // (non-`Hole`) `param_typ` before consuming the Lam entirely — so this
    // reuses that existing machinery to thread the annotation in as a
    // real expected-type hint, instead of one more place that would
    // otherwise need its own bespoke handling. Needed for e.g. `([] :
    // List I64)`: with no other argument to infer an element type from,
    // discarding the annotation left `FromListLiteral.empty`'s own class
    // param permanently unresolved.
    Term::Ann { term, typ } => {
      let typ_c = lower_term(ctx, typ)?;
      let term_c = lower_term(ctx, term)?;
      Ok(CoreTerm::App {
        fun: Box::new(CoreTerm::Lam {
          dbg: DebugName::Named(Identifier::gensym("$ann")),
          param_typ: Box::new(typ_c),
          body: Box::new(CoreTerm::Bound(0)),
        }),
        arg: Box::new(term_c),
      })
    }

    Term::Lit { value } => Ok(CoreTerm::Lit(lower_lit(ctx, value)?)),

    Term::Con(c) => Ok(CoreTerm::Con(CoreConstructor {
      name: c.name().clone(),
      typ_name: GlobalRef::Local(c.typ_name().clone()),
      num_args: c.num_args(),
      args: lower_args(ctx, c.args())?,
    })),

    Term::Ntv { native } => Ok(CoreTerm::Ntv(CoreNative {
      native_name: native.native_name.clone(),
      num_args: native.num_args,
      args: lower_args(ctx, &native.args)?,
    })),

    Term::Quote { .. } => Err(LowerError::Unsupported(
      "Quote must be resolved by macro expansion before lowering — matches \
       core/src/lower.rs's existing Quote handling"
        .to_string(),
    )),
  }
}

fn lower_args(
  ctx: &mut LowerContext,
  args: &[Option<Term>],
) -> Result<Vec<Option<CoreTerm>>, LowerError> {
  args
    .iter()
    .map(|a| a.as_ref().map(|t| lower_term(ctx, t)).transpose())
    .collect()
}

/// Resolve a name that isn't locally bound: `free_overrides` (most
/// specific — a per-call pinned atom) wins first, then
/// `unqualified_aliases` (an `open`-contributed short form), then
/// `bare_constructors` (an imported inductive's constructor, so a bare
/// `ord_gt` works in an ordinary position the way the self-hosted
/// compiler's own scope makes it work), and only then the
/// `global_atom(bare name)` fallback (the name genuinely is, or is being
/// treated as, its own top-level path).
///
/// `unqualified_aliases` above `bare_constructors` is not arbitrary: the
/// self-hosted compiler's `open T {some}` binds the bare name in the
/// opening module, shadowing the constructor of the same name, and a test
/// here (`test_open_alias_beats_bare_constructor`) pins that order.
fn resolve_free_name(ctx: &mut LowerContext, name: &Identifier) -> Atom {
  if let Some(atom) = ctx.config.free_overrides.get(name) {
    *atom
  } else if let Some(atom) = ctx.config.unqualified_aliases.get(name) {
    *atom
  } else if let Some(atom) = ctx.config.bare_constructors.get(name) {
    *atom
  } else {
    ctx.global_atom(GlobalRef::Local(NamePath::single(name.clone())))
  }
}

fn lower_lit(ctx: &mut LowerContext, lit: &Literal) -> Result<CoreLit, LowerError> {
  match lit {
    Literal::Str { value } => Ok(CoreLit::Str {
      value: value.clone(),
    }),
    Literal::Char { value } => Ok(CoreLit::Char { value: *value }),
    Literal::Num { value, suffix } => Ok(CoreLit::Num {
      value: *value,
      suffix: *suffix,
    }),
    Literal::Float { value, suffix } => Ok(CoreLit::Float {
      value: *value,
      suffix: *suffix,
    }),
    Literal::If { value, then, els } => Ok(CoreLit::If {
      cond: Box::new(lower_term(ctx, value)?),
      then: Box::new(lower_term(ctx, then)?),
      els: Box::new(lower_term(ctx, els)?),
    }),
    Literal::StructLit { fields, type_name } => {
      let mut out = crate::Map::new();
      for (name, value) in fields {
        out.insert(name.clone(), lower_term(ctx, value)?);
      }
      // Resolved the same way any other global name reference is (via
      // `lower_term`, which routes a bare `Var` through
      // `resolve_free_name`) — a struct's name is always a global/rigid
      // reference, never a locally-bound variable, so the result must be
      // a `Free` atom.
      let type_name = match type_name {
        Some(t) => match lower_term(ctx, t)? {
          CoreTerm::Free(atom) => Some(atom),
          other => {
            return Err(LowerError::Unsupported(format!(
              "struct literal type annotation must name a type directly, got {other:?}"
            )));
          }
        },
        None => None,
      };
      Ok(CoreLit::StructLit {
        fields: out,
        type_name,
      })
    }
    Literal::StructUpdate { base, fields } => {
      let base_c = lower_term(ctx, base)?;
      let mut out = crate::Map::new();
      for (name, value) in fields {
        out.insert(name.clone(), lower_term(ctx, value)?);
      }
      Ok(CoreLit::StructUpdate {
        base: Box::new(base_c),
        fields: out,
      })
    }
    Literal::Match { value, cases } => {
      let scrutinee = Box::new(lower_term(ctx, value)?);
      let mut out_cases = Vec::with_capacity(cases.len());
      for case in cases {
        // A field-pattern case (`{ x, y } => ...`/`ConsName { x, y } =>
        // ...`, `case.field_pattern: Some(fp)`, `plans/implementations/
        // struct-field-destructuring.md`) has an EMPTY `case.args` (see
        // `term::case_with_field_pattern`) -- its real binders are
        // `fp.fields`' own (possibly renamed/punned) binder names
        // instead. Push those, in WRITTEN order (the only order
        // available here -- this pass has no constructor-registration
        // data to resolve the pattern's real declared field order
        // against; see `CoreMatchCase.field_pattern`'s own doc comment).
        // `core_check.rs`'s `desugar_struct_literals` retargets `dbgs`/
        // `value` onto the constructor's true declared order later, via
        // `core_term::permute_binders` -- this pass only needs to get the
        // body's OWN free-standing names bound to SOME consistent set of
        // fresh local slots, or they'd wrongly resolve as free/global
        // references instead (a field-pattern case's `args` being empty
        // otherwise means this loop would push nothing at all).
        let pattern_binders: Vec<Identifier> = match &case.field_pattern {
          Some(fp) => fp.fields.iter().map(|(_, binder)| binder.clone()).collect(),
          None => case.args.clone(),
        };
        for a in &pattern_binders {
          ctx.push(a.clone());
        }
        let value_c = lower_term(ctx, &case.value);
        for _ in &pattern_binders {
          ctx.pop();
        }
        out_cases.push(CoreMatchCase {
          name: case.name.clone(),
          dbgs: pattern_binders
            .iter()
            .map(|a| DebugName::Named(a.clone()))
            .collect(),
          field_pattern: case.field_pattern.clone(),
          value: Box::new(value_c?),
        });
      }
      Ok(CoreLit::Match {
        scrutinee,
        cases: out_cases,
      })
    }
    // Runtime-only values (only ever produced as evaluation results, never
    // written in source) — see core_term.rs's CoreLit doc comment.
    Literal::Term(_) | Literal::Foreign(_) => Err(LowerError::Unsupported(format!(
      "runtime-only literal ({lit}) reached lowering"
    ))),
  }
}

fn lower_var(ctx: &mut LowerContext, name: &NameRef) -> Result<CoreTerm, LowerError> {
  match name {
    NameRef::Id(id) => match ctx.find_bound(id) {
      Some(idx) => Ok(CoreTerm::Bound(idx)),
      None => Ok(CoreTerm::Free(resolve_free_name(ctx, id))),
    },
    // A bare-identifier dotted path (`a.fi`, `a.fi.fi2`, ...) is
    // ambiguous at parse time between a module-qualified global and local
    // struct-field access -- `path_expression` (parser.rs) always builds
    // it as a path, since the parser has no scope information to tell
    // `a` apart from a module name. Resolve that ambiguity here, where
    // `ctx`'s binder stack is available: if the path's first segment is a
    // local binding, treat the rest of the path as a chain of field
    // accesses (`plans/implementations/struct-field-destructuring.md`'s
    // `{ fi }` pattern, one nested `match` per remaining segment) instead
    // of a global reference. This reuses `core_check.rs`'s existing
    // `resolve_field_pattern_case`/`desugar_struct_literals` pipeline
    // unchanged -- it already resolves a bare `{ fi }` pattern against
    // any single-constructor type. Otherwise (first segment isn't
    // locally bound), keep today's behavior: a global reference.
    // A dotted name path (`a.fi`, `List.cons`, ...) is ambiguous at
    // parse time between a module-qualified global and local
    // struct-field access -- `name_path_expression` (parser.rs) always
    // builds it as a path, since the parser has no scope information to
    // tell `a` apart from a module name. Resolve that ambiguity here,
    // where `ctx`'s binder stack is available: if the path's first
    // segment is a local binding, treat the rest of the path as a chain
    // of field accesses (`plans/implementations/
    // struct-field-destructuring.md`'s `{ fi }` pattern, one nested
    // `match` per remaining segment) instead of a global reference.
    // Otherwise (first segment isn't locally bound), keep today's
    // behavior: a global reference.
    NameRef::Np(path) => {
      let segments = path.clone().to_vec();
      match segments.first().and_then(|first| ctx.find_bound(first)) {
        Some(idx) => Ok(lower_field_access_chain(
          CoreTerm::Bound(idx),
          &segments[1..],
        )),
        None => Ok(CoreTerm::Free(
          ctx.global_atom(GlobalRef::Local(path.clone())),
        )),
      }
    }
    // An explicitly module-qualified reference (`std::list::List.cons`)
    // ALWAYS lowers to one global atom — never a field chain: modules
    // are not values, so the first segment can never be a local
    // binding. This is the whole point of the `::` spelling — it
    // disambiguates at parse time what `.` leaves ambiguous until
    // lowering.
    //
    // Shares the LOCAL spelling's atom so `std::base::Ordering` is the
    // same TYPE as `Ordering` rather than a second, incompatible one --
    // but only once the qualified spelling itself has been registered
    // (`register_inductive`'s `register_qualified`, which fires only
    // for a module actually in scope). Falling back to the name half
    // unconditionally would make the module half decorative: a typo'd
    // `std::totally::bogus::String.concat` would silently resolve.
    //
    // Only the atom is shared; the qualified `GlobalRef` is
    // deliberately NOT recorded as a second path for it, because
    // `structs.inductive_paths`, `atom_paths` and
    // `compute_unqualified_aliases` all assume one path per atom.
    NameRef::Qn(qn) => {
      let qualified = GlobalRef::Qualified((**qn).clone());
      let atom = match ctx.atoms.get(&qualified) {
        // Registered: `alias` already points this spelling at the local
        // atom, so interning it returns that same atom.
        Some(atom) => atom,
        // Not registered -- keep it distinct so it fails to resolve
        // rather than silently becoming the bare name.
        None => ctx.global_atom(qualified),
      };
      Ok(CoreTerm::Free(atom))
    }
    NameRef::Index(i) => Err(LowerError::UnexpectedIndex(*i)),
    NameRef::Op(op) => match ctx.config.infix.get(op).cloned() {
      Some(path) => Ok(CoreTerm::Free(ctx.global_atom(GlobalRef::Local(path)))),
      None => Err(LowerError::Unsupported(format!(
        "infix operator {name} has no entry in the lowering pass's infix table \
         (populate via LowerConfig::infix)"
      ))),
    },
    NameRef::Macro(_) => Err(LowerError::Unsupported(format!("{name}"))),
  }
}

/// The receiver and field list of a parenthesized-receiver field access, or
/// `None` when this `App` is not one.
///
/// `.` is precedence-12 right-associative, so `(expr).x` parses as
/// `App(App(Var(Op(".")), expr), x)`: the OUTER application's `fun` is
/// `App(Var(Op(".")), expr)`, whose own `fun` is the operator and whose `arg`
/// is the receiver. The `arg` must be a plain dotted name (`x`, `x.y`) -- the
/// shape the parser produces for a well-formed field access, and the only one
/// that reads unambiguously as a field list. Anything else (`(mk a a).x + 1`,
/// where `.`'s precedence makes the right-hand side `x + 1`) is a genuine
/// misuse and keeps the old error; the reference rejects that spelling too.
fn paren_dot_access<'a>(fun: &'a Term, arg: &Term) -> Option<(&'a Term, Vec<Identifier>)> {
  let Term::App {
    fun: op_term,
    arg: receiver,
  } = strip_ctx_term(fun)
  else {
    return None;
  };
  let Term::Var {
    name: NameRef::Op(op),
  } = strip_ctx_term(op_term)
  else {
    return None;
  };
  if op.as_str() != "." {
    return None;
  }
  // The field list. A single field arrives as a plain identifier (`Id`), a
  // chain as a dotted name path (`Np`) -- `p.x` on a variable receiver is the
  // latter, but after a parenthesized receiver the parser emits the former for
  // one segment, so both spellings must be accepted.
  match strip_ctx_term(arg) {
    Term::Var {
      name: NameRef::Id(field),
    } => Some((receiver, vec![field.clone()])),
    Term::Var {
      name: NameRef::Np(path),
    } => Some((receiver, path.clone().to_vec())),
    _ => None,
  }
}

/// `Term::Ctx` is transparent to every consumer (see `strip_ctx`'s doc
/// comment on `CoreTerm`; the parser wraps a def body in one), so the shape
/// tests above must see through it.
fn strip_ctx_term(term: &Term) -> &Term {
  match term {
    Term::Ctx { term, .. } => strip_ctx_term(term),
    other => other,
  }
}

/// Builds the nested bare-form field-pattern `Match` chain that desugars a
/// dotted-path field access into ordinary struct-field destructuring:
/// `fields = [fi]` yields `match <scrutinee> { {fi} => fi }`, and
/// `fields = [fi, fi2]` yields
/// `match <scrutinee> { {fi} => match fi { {fi2} => fi2 } }`, and so on.
/// Mirrors the shape `parser.rs`'s `lambda` already builds for destructured
/// params via `term::case_with_field_pattern` (`rest: true`, so only the
/// field being accessed needs to be present -- not an exhaustive field
/// list), so downstream (`core_check.rs`'s `resolve_field_pattern_case`/
/// `desugar_struct_literals`, `core_eval.rs`) needs no changes to handle
/// it.
fn lower_field_access_chain(scrutinee: CoreTerm, fields: &[Identifier]) -> CoreTerm {
  let (field, rest) = match fields.split_first() {
    Some(pair) => pair,
    None => return scrutinee,
  };
  let value = lower_field_access_chain(CoreTerm::Bound(0), rest);
  CoreTerm::Lit(CoreLit::Match {
    scrutinee: Box::new(scrutinee),
    cases: vec![CoreMatchCase {
      name: id(""),
      dbgs: vec![DebugName::Named(field.clone())],
      field_pattern: Some(FieldPattern {
        fields: vec![(field.clone(), field.clone())],
        rest: true,
      }),
      value: Box::new(value),
    }],
  })
}

#[cfg(test)]
mod test {
  use super::*;
  use crate::core_term::{close, open};
  use crate::term::{app, forall, id, lam, param, pi, pi_name, sort0, sort1, var};

  fn lower(term: &Term) -> CoreTerm {
    lower_term(&mut LowerContext::new(&mut AtomTable::new()), term)
      .expect("lowering should succeed")
  }

  // -------------------------------------------------------------------
  // Bare constructor resolution (`bare_constructors`)
  // -------------------------------------------------------------------
  //
  // Every test here interns the two candidate targets under DIFFERENT
  // paths, so the atoms genuinely differ. Interning one path twice returns
  // the same atom, and an assertion between two identical atoms passes
  // whichever branch ran -- a vacuous test that would not notice the
  // precedence breaking.

  /// A bare name in an ordinary position resolves to the atom in
  /// `bare_constructors`, which is how an imported inductive's constructor
  /// reaches `infer` the way the self-hosted compiler's scope makes it.
  /// Before this the name fell through to the `global_atom(single(name))`
  /// fallback and was an `unbound variable`.
  #[test]
  fn test_bare_constructor_resolves_in_expression() {
    let mut atoms = AtomTable::new();
    let ctor = atoms.intern(GlobalRef::Local(NamePath::single(id("Ord.ord_gt"))));
    let mut config = LowerConfig::default();
    config.bare_constructors.insert(id("ord_gt"), ctor);
    let got = lower_term(
      &mut LowerContext::with_config(config, &mut atoms),
      &var("ord_gt"),
    )
    .expect("lowering should succeed");
    assert_eq!(got, CoreTerm::Free(ctor));
  }

  /// Precedence: `free_overrides` (a per-call pinned atom, e.g. a `def`'s
  /// own peeled Forall parameter) wins over a same-named constructor. This
  /// is what keeps `def f (A : Type) ...` from having its parameter `A`
  /// captured by some imported constructor also called `A`.
  #[test]
  fn test_bare_constructor_yields_to_free_override() {
    let mut atoms = AtomTable::new();
    let ctor = atoms.intern(GlobalRef::Local(NamePath::single(id("Some.ctor_A"))));
    let pinned = atoms.intern(GlobalRef::Local(NamePath::single(id("pinned_A"))));
    assert_ne!(ctor, pinned, "the two targets must be distinct atoms");
    let mut config = LowerConfig::default();
    config.bare_constructors.insert(id("A"), ctor);
    config.free_overrides.insert(id("A"), pinned);
    let got = lower_term(
      &mut LowerContext::with_config(config, &mut atoms),
      &var("A"),
    )
    .expect("lowering should succeed");
    assert_eq!(got, CoreTerm::Free(pinned), "the override must win");
  }

  /// And `unqualified_aliases` (an `open`-contributed short form) also wins
  /// over a constructor of the same name, matching the self-hosted side,
  /// where `open T {some}` binds the bare name over the constructor.
  #[test]
  fn test_open_alias_beats_bare_constructor() {
    let mut atoms = AtomTable::new();
    let ctor = atoms.intern(GlobalRef::Local(NamePath::single(id("Option.some"))));
    let aliased = atoms.intern(GlobalRef::Local(NamePath::single(id("Other.some"))));
    assert_ne!(ctor, aliased, "the two targets must be distinct atoms");
    let mut config = LowerConfig::default();
    config.bare_constructors.insert(id("some"), ctor);
    config.unqualified_aliases.insert(id("some"), aliased);
    let got = lower_term(
      &mut LowerContext::with_config(config, &mut atoms),
      &var("some"),
    )
    .expect("lowering should succeed");
    assert_eq!(got, CoreTerm::Free(aliased), "the open alias must win");
  }

  /// A name that is NOT in the table keeps falling through to the
  /// `global_atom(single(name))` fallback -- it must NOT pick up some
  /// unrelated constructor. `infer` then reports it as an unbound variable,
  /// which is the behaviour the fix must not weaken: a typo still fails.
  #[test]
  fn test_unknown_name_does_not_pick_up_a_constructor() {
    let mut atoms = AtomTable::new();
    let ctor = atoms.intern(GlobalRef::Local(NamePath::single(id("Ord.ord_gt"))));
    let mut config = LowerConfig::default();
    config.bare_constructors.insert(id("ord_gt"), ctor);
    let got = lower_term(
      &mut LowerContext::with_config(config, &mut atoms),
      &var("ord_nonexistent"),
    )
    .expect("lowering should succeed");
    match got {
      CoreTerm::Free(a) => {
        assert_ne!(
          a, ctor,
          "an unrelated name must not resolve to a constructor"
        );
      }
      other => panic!("expected Free, got {other:?}"),
    }
  }

  // -------------------------------------------------------------------
  // Basic shapes
  // -------------------------------------------------------------------

  #[test]
  fn test_lower_sort_and_hole() {
    assert_eq!(lower(&sort1()), CoreTerm::Sort { level: 1 });
    assert_eq!(lower(&Term::Hole), CoreTerm::Hole);
  }

  #[test]
  fn test_lower_lam_bound_var() {
    // fn a => a
    let term = lam(param(id("a"), sort1()), var("a"));
    let core = lower(&term);
    match core {
      CoreTerm::Lam { dbg, body, .. } => {
        assert_eq!(dbg.as_str(), "a");
        assert_eq!(*body, CoreTerm::Bound(0));
      }
      other => panic!("expected Lam, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_forall_pi_bound_var() {
    // {A : Type} -> A -> A
    let term = forall(param(id("A"), sort1()), pi(var("A"), var("A")));
    let core = lower(&term);
    match core {
      CoreTerm::Forall { dbg, body, .. } => {
        assert_eq!(dbg.as_str(), "A");
        match *body {
          CoreTerm::Pi { arg, ret, .. } => {
            assert_eq!(*arg, CoreTerm::Bound(0));
            // `ret` is one binder deeper than `arg` (Pi always occupies a
            // slot for its return type) — see core_term.rs's depth
            // convention and the matching core_unify.rs fixtures.
            assert_eq!(*ret, CoreTerm::Bound(1));
          }
          other => panic!("expected Pi, got {other:?}"),
        }
      }
      other => panic!("expected Forall, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_dependent_pi_named_arg() {
    // (x : A) -> x  — a dependent Pi whose return type references its own arg
    let term = pi_name(Some(id("x")), var("A"), var("x"));
    let core = lower(&term);
    match core {
      CoreTerm::Pi { dbg, arg, ret, .. } => {
        assert_eq!(dbg.as_str(), "x");
        // `A` isn't locally bound here, so it lowers to a Free atom.
        assert!(matches!(*arg, CoreTerm::Free(_)));
        // `x`, referenced from `ret`, is the Pi's own bound var: Bound(0).
        assert_eq!(*ret, CoreTerm::Bound(0));
      }
      other => panic!("expected Pi, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_app() {
    // f x
    let term = app(var("f"), var("x"));
    let core = lower(&term);
    match core {
      CoreTerm::App { fun, arg } => {
        assert!(matches!(*fun, CoreTerm::Free(_)));
        assert!(matches!(*arg, CoreTerm::Free(_)));
      }
      other => panic!("expected App, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_ctx_is_transparent() {
    use crate::parser::ModuleContext;
    use std::sync::Arc;
    let wrapped = Term::Ctx {
      loc: Default::default(),
      module: Arc::new(ModuleContext::default()),
      term: Box::new(sort1()),
    };
    assert_eq!(lower(&wrapped), CoreTerm::Sort { level: 1 });
  }

  #[test]
  fn test_lower_ann_desugars_to_applied_identity_lam() {
    // `(term : typ)` lowers to `App(Lam{param_typ: typ, body: Bound(0)},
    // term)` — the same "immediately-applied identity function" shape a
    // `let x : T := v in x` uses — rather than discarding `typ` (see
    // `try_resolve_class_method`'s doc comment on why the annotation
    // needs to survive as a real expected-type hint, e.g. for `([] :
    // List I64)`).
    let annotated = Term::Ann {
      term: Box::new(sort1()),
      typ: Box::new(sort0()),
    };
    let CoreTerm::App { fun, arg } = lower(&annotated) else {
      panic!("expected Ann to lower to an App");
    };
    assert_eq!(*arg, CoreTerm::Sort { level: 1 });
    let CoreTerm::Lam {
      param_typ, body, ..
    } = *fun
    else {
      panic!("expected Ann's App to apply a Lam");
    };
    assert_eq!(*param_typ, CoreTerm::Sort { level: 0 });
    assert_eq!(*body, CoreTerm::Bound(0));
  }

  // -------------------------------------------------------------------
  // Scope boundaries: things this increment deliberately doesn't lower
  // -------------------------------------------------------------------

  #[test]
  fn test_lower_quote_is_rejected() {
    let term = Term::Quote {
      term: Box::new(sort1()),
    };
    assert!(matches!(
      lower_term(&mut LowerContext::new(&mut AtomTable::new()), &term),
      Err(LowerError::Unsupported(_))
    ));
  }

  // -------------------------------------------------------------------
  // Global atom identity — the same free reference lowers to the same
  // Atom every time within one pass (required for the unifier to ever
  // treat repeated references as the same variable).
  // -------------------------------------------------------------------

  #[test]
  fn test_repeated_global_reference_shares_one_atom() {
    // f f  (applying a global `f` to itself, as a reference — not
    // meaningful as a real program, just exercises atom sharing)
    let term = app(var("f"), var("f"));
    let core = lower(&term);
    match core {
      CoreTerm::App { fun, arg } => {
        let CoreTerm::Free(a1) = *fun else {
          panic!("expected Free")
        };
        let CoreTerm::Free(a2) = *arg else {
          panic!("expected Free")
        };
        assert_eq!(a1, a2, "same global name must lower to the same atom");
      }
      other => panic!("expected App, got {other:?}"),
    }
  }

  #[test]
  fn test_distinct_globals_get_distinct_atoms() {
    let term = app(var("f"), var("g"));
    let core = lower(&term);
    match core {
      CoreTerm::App { fun, arg } => {
        let CoreTerm::Free(a1) = *fun else {
          panic!("expected Free")
        };
        let CoreTerm::Free(a2) = *arg else {
          panic!("expected Free")
        };
        assert_ne!(a1, a2);
      }
      other => panic!("expected App, got {other:?}"),
    }
  }

  // -------------------------------------------------------------------
  // Alpha-equivalence through a REAL lowering pass (not hand-built
  // CoreTerm, as in core_term.rs's Phase 0 test) — the core promise of
  // this whole redesign, now exercised end-to-end from named `Term`s
  // built the same way the parser itself builds them.
  // -------------------------------------------------------------------

  #[test]
  fn test_alpha_equivalent_foralls_lower_to_equal_core_terms() {
    // {A : Type} -> A -> A   vs   {B : Type} -> B -> B
    let a = forall(param(id("A"), sort1()), pi(var("A"), var("A")));
    let b = forall(param(id("B"), sort1()), pi(var("B"), var("B")));
    assert_ne!(a, b, "the named surface terms differ (sanity check)");
    assert_eq!(
      lower(&a),
      lower(&b),
      "lowered CoreTerms must be alpha-equivalent"
    );
  }

  #[test]
  fn test_two_unrelated_same_named_foralls_lower_independently() {
    // The actual bug this whole effort targets: two *different* generic
    // functions that both happen to name their type parameter "A" must
    // never be conflated. Lowered independently (fresh LowerContext per
    // call, as a real two-def module would be), their CoreTerms may
    // coincide in *shape* (if alpha-equivalent) but any subsequent
    // instantiation (core_unify::instantiate) gives each a fresh,
    // unrelated MetaId — nothing here ties them together by name.
    let generic_to_bool = forall(
      param(id("A"), sort1()),
      pi(var("A"), Term::Sort { level: 0 }),
    );
    let generic_to_self = forall(param(id("A"), sort1()), pi(var("A"), var("A")));
    assert_ne!(
      lower(&generic_to_bool),
      lower(&generic_to_self),
      "different bodies must not be conflated just because both name their param A"
    );
  }

  #[test]
  fn test_lowered_forall_round_trips_through_open_close() {
    // Sanity check that a real lowered Forall composes correctly with
    // core_term's open/close (used pervasively by core_unify).
    let term = forall(param(id("A"), sort1()), pi(var("A"), var("A")));
    let core = lower(&term);
    match core {
      CoreTerm::Forall { typ, body, .. } => {
        let (atom, opened) = open(&body);
        let closed = close(&opened, atom);
        assert_eq!(closed, *body);
        let _ = typ; // just needs to exist / be Sort 1, checked elsewhere
      }
      other => panic!("expected Forall, got {other:?}"),
    }
  }

  // -------------------------------------------------------------------
  // Shadowing: an inner binder reusing an outer binder's name must still
  // resolve occurrences to the correct (innermost) binder by index, not
  // get confused by the name collision — the whole point of this design.
  // -------------------------------------------------------------------

  #[test]
  fn test_shadowed_name_resolves_to_innermost_binder() {
    // fn x => fn x => x   (inner x shadows outer x; body's `x` must be
    // Bound(0), i.e. the INNER binder, not Bound(1)/the outer one)
    let term = lam(
      param(id("x"), sort1()),
      lam(param(id("x"), sort1()), var("x")),
    );
    let core = lower(&term);
    match core {
      CoreTerm::Lam { body, .. } => match *body {
        CoreTerm::Lam { body, .. } => assert_eq!(*body, CoreTerm::Bound(0)),
        other => panic!("expected inner Lam, got {other:?}"),
      },
      other => panic!("expected outer Lam, got {other:?}"),
    }
  }

  // -------------------------------------------------------------------
  // Lit/Con/Match — the extended scope (real .mo files use these
  // pervasively, unlike the earlier Forall/Pi/Lam/App-only increment).
  // -------------------------------------------------------------------

  #[test]
  fn test_lower_num_and_str_literals() {
    use crate::term::{num, str};
    match lower(&num(42)) {
      CoreTerm::Lit(crate::core_term::CoreLit::Num { value, .. }) => assert_eq!(value, 42),
      other => panic!("expected Lit::Num, got {other:?}"),
    }
    match lower(&str("hi")) {
      CoreTerm::Lit(crate::core_term::CoreLit::Str { value }) => assert_eq!(value, "hi"),
      other => panic!("expected Lit::Str, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_if_lowers_all_three_branches() {
    use crate::term::if_term;
    let term = if_term(var("cond"), var("then_val"), var("else_val"));
    match lower(&term) {
      CoreTerm::Lit(crate::core_term::CoreLit::If { cond, then, els }) => {
        assert!(matches!(*cond, CoreTerm::Free(_)));
        assert!(matches!(*then, CoreTerm::Free(_)));
        assert!(matches!(*els, CoreTerm::Free(_)));
      }
      other => panic!("expected Lit::If, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_match_binds_pattern_args_by_index() {
    use crate::term::{case, match_term};
    // match xs { cons a tail => a, empty => x }
    // `x` here is a FREE reference (not one of the pattern args), to
    // confirm pattern binders don't shadow unrelated free names.
    let term = match_term(
      var("xs"),
      vec![
        case(id("cons"), vec![id("a"), id("tail")], var("a")),
        case(id("empty"), vec![], var("x")),
      ],
    );
    match lower(&term) {
      CoreTerm::Lit(crate::core_term::CoreLit::Match { scrutinee, cases }) => {
        assert!(matches!(*scrutinee, CoreTerm::Free(_)));
        assert_eq!(cases.len(), 2);
        // `cons a tail => a`: two pattern args pushed (a, then tail), so
        // `a` (pushed first) is the OUTER one — Bound(1), not Bound(0)
        // (tail, pushed last/innermost, is unused here).
        assert_eq!(cases[0].dbgs.len(), 2);
        assert_eq!(*cases[0].value, CoreTerm::Bound(1));
        // `empty => x`: zero pattern args, `x` isn't a pattern var, so it
        // must resolve to a Free atom, not any Bound index.
        assert_eq!(cases[1].dbgs.len(), 0);
        assert!(matches!(*cases[1].value, CoreTerm::Free(_)));
      }
      other => panic!("expected Lit::Match, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_match_arm_referencing_outer_lambda_binder() {
    use crate::term::{case, match_term};
    // fn x => match x { some y => y, none => x }
    // Confirms a match case body can reference BOTH its own pattern
    // binder and an outer Lam's binder without index confusion.
    let inner_match = match_term(
      var("x"),
      vec![
        case(id("some"), vec![id("y")], var("y")),
        case(id("none"), vec![], var("x")),
      ],
    );
    let term = lam(param(id("x"), sort1()), inner_match);
    match lower(&term) {
      CoreTerm::Lam { body, .. } => match *body {
        CoreTerm::Lit(crate::core_term::CoreLit::Match { scrutinee, cases }) => {
          // scrutinee `x` is the Lam's own bound var.
          assert_eq!(*scrutinee, CoreTerm::Bound(0));
          // `some y => y`: y is its own pattern binder, Bound(0) from
          // inside that case's one-arg block.
          assert_eq!(*cases[0].value, CoreTerm::Bound(0));
          // `none => x`: no pattern args, so `x` refers straight through
          // to the enclosing Lam's binder, Bound(0) (no extra depth).
          assert_eq!(*cases[1].value, CoreTerm::Bound(0));
        }
        other => panic!("expected Lit::Match, got {other:?}"),
      },
      other => panic!("expected Lam, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_constructor_args() {
    use crate::term::constructor;
    let con = constructor(
      id("cons"),
      NamePath::top("List"),
      vec![Some(var("head")), Some(var("tail"))],
    );
    match lower(&Term::Con(con)) {
      CoreTerm::Con(c) => {
        assert_eq!(c.name, id("cons"));
        assert_eq!(c.num_args, 2);
        assert!(matches!(c.args[0], Some(CoreTerm::Free(_))));
        assert!(matches!(c.args[1], Some(CoreTerm::Free(_))));
      }
      other => panic!("expected Con, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_struct_update_base_is_resolved_not_a_name() {
    use crate::Map;
    use crate::term::num;
    let mut fields = Map::new();
    fields.insert(id("x"), num(1));
    let term = Term::Lit {
      value: Literal::StructUpdate {
        base: Box::new(Term::Var {
          name: crate::term::NameRef::Id(id("point")),
        }),
        fields,
      },
    };
    // `point` is a bound Lam parameter, not a global — base must resolve
    // to Bound(0), proving it goes through the same Bound/Free resolution
    // as any other variable occurrence, not stay a bare name.
    let wrapped = lam(param(id("point"), sort1()), term);
    match lower(&wrapped) {
      CoreTerm::Lam { body, .. } => match *body {
        CoreTerm::Lit(crate::core_term::CoreLit::StructUpdate { base, .. }) => {
          assert_eq!(*base, CoreTerm::Bound(0));
        }
        other => panic!("expected Lit::StructUpdate, got {other:?}"),
      },
      other => panic!("expected Lam, got {other:?}"),
    }
  }

  // -------------------------------------------------------------------
  // Dot field access (`a.fi`, `a.fi.fi2`, ...) — see `lower_var`'s
  // `NameRef::P` arm and `lower_field_access_chain`.
  // -------------------------------------------------------------------

  #[test]
  fn test_lower_dotted_path_on_bound_var_becomes_field_access_match() {
    use crate::term::pvar;
    // fn a => a.fi  — `a` is a bound Lam parameter, so `a.fi` must become
    // a bare-form field-pattern match on it, not a global reference.
    let term = lam(param(id("a"), sort1()), pvar(vec!["a", "fi"]));
    match lower(&term) {
      CoreTerm::Lam { body, .. } => match *body {
        CoreTerm::Lit(CoreLit::Match { scrutinee, cases }) => {
          assert_eq!(*scrutinee, CoreTerm::Bound(0));
          assert_eq!(cases.len(), 1);
          let case = &cases[0];
          assert_eq!(case.name, id(""));
          let fp = case.field_pattern.as_ref().expect("field_pattern");
          assert_eq!(fp.fields, vec![(id("fi"), id("fi"))]);
          assert!(fp.rest);
          assert_eq!(*case.value, CoreTerm::Bound(0));
        }
        other => panic!("expected Lit::Match, got {other:?}"),
      },
      other => panic!("expected Lam, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_dotted_path_chain_nests_one_match_per_segment() {
    use crate::term::pvar;
    // fn a => a.fi.fi2  — one nested match per remaining path segment.
    let term = lam(param(id("a"), sort1()), pvar(vec!["a", "fi", "fi2"]));
    match lower(&term) {
      CoreTerm::Lam { body, .. } => match *body {
        CoreTerm::Lit(CoreLit::Match { scrutinee, cases }) => {
          assert_eq!(*scrutinee, CoreTerm::Bound(0));
          let outer = &cases[0];
          let fp = outer.field_pattern.as_ref().expect("field_pattern");
          assert_eq!(fp.fields, vec![(id("fi"), id("fi"))]);
          match &*outer.value {
            CoreTerm::Lit(CoreLit::Match { scrutinee, cases }) => {
              assert_eq!(**scrutinee, CoreTerm::Bound(0));
              let inner = &cases[0];
              let fp = inner.field_pattern.as_ref().expect("field_pattern");
              assert_eq!(fp.fields, vec![(id("fi2"), id("fi2"))]);
              assert_eq!(*inner.value, CoreTerm::Bound(0));
            }
            other => panic!("expected nested Lit::Match, got {other:?}"),
          }
        }
        other => panic!("expected Lit::Match, got {other:?}"),
      },
      other => panic!("expected Lam, got {other:?}"),
    }
  }

  #[test]
  fn test_lower_dotted_path_with_unbound_first_segment_stays_a_global_reference() {
    use crate::term::pvar;
    // `Mod.name` at top level — `Mod` is never locally bound, so this must
    // still resolve as an ordinary qualified global reference, exactly as
    // before this change.
    let term = pvar(vec!["Mod", "name"]);
    match lower(&term) {
      CoreTerm::Free(_) => {}
      other => panic!("expected Free, got {other:?}"),
    }
  }
}
