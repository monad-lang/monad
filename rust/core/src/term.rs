pub mod module;
pub mod mote;
pub mod organize_imports;
#[cfg(test)]
pub mod test;

use crate::{
  Map, Set,
  eval::constraint::check_instance_constraints_with_visiting,
  parser::{ModuleContext, locate::Info},
  term::module::GlobalScope,
  vec_fmt,
};
use std::{
  fmt::Display,
  hash::Hash,
  path::{Component, Path, PathBuf},
  sync::Arc,
};

#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord, Default, serde::Serialize)]
pub struct Location {
  /// Column offset relative to the start of a line (1-indexed).
  pub column: usize,

  /// The line number of the fragment relatively to the input of the
  /// parser. It starts at line 1.
  pub line: u32,
}

impl<X> From<Info<X>> for Location {
  fn from(value: Info<X>) -> Self {
    Location {
      column: value.line_offset,
      line: value.line,
    }
  }
}

#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord, Default, serde::Serialize)]
pub struct SourceRange {
  pub start: Location,
  pub end: Location,
  pub path: Option<PathBuf>,
}

impl SourceRange {
  pub(crate) fn new(start: Location, end: Location) -> Self {
    Self {
      start,
      end,
      path: None,
    }
  }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Identifier(std::sync::Arc<str>);

impl serde::Serialize for Identifier {
  fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(self.as_str())
  }
}

/// Documentation for a declaration (function, type, class, etc.)
/// Wraps a markdown string that documents the declaration.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Documentation {
  pub value: String,
}

impl Documentation {
  pub fn new(value: String) -> Self {
    Documentation { value }
  }
}

impl Identifier {
  pub fn new(s: String) -> Self {
    Identifier(std::sync::Arc::from(s))
  }
  pub fn as_str(&self) -> &str {
    &self.0
  }
  pub fn rename(&self) -> Identifier {
    Identifier(std::sync::Arc::from(format!("{}~", self.0)))
  }
  pub fn to_path(self) -> ModulePath {
    ModulePath::single(self)
  }
  /// Generate a unique identifier with the given prefix.
  /// Uses an atomic counter for thread safety.
  pub fn gensym(prefix: &str) -> Identifier {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT_GENSYM: AtomicU64 = AtomicU64::new(1);
    let id = NEXT_GENSYM.fetch_add(1, Ordering::SeqCst);
    Identifier(std::sync::Arc::from(format!("{prefix}#{id}")))
  }
}

impl From<&str> for Identifier {
  fn from(value: &str) -> Self {
    Identifier(std::sync::Arc::from(value))
  }
}

impl From<String> for Identifier {
  fn from(value: String) -> Self {
    Identifier(std::sync::Arc::from(value))
  }
}

impl From<Identifier> for ModulePath {
  fn from(value: Identifier) -> Self {
    value.to_path()
  }
}

impl Display for Identifier {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "{}", self.0)
  }
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Operator(String);

impl From<&str> for Operator {
  fn from(value: &str) -> Self {
    Operator(value.into())
  }
}

impl Display for Operator {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "{}", self.0)
  }
}

impl Operator {
  pub fn new(s: String) -> Self {
    Operator(s)
  }
  pub fn as_str(&self) -> &str {
    &self.0
  }
}

#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord)]
pub enum NameRef {
  Id(Identifier),
  /// Dotted name path (`x.fun`, `List.cons`) — a NAME, resolved through
  /// scope. Holds ≥ 2 segments; a 1-segment path normalizes to `Id` at
  /// parse time.
  Np(NamePath),
  /// Module-qualified reference (`std::list::List.cons`) — the module
  /// half `::`-joined, the name half `.`-joined. Always lowers to a
  /// global atom, never a field chain.
  Qn(Box<QualifiedName>),
  Op(Operator),
  Macro(Identifier),
  Index(usize),
}

impl NameRef {
  pub fn is_name(&self) -> bool {
    matches!(self, Id(_) | NameRef::Np(_) | NameRef::Qn(_))
  }
  pub fn as_id(&self) -> Option<&Identifier> {
    match self {
      Id(id) => Some(id),
      _ => None,
    }
  }

  /// The name half of a non-module-qualified reference (`Id`/`Np`).
  /// `Qn` has no single name path — use [`to_qualified`](Self::to_qualified).
  pub fn to_name_path(&self) -> Option<NamePath> {
    match self {
      NameRef::Np(path) => Some(path.clone()),
      Id(identifier) => Some(NamePath::single(identifier.clone())),
      NameRef::Macro(identifier) => Some(NamePath::single(identifier.clone())),
      _ => None,
    }
  }

  pub fn to_qualified(&self) -> Option<&QualifiedName> {
    match self {
      NameRef::Qn(q) => Some(q),
      _ => None,
    }
  }

  /// Do two references name the same thing, as written?
  ///
  /// Comparing `to_name_path()` directly is WRONG for a `Qn`, whose name
  /// path is `None`: two DISTINCT qualified names both yield `None` and
  /// so compare equal. A `Qn` is only ever equal to an identical `Qn` --
  /// `std::list::List` and a bare `List` are different references until
  /// scope resolution maps them onto one def, which is not this
  /// function's job.
  pub fn same_ref(&self, other: &NameRef) -> bool {
    match (self, other) {
      (NameRef::Qn(a), NameRef::Qn(b)) => a == b,
      (NameRef::Qn(_), _) | (_, NameRef::Qn(_)) => false,
      // Guarded on SELF only, matching the code this replaced. The
      // asymmetry is deliberate: `to_name_path()` is `Some` for `Macro`
      // too, so an `Np` can equal a `Macro` of the same spelling.
      // Requiring `other.is_name()` as well would quietly narrow that,
      // and macro expansion is not guaranteed to have run everywhere
      // these comparisons are reached.
      (a, b) if a.is_name() => a.to_name_path() == b.to_name_path(),
      (a, b) => a == b,
    }
  }

  pub fn is_id(&self) -> bool {
    matches!(self, Id(_))
  }

  pub fn is_macro(&self) -> bool {
    matches!(self, NameRef::Macro(_))
  }
}

impl From<NamePath> for NameRef {
  fn from(value: NamePath) -> Self {
    NameRef::Np(value)
  }
}
impl From<QualifiedName> for NameRef {
  fn from(value: QualifiedName) -> Self {
    NameRef::Qn(Box::new(value))
  }
}
impl From<Operator> for NameRef {
  fn from(value: Operator) -> Self {
    NameRef::Op(value)
  }
}
impl From<Identifier> for NameRef {
  fn from(value: Identifier) -> Self {
    NameRef::Id(value)
  }
}

use NameRef::Id;

impl Display for NameRef {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      NameRef::Id(identifier) => write!(f, "{}", identifier),
      NameRef::Op(op) => write!(f, "({op})"),
      NameRef::Macro(identifier) => write!(f, "{}!", identifier),
      NameRef::Index(i) => write!(f, "#{i}"),
      NameRef::Np(path) => write!(f, "{path}"),
      NameRef::Qn(q) => write!(f, "{q}"),
    }
  }
}

pub fn id(s: &str) -> Identifier {
  Identifier::from(s)
}
pub fn mpt(s: &str) -> ModulePath {
  ModulePath::top(s)
}

pub fn sort_u(level: u64) -> Term {
  Term::Sort { level }
}

pub fn sort0() -> Term {
  Term::Sort { level: 0 }
}

pub fn sort1() -> Term {
  Term::Sort { level: 1 }
}

pub fn pi_var(name: Identifier, arg: Term, ret: Term) -> Term {
  Term::Pi {
    arg_name: Some(name),
    arg: Box::new(arg),
    ret: Box::new(ret),
  }
}

pub fn type_count_args(typ: &Term) -> u8 {
  let mut args = 0;
  let mut t = typ;
  while let Pi {
    arg: _,
    ret,
    arg_name: _,
    ..
  } = t
  {
    t = ret;
    args += 1;
  }
  args
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeConstraint {
  class: NamePath,
  vars: Vec<Identifier>,
}

impl Display for TypeConstraint {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "{}", self.class)
  }
}

impl TypeConstraint {
  pub fn vars(&self) -> &Vec<Identifier> {
    &self.vars
  }
  pub fn class(&self) -> &NamePath {
    &self.class
  }
  /// Get the concrete type for this constraint's first var from a substitution map.
  /// For `[Add A]` with `subst {A → I64}`, returns `Some(I64)`.
  pub fn resolve_type(&self, subst: &Map<Identifier, Term>) -> Option<Term> {
    self.vars.first().and_then(|v| subst.get(v).cloned())
  }
}

pub fn type_constraint(class: NamePath, vars: Vec<Identifier>) -> TypeConstraint {
  TypeConstraint { class, vars }
}

#[derive(Debug, Clone, PartialEq)]
pub struct StructField {
  name: Identifier,
  typ: Term,
  default_value: Option<Term>,
}

pub fn stru_field(name: Identifier, typ: Term, default_value: Option<Term>) -> StructField {
  StructField {
    name,
    typ,
    default_value,
  }
}

/// Converts a parsed struct-literal-shaped field into an ordinary
/// `Param`, keeping its default value -- used by `plans/implementations/
/// named-field-construction.md`'s Phase 3 `def`-param brace-declaration
/// convenience (`def name {x : T := default, ...} : RT := body`, parsed
/// via the same `struct_inner_parser` a `struct` declaration's own body
/// uses). Deliberately UNLIKE `stru()`'s own struct-field-to-constructor-
/// param conversion just below (which discards `default_value`, since a
/// struct's own default mechanism lives separately on `Inductive.
/// defaults`, not `Param.default`) -- an ordinary `def`'s params have no
/// such separate mechanism, so `Param.default` is the only place a
/// brace-declared param's default can live, and this plan's own named-
/// call resolution (`core_check_module.rs`'s `register_def_params`)
/// reads it from exactly there.
pub fn stru_field_to_def_param(f: StructField) -> Param {
  Param {
    name: f.name,
    typ: Box::new(f.typ),
    default: f.default_value.map(Box::new),
    attrs: Vec::new(),
  }
}

/// Converts a brace-declared `type` constructor's field list
/// (`circle { radius : F64 }`, parsed via the same `struct_inner_parser`
/// a `struct` declaration's own body uses) into an ordinary constructor
/// `Param` list -- `plans/implementations/struct-field-destructuring.md`'s
/// Phase 0. Same field-name/type mapping as `stru()`'s own
/// struct-field-to-constructor-param conversion just above (`stru()`,
/// this file), but UNLIKE `stru_field_to_def_param` (immediately above,
/// which keeps a field's default for `def`-brace-params), a `:= default`
/// here is rejected outright: an ordinary `type` constructor is only
/// ever invoked through plain application (`circle 5.0`), never
/// struct-literal syntax, so a default value in this position would be
/// silently dead code -- better to error than accept something that does
/// nothing. Returns the offending field's name in `Err` on the first
/// `default_value` found; the caller (`constructor_parser`,
/// `core/src/parser.rs`) wraps this into a `nom::Err::Failure`.
pub fn fields_to_cons_params(fields: Vec<StructField>) -> Result<Vec<Param>, Identifier> {
  fields
    .into_iter()
    .map(|f| {
      if f.default_value.is_some() {
        Err(f.name.clone())
      } else {
        Ok(param(f.name, f.typ))
      }
    })
    .collect()
}

fn inductive_term(name: NamePath, params: Vec<Param>) -> Term {
  let mut term = mpvar(name);
  if !params.is_empty() {
    term = lams(params, term);
  }
  term
}

pub fn stru(
  name: NamePath,
  constraints: Vec<TypeConstraint>,
  params: Vec<Param>,
  fields: Vec<StructField>,
  attributes: Vec<Attribute>,
) -> Inductive {
  let typ = params_to_inductive_type(&params, sort1());
  let defaults: Map<Identifier, Term> = fields
    .iter()
    .filter_map(|d| d.default_value.clone().map(|v| (d.name.clone(), v)))
    .collect();
  let con_params: Vec<Param> = fields.into_iter().map(|d| param(d.name, d.typ)).collect();
  let struct_type = mpvar(name.clone());
  let con_typ = if con_params.is_empty() {
    struct_type.clone()
  } else {
    pi_typs(
      con_params.iter().map(|p| *p.typ.clone()).collect(),
      struct_type.clone(),
    )
  };
  let constructors = vec![induct_constructor(
    name.clone(),
    id("mk"),
    con_typ,
    con_params,
  )];
  let term = inductive_term(name.clone(), params.clone());
  Inductive {
    name,
    params,
    constructors,
    constraints,
    typ,
    variant: InductiveVariant::Struct,
    term,
    attributes,
    defaults,
    method_constraints: Map::new(),
    vis: Visibility::default(),
  }
}

#[derive(Debug, Clone, PartialEq)]
pub struct InductConstructor {
  inductive_name: NamePath,
  name: NamePath,
  term: Term,
  pub(crate) typ: Term,
  pub(crate) params: Vec<Param>,
}

impl Named for InductConstructor {
  fn name(&self) -> &NamePath {
    &self.name
  }
}

impl InductConstructor {
  pub fn typ(&self) -> &Term {
    &self.typ
  }
  pub fn term(&self) -> &Term {
    &self.term
  }
  pub fn set_term(&mut self, term: Term) {
    self.term = term;
  }
  pub fn params(&self) -> &Vec<Param> {
    &self.params
  }
  pub fn inductive_name(&self) -> &NamePath {
    &self.inductive_name
  }
}

pub fn induct_constructor(
  inductive_name: NamePath,
  name: Identifier,
  typ: Term,
  params: Vec<Param>,
) -> InductConstructor {
  let num_args = params.len();
  let mut term = Term::Con(Constructor {
    typ_name: inductive_name.clone(),
    args: std::iter::repeat_n(None, num_args).collect(),
    name: name.clone(),
    num_args,
  });
  if !params.is_empty() {
    term = lam_indecies(params.clone(), term);
  }
  let name = inductive_name.clone().append(vec![name]);
  InductConstructor {
    inductive_name,
    name,
    term,
    typ,
    params,
  }
}

fn params_to_inductive_type(params: &[Param], typ: Term) -> Term {
  // NAMED binders, not `pi_typs`'s anonymous ones: an inductive's own later
  // parameter type can depend on an earlier parameter, exactly like a def's
  // (e.g. `Sigma (A : Sort u) (B : A -> Sort v)`). `lower_core.rs` pushes a
  // `Pi`'s `arg_name` into scope before lowering its codomain, so an
  // anonymous binder leaves the dependency unresolved (a `Hole`), which made
  // a generic application of such an inductive untypable in a def body.
  // Mirrors `pi_named`'s use in the def-param desugaring.
  params.iter().rev().fold(typ, |acc, p| {
    pi_named(p.name.clone(), p.typ.to_owned().replace_hole(sort1), acc)
  })
}

pub fn inductive(
  name: NamePath,
  constraints: Vec<TypeConstraint>,
  params: Vec<Param>,
  typ: Term,
  constructors: Vec<InductConstructor>,
  attributes: Vec<Attribute>,
) -> Inductive {
  let typ = params_to_inductive_type(&params, typ.replace_hole(sort1));

  let term = inductive_term(name.clone(), params.clone());
  Inductive {
    variant: InductiveVariant::Generic,
    name,
    constraints,
    params,
    typ,
    constructors,
    term,
    attributes,
    defaults: Map::new(),
    method_constraints: Map::new(),
    vis: Visibility::default(),
  }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ClassDef {
  pub(crate) name: Identifier,
  pub(crate) typ: Term,
  pub default: Option<Term>,
  pub constraints: Vec<TypeConstraint>,
  pub doc: Option<Documentation>,
  pub attributes: Vec<Attribute>,
}

pub fn class_def(
  name: Identifier,
  typ: Term,
  default: Option<Term>,
  constraints: Vec<TypeConstraint>,
  attributes: Vec<Attribute>,
  doc: Option<Documentation>,
) -> ClassDef {
  ClassDef {
    name,
    typ,
    default,
    constraints,
    doc,
    attributes,
  }
}

pub fn class(
  name: NamePath,
  constraints: Vec<TypeConstraint>,
  params: Vec<Param>,
  defs: Vec<ClassDef>,
  attributes: Vec<Attribute>,
  sort: Option<Term>,
) -> Inductive {
  let typ = params_to_inductive_type(&params, sort.unwrap_or_else(sort1).replace_hole(sort1));
  let con_typs = defs.iter().map(|d| d.typ.clone()).collect();
  let method_constraints: Map<Identifier, Vec<TypeConstraint>> = defs
    .iter()
    .filter(|d| !d.constraints.is_empty())
    .map(|d| (d.name.clone(), d.constraints.clone()))
    .collect();
  let con_params = defs
    .into_iter()
    .map(|d| param_with_default(d.name, d.typ, d.default))
    .collect();
  let constructor = induct_constructor(
    name.clone(),
    name.last().clone(),
    pi_typs(con_typs, mpvar(name.clone())),
    con_params,
  );
  let constructors = vec![constructor];
  let term = inductive_term(name.clone(), params.clone());
  Inductive {
    variant: InductiveVariant::Class,
    name,
    params,
    constructors,
    constraints,
    typ,
    term,
    attributes,
    defaults: Map::new(),
    method_constraints,
    vis: Visibility::default(),
  }
}

/// Visibility of a declaration.
///
/// `priv` is enforced immediately (module boundaries already exist); the
/// distinction between `pub` and the default `PackagePrivate` is a no-op
/// until a package system exists — see `visibility-declarations.md`. `use`
/// stays binary (`Use.public: bool`) and does not use this type; `priv`
/// does not apply to `use`/`open`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum Visibility {
  Pub,
  Priv,
  #[default]
  PackagePrivate,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Instance {
  name: NamePath,
  pub(crate) class_name: NamePath,
  pub(crate) constraints: Vec<TypeConstraint>,
  pub(crate) params: Vec<Param>,
  pub(crate) args: Vec<Term>,
  pub(crate) impls_map: Map<Identifier, Def>,
  cons: Constructor,
  typ: Term,
  pub attributes: Vec<Attribute>,
  pub(crate) vis: Visibility,
}

impl Instance {
  pub fn name(&self) -> &NamePath {
    &self.name
  }
  pub fn as_constructor(&self) -> &Constructor {
    &self.cons
  }

  /// Check instance if match the InstanceKey
  pub fn matches(
    &self,
    key: &InstanceKey,
    class: &Inductive,
    global: &GlobalScope,
    visiting: &mut Set<String>,
  ) -> bool {
    if key.args.len() != self.args.len() {
      return false;
    }
    // Track substitutions for instance type parameters
    let mut subst: Map<Identifier, Term> = Map::new();
    let matches_key = key.args.iter().all(|key_arg| {
      if let Some((index, _c_param)) = class
        .params
        .iter()
        .enumerate()
        .find(|(_i, c_param)| c_param.name == key_arg.name)
      {
        let arg = self
          .args
          .get(index)
          .expect("instance args did not match class");
        // If the instance arg is a type variable, use substitution-based matching.
        // Check if the arg name matches a class param OR an instance param.
        // This handles both explicit {A : Type} params and implicit type variables
        // from bridge instances like `instance [C A] Class A`.
        let is_subst_var = if let Term::Var {
          name: NameRef::Id(id),
        } = arg
        {
          class.params.iter().any(|p| p.name == *id) || self.params.iter().any(|p| p.name == *id)
        } else {
          false
        };
        if is_subst_var {
          let id = match arg {
            Term::Var {
              name: NameRef::Id(id),
            } => id,
            _ => unreachable!(),
          };
          if let Some(bound) = subst.get(id) {
            *bound == *key_arg.typ.as_ref()
          } else {
            subst.insert(id.clone(), key_arg.typ.as_ref().clone());
            true
          }
        } else {
          compare_instance_term(arg, &key_arg.typ, &class.params, &self.params, &mut subst)
        }
      } else {
        true // irrelevant
      }
    });
    if !matches_key {
      return false;
    }

    // Check that all instance constraints are satisfiable
    if self.constraints.is_empty() {
      return true;
    }

    check_instance_constraints_with_visiting(global, self, key, class, visiting)
  }
}

/// Recursively compare an instance arg term with a key arg term.
/// Handles App chains and type variable substitution.
fn compare_instance_term(
  instance_term: &Term,
  key_term: &Term,
  class_params: &[Param],
  instance_params: &[Param],
  subst: &mut Map<Identifier, Term>,
) -> bool {
  match (instance_term, key_term) {
    (Term::Ctx { term: t1, .. }, _) => {
      compare_instance_term(t1, key_term, class_params, instance_params, subst)
    }
    (_, Term::Ctx { term: t2, .. }) => {
      compare_instance_term(instance_term, t2, class_params, instance_params, subst)
    }
    (Term::App { fun: f1, arg: a1 }, Term::App { fun: f2, arg: a2 }) => {
      compare_instance_term(f1, f2, class_params, instance_params, subst)
        && compare_instance_term(a1, a2, class_params, instance_params, subst)
    }
    (
      Term::Var {
        name: NameRef::Id(id),
      },
      _,
    ) if class_params.iter().any(|p| p.name == *id)
      || instance_params.iter().any(|p| p.name == *id) =>
    {
      let id = id.clone();
      if let Some(bound) = subst.get(&id) {
        let bound = bound.clone();
        compare_instance_term(&bound, key_term, class_params, instance_params, subst)
      } else {
        subst.insert(id, key_term.clone());
        true
      }
    }
    (Term::Var { name: n1 }, Term::Var { name: n2 }) => n1.same_ref(n2),
    _ => instance_term == key_term,
  }
}

pub fn instance(
  name: Option<NamePath>,
  class_name: NamePath,
  constraints: Vec<TypeConstraint>,
  params: Vec<Param>,
  args: Vec<Term>,
  impls: Vec<Def>,
  attributes: Vec<Attribute>,
) -> Instance {
  let num_args = impls.len();
  let impls_map = impls
    .iter()
    .map(|d| (d.name.last().clone(), d.clone()))
    .collect();

  let typ = apps(mpvar(class_name.clone()), args.clone());
  let name = name.unwrap_or_else(|| {
    NamePath::top(&format!(
      "instance-{}-{}",
      class_name,
      args
        .iter()
        .map(|a| format!("{a}"))
        .collect::<Vec<String>>()
        .join("-")
    ))
  });
  let cons = Constructor {
    name: class_name.last().clone(),
    typ_name: class_name.clone(),
    num_args,
    args: impls.iter().map(|def| Some(def.term.clone())).collect(),
  };
  Instance {
    name,
    class_name,
    args,
    cons,
    impls_map,
    constraints,
    params,
    typ,
    attributes,
    vis: Visibility::default(),
  }
}

impl Typed for Instance {
  fn typ(&self) -> &Term {
    &self.typ
  }
}

#[derive(Clone, Debug, PartialEq)]
pub enum InductiveVariant {
  Struct,
  Class,
  Generic,
}

/// Inductive type
#[derive(Clone, Debug, PartialEq)]
pub struct Inductive {
  variant: InductiveVariant,
  name: NamePath,
  pub(crate) constraints: Vec<TypeConstraint>,
  pub(crate) params: Vec<Param>,
  term: Term,
  typ: Term,
  pub(crate) constructors: Vec<InductConstructor>,
  pub attributes: Vec<Attribute>,
  pub defaults: Map<Identifier, Term>,
  pub method_constraints: Map<Identifier, Vec<TypeConstraint>>,
  pub(crate) vis: Visibility,
}

pub trait AsVarRef {
  fn as_var_ref<'a>(&'a self) -> VarRef<'a>;
}

impl Typed for Inductive {
  fn typ(&self) -> &Term {
    &self.typ
  }
}
impl Inductive {
  pub fn find_cons(&self, id: &Identifier) -> Option<&InductConstructor> {
    self.constructors.iter().find(|c| c.name.last() == id)
  }
  pub fn method_constraints_for(&self, method: &Identifier) -> Option<&Vec<TypeConstraint>> {
    self.method_constraints.get(method)
  }
  pub fn params(&self) -> &Vec<Param> {
    &self.params
  }
  pub fn variant(&self) -> &InductiveVariant {
    &self.variant
  }
  pub fn constructors(&self) -> &Vec<InductConstructor> {
    &self.constructors
  }
  /// Whether this type carries a given attribute, e.g. `has_attr("derive_cli")`
  /// for `#[derive_cli] type Command { ... }`. Mirrors `Def::has_test_attr`.
  pub fn has_attr(&self, name: &str) -> bool {
    self.attributes.iter().any(|a| a.name.as_str() == name)
  }
}

pub trait Named {
  fn name(&self) -> &NamePath;
}

impl Named for Inductive {
  fn name(&self) -> &NamePath {
    &self.name
  }
}

#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord)]
pub enum Par {
  P(Param),             // explicit param
  I { typ: Box<Term> }, // implicit param
}

impl Par {
  pub fn typ(&self) -> &Term {
    match self {
      Par::P(param) => &param.typ,
      Par::I { typ, .. } => typ,
    }
  }

  pub fn with_type(&self, typ: Term) -> Par {
    use Par::*;
    match self {
      P(param_) => P(param(param_.name.clone(), *param_.typ.clone())),
      I { typ: _ } => I { typ: Box::new(typ) },
    }
  }
}

impl Display for Par {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      Par::P(p) => write!(f, "{p}"),
      Par::I { typ, .. } => write!(f, "(' : {typ})"),
    }
  }
}
#[derive(Debug, Clone)]
pub struct Param {
  pub name: Identifier,
  pub typ: Box<Term>,
  pub default: Option<Box<Term>>, // Default value for class parameters (:= syntax)
  /// Per-parameter attributes, e.g. `#[arg]` on a constructor field for
  /// `#[derive_cli]` generation (see `motes/clap/src/args.mo`'s `derive_cli_meta`,
  /// reflected into a `FieldInfo.attrs` list — `core/src/eval/meta_reflect.rs`).
  /// Purely additional metadata: excluded from equality/hashing/ordering below,
  /// which stay structural over name/type/default — mirroring
  /// `Attribute`'s own `PartialEq`, which likewise ignores provenance.
  pub attrs: Vec<Attribute>,
}

/// Structural equality over name/type/default only — `attrs` is
/// metadata, not part of a param's identity (see the field doc above).
impl PartialEq for Param {
  fn eq(&self, other: &Self) -> bool {
    self.name == other.name && self.typ == other.typ && self.default == other.default
  }
}
impl Eq for Param {}

impl std::hash::Hash for Param {
  fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
    self.name.hash(state);
    self.typ.hash(state);
    self.default.hash(state);
  }
}

impl PartialOrd for Param {
  fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
    Some(self.cmp(other))
  }
}
impl Ord for Param {
  fn cmp(&self, other: &Self) -> std::cmp::Ordering {
    (&self.name, &self.typ, &self.default).cmp(&(&other.name, &other.typ, &other.default))
  }
}

impl Typed for Param {
  fn typ(&self) -> &Term {
    &self.typ
  }
}

impl Display for Param {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    if self.typ.is_known() {
      if let Some(ref default) = self.default {
        write!(f, "({} : {} := {})", self.name, self.typ, default)
      } else {
        write!(f, "({} : {})", self.name, self.typ)
      }
    } else {
      write!(f, "{}", self.name)
    }
  }
}

pub fn par(s: &str) -> Param {
  param(id(s), Hole)
}

pub fn param(name: Identifier, typ: Term) -> Param {
  Param {
    name,
    typ: Box::new(typ),
    default: None,
    attrs: Vec::new(),
  }
}

pub fn param_with_default(name: Identifier, typ: Term, default: Option<Term>) -> Param {
  Param {
    name,
    typ: Box::new(typ),
    default: default.map(Box::new),
    attrs: Vec::new(),
  }
}

/// Attach parsed `#[...]` attributes to an already-built param — used by
/// `cons_param` to record `#[arg]` etc. on constructor fields.
pub fn param_with_attrs(mut p: Param, attrs: Vec<Attribute>) -> Param {
  p.attrs = attrs;
  p
}

pub fn dpar(s: &str, typ: Term) -> Param {
  param(id(s), typ)
}

pub fn ivar(name: Identifier) -> Term {
  Var {
    name: NameRef::Id(name),
  }
}
pub fn mpv(s: &str) -> Term {
  mpvar(NamePath::top(s))
}

pub fn typ(s: &str) -> Term {
  ivar(id(s))
}

pub fn forall(param: Param, body: Term) -> Term {
  assert!(
    param.typ.is_known(),
    "Holes not allowed in implicit arguments"
  );
  Forall {
    name: param.name,
    typ: param.typ,
    body: Box::new(body),
  }
}

pub fn foralls(params: Vec<Param>, mut body: Term) -> Term {
  for param in params.into_iter().rev() {
    body = forall(param, body);
  }
  body
}

pub fn pi_typs(typs: Vec<Term>, last: Term) -> Term {
  let mut res = last;
  for typ in typs.into_iter().rev() {
    res = pi(typ, res);
  }
  res
}

pub fn pi(arg: Term, ret: Term) -> Term {
  Term::Pi {
    arg_name: None,
    arg: Box::new(arg),
    ret: Box::new(ret),
  }
}

/// `pi`, but threads the parameter's real name through as `arg_name` —
/// needed so a LATER parameter's type can refer to an EARLIER one by name
/// (e.g. `def f (A : Type) (a : A) : ...`). `lower_core.rs`'s `Term::Pi`
/// lowering arm pushes `arg_name` into scope before lowering `ret`,
/// exactly like `Term::Forall`'s `name` already does for implicit
/// parameters — `pi`'s `arg_name: None` leaves nothing to push, so a
/// later param's type-level reference to an earlier one falls through to
/// free-name resolution instead of a `Bound` reference, independently
/// (and inconsistently) on the type side vs. the body's own `Term::Lam`
/// chain (which DOES carry real names) — see `def_param_names`'s doc
/// comment for the historical context, and
/// `plans/implementations/evaluator-recursion-and-eq-rec-followup.md`
/// (Part 3, Fix A) for the bug this fixes.
pub fn pi_named(name: Identifier, arg: Term, ret: Term) -> Term {
  Term::Pi {
    arg_name: Some(name),
    arg: Box::new(arg),
    ret: Box::new(ret),
  }
}
pub fn pi_name(arg_name: Option<Identifier>, arg: Term, ret: Term) -> Term {
  Term::Pi {
    arg_name,
    arg: Box::new(arg),
    ret: Box::new(ret),
  }
}

pub fn app2(s: &str, s2: &str) -> Term {
  app(var(s), var(s2))
}
/// One `{ field, other := binder, .. }` pattern -- `plans/implementations/
/// struct-field-destructuring.md`. `fields` is `(field_name, binder)` in
/// the order written; `binder == field_name` when punned (`{ x }`).
/// `rest` is `true` when a trailing `..` is present (unlisted fields are
/// discarded, not brought into scope) -- without it, every named field of
/// the resolved constructor must be listed (checked at elaboration time,
/// once the constructor's real field list is known; the parser has no
/// such list to validate against, same reason struct-literal field order
/// is resolved at type-check time, not parse time).
#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord)]
pub struct FieldPattern {
  pub fields: Vec<(Identifier, Identifier)>,
  pub rest: bool,
}

#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord)]
pub struct MatchCase {
  pub(crate) name: Identifier,
  pub(crate) args: Vec<Identifier>,
  /// `Some` only pre-elaboration: a `{ ... }`/`ConsName { ... }` pattern
  /// written by the user, not yet resolved against a real constructor's
  /// field order. Elaboration (`core_check.rs`) resolves this into
  /// ordinary `args`, in declared-field order, and clears it back to
  /// `None` -- so every OTHER consumer of `MatchCase` (`eval.rs`,
  /// `lower.rs`, `eval/termination.rs`) only ever sees `None` here and
  /// needs no changes.
  pub(crate) field_pattern: Option<FieldPattern>,
  /// The constructor's written OWNER (`a::AType` from `a::AType.mk`), when
  /// the source qualified the pattern. Mirrors the self-hosted
  /// `MatchCase.typ_name`.
  ///
  /// Load-bearing for two modules that declare the same type name: the
  /// bare constructor is identical (`mk`) in both, so without the owner a
  /// `match` has nothing to pick the right inductive by and falls into the
  /// whole-closure constructor-name scan.
  pub(crate) typ_name: Option<NamePath>,
  pub(crate) value: Box<Term>,
}

impl Display for MatchCase {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    if let Some(fp) = &self.field_pattern {
      let fields = fp
        .fields
        .iter()
        .map(|(name, binder)| {
          if name == binder {
            name.as_str().to_string()
          } else {
            format!("{} := {}", name, binder)
          }
        })
        .chain(fp.rest.then(|| "..".to_string()))
        .collect::<Vec<String>>()
        .join(", ");
      let name = if self.name.as_str().is_empty() {
        String::new()
      } else {
        format!("{} ", self.name)
      };
      write!(f, "{}{{ {} }} => {}", name, fields, self.value)
    } else {
      let args = self
        .args
        .iter()
        .map(|i| i.as_str())
        .collect::<Vec<&str>>()
        .join(" ");
      write!(f, "{} {} => {}", self.name, args, self.value)
    }
  }
}
pub fn case(name: Identifier, args: Vec<Identifier>, value: Term) -> MatchCase {
  MatchCase {
    name,
    args,
    field_pattern: None,
    typ_name: None,
    value: Box::new(value),
  }
}

/// `case`, plus the constructor's written owner (`a::AType` from
/// `a::AType.mk`). See `MatchCase.typ_name` for why the owner matters.
pub fn case_owned(
  name: Identifier,
  args: Vec<Identifier>,
  typ_name: Option<NamePath>,
  value: Term,
) -> MatchCase {
  MatchCase {
    name,
    args,
    field_pattern: None,
    typ_name,
    value: Box::new(value),
  }
}

pub fn case_with_field_pattern(
  name: Identifier,
  field_pattern: FieldPattern,
  value: Term,
) -> MatchCase {
  MatchCase {
    name,
    args: Vec::new(),
    field_pattern: Some(field_pattern),
    typ_name: None,
    value: Box::new(value),
  }
}

pub fn case_with_field_pattern_owned(
  name: Identifier,
  field_pattern: FieldPattern,
  typ_name: Option<NamePath>,
  value: Term,
) -> MatchCase {
  MatchCase {
    name,
    args: Vec::new(),
    field_pattern: Some(field_pattern),
    typ_name,
    value: Box::new(value),
  }
}

/// Like `case`, but preserves an existing `field_pattern` through a
/// tree-rewrite that otherwise reconstructs a `MatchCase` unchanged
/// (macro expansion's `expand_term`/`resolve_quote`/`rename_macro_var`/
/// `alpha_rename_body`/`subst_macro`, `core/src/eval/macro_expand.rs` --
/// every one of these previously rebuilt each case via `case(c.name,
/// c.args, value)`, which silently dropped `c.field_pattern` back to
/// `None`, corrupting an unresolved `{ x, y } => ...` case into a
/// zero-arg positional one before this plan's own elaboration pass ever
/// got to see it).
pub fn case_with_optional_field_pattern(
  name: Identifier,
  args: Vec<Identifier>,
  field_pattern: Option<FieldPattern>,
  value: Term,
) -> MatchCase {
  MatchCase {
    name,
    args,
    field_pattern,
    typ_name: None,
    value: Box::new(value),
  }
}

#[derive(Debug, Clone, Copy, PartialEq, Hash, Eq, PartialOrd, Ord)]
pub enum NumSuffix {
  I8,
  I16,
  I32,
  I64,
  U8,
  U16,
  U32,
  U64,
  F32,
  F64,
}

impl NumSuffix {
  pub fn type_name(&self) -> &'static str {
    match self {
      NumSuffix::I8 => "I8",
      NumSuffix::I16 => "I16",
      NumSuffix::I32 => "I32",
      NumSuffix::I64 => "I64",
      NumSuffix::U8 => "U8",
      NumSuffix::U16 => "U16",
      NumSuffix::U32 => "U32",
      NumSuffix::U64 => "U64",
      NumSuffix::F32 => "F32",
      NumSuffix::F64 => "F64",
    }
  }

  pub fn is_float(&self) -> bool {
    matches!(self, NumSuffix::F32 | NumSuffix::F64)
  }

  pub fn is_int(&self) -> bool {
    !self.is_float()
  }

  pub fn from_suffix(s: &str) -> Option<NumSuffix> {
    match s {
      "i8" => Some(NumSuffix::I8),
      "i16" => Some(NumSuffix::I16),
      "i32" => Some(NumSuffix::I32),
      "i64" => Some(NumSuffix::I64),
      "u8" => Some(NumSuffix::U8),
      "u16" => Some(NumSuffix::U16),
      "u32" => Some(NumSuffix::U32),
      "u64" => Some(NumSuffix::U64),
      "f32" => Some(NumSuffix::F32),
      "f64" => Some(NumSuffix::F64),
      _ => None,
    }
  }
}

#[derive(Debug, Clone, Copy)]
pub struct F64Wrap(pub f64);

impl PartialEq for F64Wrap {
  fn eq(&self, other: &Self) -> bool {
    self.0.to_bits() == other.0.to_bits()
  }
}

impl Eq for F64Wrap {}

impl std::hash::Hash for F64Wrap {
  fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
    self.0.to_bits().hash(state)
  }
}

impl PartialOrd for F64Wrap {
  fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
    Some(self.cmp(other))
  }
}

impl Ord for F64Wrap {
  fn cmp(&self, other: &Self) -> std::cmp::Ordering {
    self.0.to_bits().cmp(&other.0.to_bits())
  }
}

#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord)]
pub enum Literal {
  Str {
    value: String,
  },
  Char {
    value: char,
  },
  Num {
    value: i64,
    suffix: NumSuffix,
  },
  Float {
    value: F64Wrap,
    suffix: NumSuffix,
  },
  Match {
    value: Box<Term>,
    cases: Vec<MatchCase>,
  },
  // TODO remove and use only match
  If {
    value: Box<Term>,
    then: Box<Term>,
    els: Box<Term>,
  },
  StructLit {
    fields: Map<Identifier, Term>,
    /// Optional explicit annotation of which struct this literal builds:
    /// `{ x := 1, y := 2 : Point }`. Lets the checker resolve the struct
    /// name directly, the same way an ordinary `(expr : Type)` ascription
    /// would, without depending on an ambient expected type from context
    /// (which a struct literal doesn't always have — e.g. passed to a
    /// generic function, or returned from a branch that isn't itself
    /// annotated) — scoped inside the literal's own braces since wrapping
    /// the whole `{ ... }` in parens reads awkwardly.
    type_name: Option<Box<Term>>,
  },
  StructUpdate {
    /// The struct being updated. A `Term`, not an `Identifier`: the base
    /// may be any parenthesized expression (`{ (Response::ok_text msg)
    /// with status := 400 }`), which is the only way a call result can
    /// appear in that position. It was a bare name until 2026-10-05, and
    /// the parser could therefore accept nothing else.
    base: Box<Term>,
    fields: Map<Identifier, Term>,
  },
  /// Runtime term value (produced by eval of Quote)
  Term(Box<Term>),
  /// Opaque handle to a runtime object (Fiber, Channel, Mutex, etc.)
  Foreign(u64),
}

pub fn match_term(value: Term, cases: Vec<MatchCase>) -> Term {
  Term::Lit {
    value: Literal::Match {
      value: Box::new(value),
      cases,
    },
  }
}
pub fn if_term(value: Term, then: Term, els: Term) -> Term {
  Term::Lit {
    value: Literal::If {
      value: Box::new(value),
      then: Box::new(then),
      els: Box::new(els),
    },
  }
}

impl Display for Literal {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      Literal::Str { value } => write!(f, "{value:?}"),
      Literal::Char { value } => write!(f, "{value:?}"),
      Literal::Num { value, suffix } => write!(f, "{value}{}", suffix.type_name().to_lowercase()),
      Literal::Float { value, suffix } => {
        if suffix == &NumSuffix::F64 {
          write!(f, "{}", value.0)
        } else {
          write!(f, "{}{}", value.0, suffix.type_name().to_lowercase())
        }
      }
      Literal::Match { value, cases } => {
        let cs = cases
          .iter()
          .map(|c| format!("{c}"))
          .collect::<Vec<String>>()
          .join(",\n ");
        write!(f, "match {value} {{\n {}\n}}", cs)
      }
      Literal::If { value, then, els } => write!(f, "if {value} then {then} else {els}"),
      Literal::StructLit { fields, type_name } => {
        let fields_str = fields
          .iter()
          .map(|(k, v)| format!("{k} := {v}"))
          .collect::<Vec<_>>()
          .join(", ");
        match type_name {
          Some(t) => write!(f, "{{ {fields_str} : {t} }}"),
          None => write!(f, "{{ {fields_str} }}"),
        }
      }
      Literal::StructUpdate { base, fields } => {
        let fields_str = fields
          .iter()
          .map(|(k, v)| format!("{k} := {v}"))
          .collect::<Vec<_>>()
          .join(", ");
        write!(f, "{{ {base} with {fields_str} }}")
      }
      Literal::Term(t) => write!(f, "term({t})"),
      Literal::Foreign(id) => write!(f, "<foreign:{id}>"),
    }
  }
}

/// Constructor Term for inductive type
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Constructor {
  pub(crate) name: Identifier,
  pub(crate) typ_name: NamePath,
  pub(crate) num_args: usize,
  pub(crate) args: Vec<Option<Term>>,
}

impl Constructor {
  pub fn name(&self) -> &Identifier {
    &self.name
  }
  pub fn typ_name(&self) -> &NamePath {
    &self.typ_name
  }
  pub fn num_args(&self) -> usize {
    self.num_args
  }
  pub fn args(&self) -> &Vec<Option<Term>> {
    &self.args
  }
}

pub fn constructor(name: Identifier, typ_name: NamePath, args: Vec<Option<Term>>) -> Constructor {
  let num_args = args.len();
  Constructor {
    name,
    typ_name,
    num_args,
    args,
  }
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypingContext {
  missing_args: Vec<Identifier>,
}

/// Result from typechecking
#[derive(Clone, Debug, PartialEq)]
pub struct TypedTerm {
  pub term: Term,
  pub typ: Term,
}

impl Typed for TypedTerm {
  fn typ(&self) -> &Term {
    &self.typ
  }
}
impl TypedTerm {
  pub fn term(&self) -> &Term {
    &self.term
  }
  pub fn to_tuple(self) -> (Term, Term) {
    (self.term, self.typ)
  }
  pub fn mut_term(&mut self) -> &mut Term {
    &mut self.term
  }

  pub fn mut_type(&mut self) -> &mut Term {
    &mut self.typ
  }
}

#[derive(Clone, Debug, PartialEq)]
pub enum VarRef<'a> {
  /// A local variable
  Local { typ: &'a Term },
  /// A free var ref
  Free {
    path: NamePath,
    term: &'a Term,
    typ: &'a Term,
  },
  /// Indicates that the existing ref needs to be updated
  UpdateRef {
    new_path: &'a NamePath,
    term: &'a Term,
    typ: &'a Term,
    method_constraints: Option<&'a Vec<TypeConstraint>>,
  },
  /// A class method reference that needs runtime resolution.
  /// The type checker has verified via constraints that an instance
  /// exists, but the concrete type is abstract (a type variable).
  /// The evaluator must resolve this at runtime using the env.
  ClassMethod {
    class_name: NamePath,
    method_name: Identifier,
    type_var: Identifier,
    typ: Term,
  },
}
impl<'a> Typed for VarRef<'a> {
  fn typ(&self) -> &Term {
    match self {
      VarRef::Local { typ } => typ,
      VarRef::Free {
        path: _,
        term: _,
        typ,
      } => typ,
      VarRef::UpdateRef { typ, .. } => typ,
      VarRef::ClassMethod { typ, .. } => typ,
    }
  }
}

impl<'a> VarRef<'a> {
  /// The underlying term for Free and UpdateRef variants, or None
  pub fn term(&self) -> Option<&Term> {
    match self {
      VarRef::Free { term, .. } => Some(term),
      VarRef::UpdateRef { term, .. } => Some(term),
      VarRef::Local { .. } => None,
      VarRef::ClassMethod { .. } => None,
    }
  }
}

pub fn free_var_ref<'a>(path: NamePath, term: &'a Term, typ: &'a Term) -> VarRef<'a> {
  VarRef::Free { path, term, typ }
}
pub fn typed_term(term: Term, typ: Term) -> TypedTerm {
  TypedTerm { term, typ }
}

#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord)]
pub enum Term {
  /// Implicit type arguments
  Forall {
    name: Identifier,
    typ: Box<Term>,
    body: Box<Term>,
  },
  /// Function type
  Pi {
    arg_name: Option<Identifier>,
    arg: Box<Term>,
    ret: Box<Term>,
  },
  /// Variable
  Var {
    name: NameRef,
  },
  /// Lambda
  Lam {
    param: Par,
    body: Box<Term>,
  },
  /// Lambda application
  App {
    fun: Box<Term>,
    arg: Box<Term>,
  },
  // Type annotation
  Ann {
    term: Box<Term>,
    typ: Box<Term>,
  },
  /// Literal value
  Lit {
    value: Literal,
  },
  /// Native term
  Ntv {
    native: Native,
  },
  /// Inductive constructor
  Con(Constructor),
  /// Meta info about a term
  Ctx {
    loc: SourceRange,
    module: Arc<ModuleContext>,
    term: Box<Term>,
  },
  /// Propositions
  Sort {
    level: u64,
  },
  /// Hole, bottom
  Hole,
  /// Quoted term (syntax as data)
  Quote {
    term: Box<Term>,
  },
}

impl Term {
  pub fn is_known(&self) -> bool {
    !matches!(self, Hole)
  }

  pub fn replace_hole(self, f: impl FnOnce() -> Term) -> Term {
    match self {
      Hole => f(),
      t => t,
    }
  }
  pub fn is_forall(&self) -> bool {
    match self {
      Forall {
        name: _,
        typ: _,
        body: _,
      } => true,
      Ctx { term, .. } => term.is_forall(),
      Pi {
        arg,
        ret: _,
        arg_name: _,
        ..
      } => arg.is_forall(),
      _ => false,
    }
  }
  pub fn is_type(&self) -> bool {
    match self {
      Term::Sort { .. } => true,
      Var { name } if name.is_name() => {
        let path = name.to_name_path().unwrap();
        matches!(path.as_str(), Some("Type" | "Prop" | "Sort"))
      }
      Pi {
        arg: _,
        ret: _,
        arg_name: _,
        ..
      } => true,
      Forall {
        name: _,
        typ: _,
        body: _,
      } => true,
      Ctx { term, .. } => term.is_type(),
      _ => false,
    }
  }
  pub fn is_lam(&self) -> bool {
    matches!(self, Term::Lam { param: _, body: _ })
  }
  pub fn is_lit(&self) -> bool {
    matches!(self, Term::Lit { value: _ })
  }
  pub fn is_num(&self) -> bool {
    matches!(
      self,
      Term::Lit {
        value: Literal::Num { .. }
      } | Term::Lit {
        value: Literal::Float { .. }
      }
    )
  }
  pub fn is_str(&self) -> bool {
    matches!(
      self,
      Term::Lit {
        value: Literal::Str { value: _ },
      }
    )
  }
  pub fn node_type(&self) -> &str {
    match self {
      Var { name: _ } => "var",
      Lam { param: _, body: _ } => "lam",
      App { fun: _, arg: _ } => "app",
      Lit { value } => match value {
        Literal::Str { .. } => "str",
        Literal::Char { .. } => "char",
        Literal::Num { .. } => "num",
        Literal::Float { .. } => "float",
        Literal::Match { .. } => "match",
        Literal::If { .. } => "if",
        Literal::StructLit { .. } => "struct_lit",
        Literal::StructUpdate { .. } => "struct_update",
        Literal::Term(_) => "term",
        Literal::Foreign(_) => "foreign",
      },
      Ntv { native: _ } => "ntv",
      Con(_) => "con",
      Ctx { .. } => "ctx",
      Forall {
        name: _,
        typ: _,
        body: _,
      } => "for",
      Pi {
        arg: _,
        ret: _,
        arg_name: _,
        ..
      } => "pi",
      Sort { level: 0 } => "prop",
      Sort { .. } => "type",
      Hole => "hole",
      Ann { .. } => "ann",
      Quote { .. } => "quote",
    }
  }

  pub fn as_lam(&self) -> Option<(&Par, &Term)> {
    match self {
      Lam { param, body } => Some((param, body)),
      Ctx { term, .. } => term.as_lam(),
      _ => None,
    }
  }

  pub fn as_app(&self) -> Option<(&Term, &Term)> {
    match self {
      App { fun, arg } => Some((fun, arg)),
      Ctx { term, .. } => term.as_app(),
      _ => None,
    }
  }

  pub fn as_if(&self) -> Option<(&Term, &Term, &Term)> {
    match self {
      Lit {
        value: Literal::If { value, then, els },
      } => Some((value, then, els)),
      Ctx { term, .. } => term.as_if(),
      _ => None,
    }
  }

  pub fn as_var(&self) -> Option<&NameRef> {
    match self {
      Var { name } => Some(name),
      Ctx { term, .. } => term.as_var(),
      _ => None,
    }
  }

  pub fn as_con(&self) -> Option<&Constructor> {
    match self {
      Con(c) => Some(c),
      Ctx { term, .. } => term.as_con(),
      _ => None,
    }
  }

  pub fn as_native(&self) -> Option<&Native> {
    match self {
      Ntv { native } => Some(native),
      Ctx { term, .. } => term.as_native(),
      _ => None,
    }
  }

  pub fn collect_params(&self) -> Vec<&Par> {
    let mut params = vec![];
    let mut current = self;
    while let Some((param, body)) = current.as_lam() {
      params.push(param);
      current = body;
    }
    params
  }
}

pub trait Typed {
  /// Type of the given value
  fn typ(&self) -> &Term;
}

pub use Term::{Ann, App, Con, Ctx, Forall, Hole, Lam, Lit, Ntv, Pi, Quote, Sort, Var};

impl Display for Term {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      Var { name } => write!(f, "{name}"),
      Lam { param, body } => write!(f, "(fn {param} => {body})"),
      App { fun, arg } => write!(f, "({fun} {arg})"),
      Lit { value } => write!(f, "{value}"),
      Sort { level } => match level {
        0 => write!(f, "Prop"),
        1 => write!(f, "Type"),
        n => write!(f, "Type {}", n - 1),
      },
      Ntv { native: _ } => write!(f, "native"),
      Con(Constructor {
        typ_name,
        args,
        name,
        num_args: _,
      }) => {
        if !args.is_empty() {
          let args = args
            .iter()
            .map(|a| match a {
              Some(a) => format!("{a}"),
              None => "_".into(),
            })
            .collect::<Vec<String>>()
            .join(" ");
          write!(f, "({typ_name}.{name} {args})")
        } else {
          write!(f, "{typ_name}.{name}")
        }
      }
      Ctx { term, .. } => write!(f, "{term}"),
      Pi {
        arg, ret, arg_name, ..
      } => {
        if let Some(name) = arg_name {
          write!(f, "({name} : {arg} -> {ret})")
        } else {
          write!(f, "({arg} -> {ret})")
        }
      }
      Forall { name, typ, body } => write!(f, "{{{name} : {typ}}} -> {body}"),
      Hole => write!(f, "_"),
      Ann { term, typ } => write!(f, "{term} : {typ}"),
      Quote { term } => write!(f, "quote {{ {term} }}"),
    }
  }
}

pub fn ok(term: Term) -> Term {
  constructor_term(id("ok"), NamePath::top("Result"), vec![term])
}

pub fn err(term: Term) -> Term {
  constructor_term(id("err"), NamePath::top("Result"), vec![term])
}

pub fn b_true() -> Term {
  constructor_term(id("true"), NamePath::top("Bool"), vec![])
}

pub fn b_false() -> Term {
  constructor_term(id("false"), NamePath::top("Bool"), vec![])
}

pub fn none() -> Term {
  constructor_term(id("none"), NamePath::top("Option"), vec![])
}
/// Unit.unit
pub fn unit() -> Term {
  constructor_term(id("unit"), NamePath::top("Unit"), vec![])
}

/// pure : A -> IO A
pub fn io_term(term: Term) -> Term {
  constructor_term(id("io"), NamePath::top("IO"), vec![term])
}

pub fn lit_foreign(id: u64) -> Term {
  Term::Lit {
    value: Literal::Foreign(id),
  }
}

pub fn some(term: Term) -> Term {
  constructor_term(id("some"), NamePath::top("Option"), vec![term])
}

pub fn opr(left: Term, operator: NameRef, right: Term) -> Term {
  app(app(Term::Var { name: operator }, left), right)
}
#[cfg(test)]
pub fn oper(left: Term, operator: &str, right: Term) -> Term {
  app(
    app(
      Term::Var {
        name: NameRef::Op(Operator(operator.into())),
      },
      left,
    ),
    right,
  )
}

pub fn ctx(term: Term, loc: SourceRange, module: ModuleContext) -> Term {
  ctx_arc(term, loc, Arc::new(module))
}
pub fn ctx_arc(term: Term, loc: SourceRange, module: Arc<ModuleContext>) -> Term {
  Term::Ctx {
    module,
    loc,
    term: Box::new(term),
  }
}
pub fn app(fun: Term, arg: Term) -> Term {
  Term::App {
    fun: Box::new(fun),
    arg: Box::new(arg),
  }
}

pub fn apps(fun: Term, args: Vec<Term>) -> Term {
  if args.is_empty() {
    return fun;
  }
  let mut term = fun;
  for arg in args {
    term = app(term, arg);
  }
  term
}

pub fn lam_index(typ: Term, body: Term) -> Term {
  Term::Lam {
    param: Par::I { typ: Box::new(typ) },
    body: Box::new(body),
  }
}

pub fn lam_indecies(params: Vec<Param>, body: Term) -> Term {
  assert!(!params.is_empty());
  let mut body = body;
  for param in params.into_iter().rev() {
    body = Term::Lam {
      param: Par::I { typ: param.typ },
      body: Box::new(body),
    }
  }
  body
}

pub fn lam(param: Param, body: Term) -> Term {
  lam_par(Par::P(param), body)
}

pub fn lam_par(param: Par, body: Term) -> Term {
  Term::Lam {
    param,
    body: Box::new(body),
  }
}

pub fn lams(params: Vec<Param>, body: Term) -> Term {
  assert!(!params.is_empty());
  let mut body = body;
  for param in params.into_iter().rev() {
    body = lam(param, body);
  }
  body
}

pub fn constructor_term(name: Identifier, typ_name: NamePath, args: Vec<Term>) -> Term {
  Term::Con(constructor(
    name,
    typ_name,
    args.into_iter().map(Some).collect(),
  ))
}

pub fn list_empty() -> Term {
  constructor_term(id("empty"), NamePath::top("List"), vec![])
}
pub fn list_cons(head: Term, tail: Term) -> Term {
  app(app(pvar(vec!["List", "cons"]), head), tail)
}

pub fn to_list_term(v: Vec<Term>) -> Term {
  let init = list_empty();
  let l = |tail: Term, head: Term| list_cons(head, tail);
  v.into_iter().rev().fold(init, l)
}

pub fn strings_to_list_term(v: Vec<String>) -> Term {
  let init = list_empty();
  let l = |tail: Term, head: String| list_cons(str(&head), tail);
  v.into_iter().rev().fold(init, l)
}

pub struct LetVar {
  pub(crate) name: Identifier,
  pub(crate) typ: Term,
  pub(crate) value: Term,
}

pub fn lets(vars: Vec<LetVar>, body: Term) -> Term {
  assert!(!vars.is_empty());
  let mut body = body;
  for var in vars.into_iter().rev() {
    let lam_term = lam(param(var.name, var.typ), body);
    body = app(lam_term, var.value);
  }
  body
}

pub fn let_term(name: Identifier, typ: Term, value: Term, body: Term) -> Term {
  let lam_term = lam(param(name, typ), body);
  app(lam_term, value)
}

pub fn ann(term: Term, typ: Term) -> Term {
  Ann {
    term: Box::new(term),
    typ: Box::new(typ),
  }
}

/// Free variable
pub fn var(s: &str) -> Term {
  Term::Var {
    name: NameRef::Id(id(s)),
  }
}
pub fn var_id(id: Identifier) -> Term {
  Term::Var {
    name: NameRef::Id(id),
  }
}
pub fn pvar(s: Vec<&str>) -> Term {
  mpvar(NamePath::new(s.iter().map(|i| id(i)).collect()))
}
pub fn mpvar(name: NamePath) -> Term {
  // 1-segment dotted paths normalize to `Id` at construction
  // (`NameRef::Np` holds ≥ 2 segments).
  let name_ref = if name.len() == 1 {
    NameRef::Id(name.last().clone())
  } else {
    NameRef::Np(name)
  };
  Term::Var { name: name_ref }
}

pub fn bvar(index: usize) -> Term {
  Term::Var {
    name: NameRef::Index(index),
  }
}

pub fn str(s: &str) -> Term {
  Term::Lit {
    value: Literal::Str {
      value: s.to_string(),
    },
  }
}

pub fn num(value: i64) -> Term {
  Term::Lit {
    value: Literal::Num {
      value,
      suffix: NumSuffix::I64,
    },
  }
}

pub fn num_suffix(value: i64, suffix: NumSuffix) -> Term {
  Term::Lit {
    value: Literal::Num { value, suffix },
  }
}

pub fn float(value: f64) -> Term {
  Term::Lit {
    value: Literal::Float {
      value: F64Wrap(value),
      suffix: NumSuffix::F64,
    },
  }
}

pub fn float_suffix(value: f64, suffix: NumSuffix) -> Term {
  Term::Lit {
    value: Literal::Float {
      value: F64Wrap(value),
      suffix,
    },
  }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Def {
  pub(crate) name: NamePath,
  pub(crate) typ: Term,
  pub term: Term,
  pub(crate) type_constraints: Vec<TypeConstraint>,
  pub attributes: Vec<Attribute>,
  pub(crate) vis: Visibility,
}

/// A declaration-generating macro definition.
/// Defined with `defmacro name params := decls { ... }`.
#[derive(Debug, Clone, PartialEq)]
pub struct DeclGenDef {
  pub name: NamePath,
  pub params: Vec<Param>,
  pub decls: Vec<Decl>,
  pub attributes: Vec<Attribute>,
}

impl Def {
  pub fn to_typed_term(self) -> TypedTerm {
    typed_term(self.term, self.typ)
  }
  pub fn has_test_attr(&self) -> bool {
    self.attributes.iter().any(|a| a.name.as_str() == "test")
  }

  /// `#[proof]`: a theorem whose body the Rust bootstrap host does not check
  /// (the self-hosted compiler verifies it). See AGENTS.md "Compiler roles".
  pub fn has_proof_attr(&self) -> bool {
    self.attributes.iter().any(|a| a.name.as_str() == "proof")
  }
  pub fn has_terminating_attr(&self) -> bool {
    self
      .attributes
      .iter()
      .any(|a| a.name.as_str() == "terminating")
  }
  pub fn has_partial_attr(&self) -> bool {
    self.attributes.iter().any(|a| a.name.as_str() == "partial")
  }
  /// `#[decreasing <measure>]` — the third termination exemption, alongside
  /// `#[terminating]` and `#[partial]`.
  ///
  /// The named measure is deliberately NOT read here, and nothing verifies it:
  /// like the other two, this is an assertion the author makes, and what it
  /// buys over `#[terminating]` is only that it records *which* argument is
  /// meant to be shrinking — for a reader, and for a future check that
  /// verifies it. Matching on the name alone is therefore the whole test, and
  /// an argument-less `#[decreasing]` exempts too.
  pub fn has_decreasing_attr(&self) -> bool {
    self
      .attributes
      .iter()
      .any(|a| a.name.as_str() == "decreasing")
  }
  pub fn name(&self) -> &NamePath {
    &self.name
  }
  pub fn typ(&self) -> &Term {
    &self.typ
  }
  pub fn type_constraints(&self) -> &Vec<TypeConstraint> {
    &self.type_constraints
  }
}
impl AsVarRef for Def {
  fn as_var_ref<'a>(&'a self) -> VarRef<'a> {
    free_var_ref(self.name.clone(), &self.term, &self.typ)
  }
}

pub fn def(
  name: NamePath,
  type_cons: Vec<TypeConstraint>,
  typ: Term,
  term: Term,
  attributes: Vec<Attribute>,
) -> Def {
  Def {
    name,
    type_constraints: type_cons,
    typ,
    term,
    attributes,
    vis: Visibility::default(),
  }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Native {
  pub native_name: Identifier,
  pub(crate) num_args: usize,
  pub(crate) args: Vec<Option<Term>>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum AttrArg {
  Ident(Identifier),
  Str(String),
  Num(i64),
  Named {
    name: Identifier,
    value: Box<AttrArg>,
  },
  Group(Vec<AttrArg>),
}

#[derive(Debug, Clone)]
pub struct Attribute {
  pub name: Identifier,
  pub args: Vec<AttrArg>,
  /// Location of the whole `#[...]` block.
  pub source_location: SourceRange,
}

/// Attribute equality is structural (name + args only) and ignores
/// provenance (`source_location`) — two attributes that mean the same
/// thing are equal regardless of where they were parsed from.
impl PartialEq for Attribute {
  fn eq(&self, other: &Self) -> bool {
    self.name == other.name && self.args == other.args
  }
}

/// Build an `Attribute` with no known source location. For use outside the
/// parser (synthetic defs, tests) where provenance doesn't matter —
/// `Attribute`'s `PartialEq` is structural (name + args) and ignores the
/// field this leaves defaulted.
pub fn attribute(name: Identifier, args: Vec<AttrArg>) -> Attribute {
  Attribute {
    name,
    args,
    source_location: SourceRange::default(),
  }
}

impl Native {
  pub fn num_args(&self) -> usize {
    self.num_args
  }
  pub fn args(&self) -> &Vec<Option<Term>> {
    &self.args
  }
}

/// Construct a def with a native body from attribute args
pub fn def_with_native(
  native_name: Identifier,
  name: NamePath,
  params: Vec<Param>,
  return_typ: Term,
  attributes: Vec<Attribute>,
) -> Result<Def, String> {
  let typ = if params.is_empty() {
    return_typ
  } else {
    pi_typs(
      params.iter().map(|p| *p.typ.clone()).collect::<Vec<_>>(),
      return_typ,
    )
  };
  let num_args = params.len();
  let body = Term::Ntv {
    native: Native {
      native_name,
      num_args,
      args: std::iter::repeat_n(None, num_args).collect(),
    },
  };

  let term = if params.is_empty() {
    body
  } else {
    lam_indecies(params, body)
  };
  Ok(def(name, vec![], typ, term, attributes))
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Default, serde::Serialize)]
pub struct ModulePath(Vec<Identifier>);

impl From<PathBuf> for ModulePath {
  fn from(value: PathBuf) -> Self {
    let mut p: Vec<String> = value
      .components()
      .filter_map(|f| match f {
        Component::Normal(f) => Some(f.to_str().expect("valid path").to_owned()),
        _ => None,
      })
      .collect();
    let last = p.last_mut().expect("Nonempty path");
    *last = Path::new(&last)
      .file_stem()
      .and_then(|os| os.to_str().to_owned())
      .unwrap_or(last)
      .to_owned();
    let p = p.into_iter().map(Identifier::new).collect();
    ModulePath::new(p)
  }
}

impl Display for ModulePath {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(
      f,
      "{}",
      self
        .0
        .iter()
        .map(|i| i.as_str())
        .collect::<Vec<&str>>()
        .join(".")
    )
  }
}

/// `.`-separated dotted name path — def names (`String.length`),
/// member-access chains (`x.fun`), constructor paths (`List.cons`).
/// The "name half" of a reference, resolved through scope. Distinct from
/// [`ModulePath`], which names a module (file) and joins with `.`
/// today for symbol-encoding reasons.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Default, serde::Serialize)]
pub struct NamePath(Vec<Identifier>);

impl Display for NamePath {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(
      f,
      "{}",
      self
        .0
        .iter()
        .map(|i| i.as_str())
        .collect::<Vec<&str>>()
        .join(".")
    )
  }
}

/// Boundary conversion: a module path used where a name path is
/// expected (legacy flat refs during the qualified-names cut).
impl From<ModulePath> for NamePath {
  fn from(value: ModulePath) -> Self {
    NamePath(value.to_vec())
  }
}

/// Boundary conversion: a name path used where a module path is
/// expected (legacy flat refs during the qualified-names cut).
impl From<NamePath> for ModulePath {
  fn from(value: NamePath) -> Self {
    ModulePath::new(value.to_vec())
  }
}

impl NamePath {
  pub fn to_vec(self) -> Vec<Identifier> {
    self.0
  }
  pub fn segments(&self) -> &[Identifier] {
    &self.0
  }
  pub fn extend(mut self, mut path: NamePath) -> NamePath {
    self.0.append(&mut path.0);
    NamePath(self.0)
  }
  pub fn extend_borrowed(&self, path: &NamePath) -> NamePath {
    let mut out = Vec::with_capacity(self.0.len() + path.0.len());
    out.extend(self.0.iter().cloned());
    out.extend(path.0.iter().cloned());
    NamePath(out)
  }
  pub fn append(&self, mut ids: Vec<Identifier>) -> NamePath {
    let mut path = self.0.clone();
    path.append(&mut ids);
    NamePath(path)
  }
  pub fn single(id: Identifier) -> NamePath {
    NamePath(vec![id])
  }
  pub fn top(s: &str) -> NamePath {
    NamePath(vec![id(s)])
  }
  pub fn new(l: Vec<Identifier>) -> Self {
    if l.is_empty() {
      panic!("NamePath can not be empty");
    }
    NamePath(l)
  }
  pub fn as_identifier(&self) -> Option<&Identifier> {
    match self.0.as_slice() {
      [i] => Some(i),
      _ => None,
    }
  }
  pub fn len(&self) -> usize {
    self.0.len()
  }
  pub fn is_empty(&self) -> bool {
    self.0.is_empty()
  }
  pub fn as_str(&self) -> Option<&str> {
    self.as_identifier().map(|i| i.as_str())
  }
  pub fn last(&self) -> &Identifier {
    self.0.last().unwrap()
  }
  pub fn first(&self) -> Option<&Identifier> {
    self.0.first()
  }

  /// Every opened short form of this name under `opens`: an `open Foo`
  /// makes `Foo.bar.greet` also visible as `bar.greet`/`greet`. The
  /// `ModulePath::open` prefix logic, moved here with the qualified-names
  /// split (`Open.path` is a `NamePath` now — `open` operates on names,
  /// not files).
  pub fn open(&self, opens: &Vec<&Open>) -> Vec<NamePath> {
    opens
      .iter()
      .filter_map(|open| {
        self
          .remove_prefix(&open.path)
          .and_then(|opened| match &open.filter {
            OpenFilter::All | OpenFilter::Glob => Some(opened),
            OpenFilter::Only(names) => {
              if names.contains(opened.last()) {
                Some(opened)
              } else {
                None
              }
            }
          })
      })
      .collect()
  }

  /// Check if `self` starts with `prefix` (mirrors `ModulePath::is_prefix`).
  pub fn is_prefix(&self, prefix: &NamePath) -> bool {
    self.0.starts_with(prefix.segments())
  }

  /// Check if `self` starts with `prefix`, returning the remainder.
  pub fn remove_prefix(&self, prefix: &NamePath) -> Option<NamePath> {
    if prefix.len() >= self.len() {
      return None;
    }
    if self.0.starts_with(prefix.segments()) {
      Some(NamePath::new(self.0[prefix.len()..].to_vec()))
    } else {
      None
    }
  }
}

/// Module half + name half of a `::`-qualified reference:
/// `std::list::List.cons` is module `[std, list]`, name `[List, cons]`.
/// The name half is ≥ 1 segment — a bare module reference is not a
/// legal expression, so `a::b` always means name `b` in module `a`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct QualifiedName {
  pub module: ModulePath,
  pub name: NamePath,
}

impl Display for QualifiedName {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    // The module half joins with `::` here even though `ModulePath`'s
    // own Display stays `.`-joined (qualify.mo's symbol encoding depends
    // on that): `std::list::List.cons`, not `std.list::List.cons`.
    write!(
      f,
      "{}::{}",
      self
        .module
        .segments()
        .iter()
        .map(|i| i.as_str())
        .collect::<Vec<&str>>()
        .join("::"),
      self.name
    )
  }
}

impl QualifiedName {
  pub fn new(module: ModulePath, name: NamePath) -> Self {
    assert!(!name.is_empty(), "QualifiedName name half can not be empty");
    QualifiedName { module, name }
  }

  /// The flattened dotted spelling (`std::list::List.cons` ->
  /// `std.list.List.cons`) — the legacy `NamePath` a pre-migration dotted
  /// reference would use.
  pub fn to_flat_name_path(&self) -> NamePath {
    NamePath::new(
      self
        .module
        .segments()
        .iter()
        .cloned()
        .chain(self.name.segments().iter().cloned())
        .collect(),
    )
  }
}

/// The identity of a global reference at lowering time — what
/// [`crate::core_term::AtomTable`] interns and `atom_paths` tables map
/// atoms back to. `Local` is a bare or dotted name path (`cons`,
/// `List.cons` — the `NameRef::Id`/`Np` spellings); `Qualified` is an
/// explicitly module-qualified reference (`std::list::List.cons`, the
/// `NameRef::Qn` spelling). The two spellings of the same def are
/// distinct atoms, exactly as the bare and dotted spellings were
/// distinct `ModulePath` keys before the split — resolution to a single
/// definition happens in the scope layer, not here.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum GlobalRef {
  Local(NamePath),
  Qualified(QualifiedName),
}

impl Display for GlobalRef {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      GlobalRef::Local(np) => write!(f, "{np}"),
      GlobalRef::Qualified(qn) => write!(f, "{qn}"),
    }
  }
}

impl GlobalRef {
  /// The flattened dotted spelling of this reference — the legacy
  /// `NamePath` a pre-migration dotted reference would use. Used only
  /// by the `legacy_flat_refs` transition lookups.
  pub fn to_flat_name_path(&self) -> NamePath {
    match self {
      GlobalRef::Local(np) => np.clone(),
      GlobalRef::Qualified(qn) => qn.to_flat_name_path(),
    }
  }
}

impl ModulePath {
  pub fn to_name_ref(self) -> NameRef {
    if self.0.len() == 1 {
      Id(self.last().clone())
    } else {
      NameRef::Np(NamePath::new(self.0))
    }
  }
  pub fn to_vec(self) -> Vec<Identifier> {
    self.0
  }
  pub fn segments(&self) -> &[Identifier] {
    &self.0
  }
  pub fn extend(mut self, mut path: ModulePath) -> ModulePath {
    self.0.append(&mut path.0);
    ModulePath(self.0)
  }
  /// Borrow-friendly variant of [`extend`](Self::extend) for call sites that
  /// only hold `&ModulePath` references. Avoids the two clones that
  /// `path.clone().extend(other.clone())` would otherwise pay; only the
  /// final `Vec` is allocated.
  pub fn extend_borrowed(&self, path: &ModulePath) -> ModulePath {
    let mut out = Vec::with_capacity(self.0.len() + path.0.len());
    out.extend(self.0.iter().cloned());
    out.extend(path.0.iter().cloned());
    ModulePath(out)
  }
  pub fn append(&self, mut ids: Vec<Identifier>) -> ModulePath {
    let mut path = self.0.clone();
    path.append(&mut ids);
    ModulePath(path)
  }
  pub fn single(id: Identifier) -> ModulePath {
    ModulePath(vec![id])
  }
  pub fn top(s: &str) -> ModulePath {
    ModulePath(vec![id(s)])
  }
  pub fn new(l: Vec<Identifier>) -> Self {
    if l.is_empty() {
      panic!("NamePath can not be empty");
    }
    ModulePath(l)
  }
  pub fn as_identifier(&self) -> Option<&Identifier> {
    match self.0.as_slice() {
      [id] => Some(id),
      _ => None,
    }
  }
  pub fn len(&self) -> usize {
    self.0.len()
  }
  pub fn is_empty(&self) -> bool {
    self.0.is_empty()
  }
  pub fn as_str(&self) -> Option<&str> {
    self.as_identifier().map(|i| i.as_str())
  }
  pub fn last(&self) -> &Identifier {
    self.0.last().unwrap()
  }
  pub fn first(&self) -> Option<&Identifier> {
    self.0.first()
  }
  pub fn to_file_path(&self) -> PathBuf {
    let mut p = PathBuf::new();
    let mut iter = self.0.iter().peekable();
    while let Some(i) = iter.next() {
      if iter.peek().is_some() {
        p.push(i.as_str())
      } else {
        p.push(i.as_str().to_string() + ".mo");
      }
    }
    p
  }

  /// `lib` names the mote a file belongs to, the way Rust's `crate::`
  /// names its crate: inside `codegen`, `use lib.emit` is `codegen.emit`.
  /// Rewritten to the canonical mote-qualified path here, at load time --
  /// NOT resolved as a file path directly -- because a module path is also
  /// a module's IDENTITY. Left as `lib.emit` it would be a second module
  /// distinct from the same file loaded under its real name, and the
  /// backend would emit `lib.emit::f` symbols.
  ///
  /// A one-segment `lib` (bare `use lib`) becomes the mote name itself,
  /// which resolves to the mote's `src/lib.mo` like any other bare mote
  /// reference.
  pub fn resolve_lib_alias(&self, mote: &str) -> Option<ModulePath> {
    let first = self.0.first()?;
    if first.as_str() != "lib" {
      return None;
    }
    let mut segments = vec![Identifier::new(mote.to_string())];
    segments.extend(self.0.iter().skip(1).cloned());
    Some(ModulePath::new(segments))
  }

  /// The same path read as a *mote*-relative one: the first segment names a
  /// mote, whose sources live under its `src/`, and the rest is the module
  /// path within it. `std.list` -> `std/src/list.mo`; a lone `std` -> the
  /// mote's library root, `std/src/lib.mo`.
  ///
  /// This is the only thing that makes `use codegen::emit` find
  /// `codegen/src/emit.mo` after the repo became a mote workspace --
  /// `to_file_path` joins segments literally and knows nothing about motes.
  ///
  /// This is a resolution MAPPING only. Which spellings are legal at all is
  /// decided one level up, on the `Decl::Use` itself
  /// (`validate_use_qualification`, core/src/term/module.rs): the first
  /// segment must name a mote or `lib`, and the ambient `prelude` may not be
  /// named. That rule REPLACES the permissiveness
  /// `plans/packaging/package-system.md` §5d reserved for this host, because
  /// a bare `use io` resolves to different files under the two compilers.
  /// Whether the importing file DECLARED the mote it names is still
  /// unchecked here, and still the self-hosted compiler's job.
  pub fn to_mote_file_path(&self) -> PathBuf {
    let mut p = PathBuf::new();
    let mut iter = self.0.iter().peekable();
    let Some(mote) = iter.next() else {
      return p;
    };
    p.push(mote.as_str());
    p.push("src");
    if iter.peek().is_none() {
      p.push("lib.mo");
      return p;
    }
    while let Some(i) = iter.next() {
      if iter.peek().is_some() {
        p.push(i.as_str())
      } else {
        p.push(i.as_str().to_string() + ".mo");
      }
    }
    p
  }

  pub fn resolve_file_path(&self, search_paths: &SearchPaths) -> Option<PathBuf> {
    for dir in &search_paths.0 {
      // Literal join first, so a search root that already points *into* a
      // mote's `src/` (what `augment_mote_paths` pushes) keeps resolving its
      // own modules by bare name.
      let candidate = dir.join(self.to_file_path());
      if candidate.exists() {
        return Some(candidate);
      }
      let candidate = dir.join(self.to_mote_file_path());
      if candidate.exists() {
        return Some(candidate);
      }
    }
    None
  }

  /// Check if ModulePath is a prefix
  /// # Examples
  /// ```rust
  /// use monad_core::term::mp;
  /// let p = mp(vec!["a", "b", "cfun"]);
  /// assert!(p.is_prefix(&mp(vec!["a", "b"])));
  /// assert!(p.is_prefix(&mp(vec!["a"])));
  /// assert!(!p.is_prefix(&mp(vec!["a", "b", "cfun"])));
  /// assert!(!p.is_prefix(&mp(vec!["cfun"])));
  /// ```
  pub fn is_prefix(&self, prefix: &ModulePath) -> bool {
    if prefix.len() < self.len() {
      prefix.0.iter().zip(self.0.iter()).all(|(a, b)| a == b)
    } else {
      false
    }
  }
  /// Remove a prefix and return a new path if possible
  /// # Examples
  /// ```rust
  /// use monad_core::term::mp;
  /// let p = mp(vec!["a", "b", "cfun"]);
  /// assert_eq!(p.remove_prefix(&mp(vec!["a", "b"])), Some(mp(vec!["cfun"])));
  /// assert_eq!(p.remove_prefix(&mp(vec!["cfun"])), None);
  /// ```
  pub fn remove_prefix(&self, prefix: &ModulePath) -> Option<ModulePath> {
    if self.is_prefix(prefix) {
      let (_, tail) = self.0.split_at(prefix.len());
      let mp = ModulePath::new(tail.into());
      Some(mp)
    } else {
      None
    }
  }
}

#[derive(Debug, Clone, PartialEq)]
pub struct SearchPaths(pub(crate) Vec<PathBuf>);

impl SearchPaths {
  pub fn new(paths: Vec<PathBuf>) -> Self {
    SearchPaths(paths)
  }

  pub fn empty() -> Self {
    SearchPaths(Vec::new())
  }

  pub fn push(&mut self, path: PathBuf) {
    self.0.push(path);
  }

  pub fn is_empty(&self) -> bool {
    self.0.is_empty()
  }
}

impl Default for SearchPaths {
  fn default() -> Self {
    SearchPaths::empty()
  }
}

pub fn mp(v: Vec<&str>) -> ModulePath {
  ModulePath::new(v.iter().map(|i| id(i)).collect())
}

#[derive(Debug, Clone, PartialEq)]
pub enum UseFilter {
  /// `use Module` — bare, no braces. Deprecated: import all.
  Bare,
  /// `use Module { items }` — selective import.
  Items(Vec<UseItem>),
}

/// A single item inside a `use Module { ... }` brace filter.
#[derive(Debug, Clone, PartialEq)]
pub enum UseItem {
  /// `name`
  Name(Identifier),
  /// `name as alias`
  Rename(Identifier, Identifier),
  /// `*`
  Glob,
  /// `name { items }`
  SubModule {
    name: Identifier,
    items: Vec<UseItem>,
  },
  /// `name as alias { items }`
  SubModuleRename {
    name: Identifier,
    alias: Identifier,
    items: Vec<UseItem>,
  },
}

/// Which names of a module a brace list selects, along ONE axis.
#[derive(Debug, Clone, PartialEq)]
pub enum AllowedNames {
  All,
  /// Exactly these SPELLINGS — a declaration's own dotted name
  /// (`List.length`), not its last segment. `Only(Set::default())` is the
  /// empty selection: nothing on this axis.
  Only(Set<Identifier>),
}

/// What one consumer's `use` lines select from ONE module. Two independent
/// axes, because the import forms differ on both:
///
/// | form | `bare` | `qual` |
/// |---|---|---|
/// | `use M {a, b}` | `Only{a, b}` | `Only{a, b}` |
/// | `use M {*}` | `All` | `All` |
/// | `use M {}` / bare `use M` | `Only{}` | `All` |
///
/// A module absent from the map is unfiltered on both axes: the consumer
/// itself, and the ambient modules (`prelude`/`init`/`std` and everything
/// reachable from them through `pub use`), which every file sees whole.
#[derive(Debug, Clone, PartialEq)]
pub struct Selection {
  pub bare: AllowedNames,
  pub qual: AllowedNames,
}

impl Default for Selection {
  /// Unfiltered — the shape an unlisted (consumer/ambient) module gets.
  fn default() -> Self {
    Selection {
      bare: AllowedNames::All,
      qual: AllowedNames::All,
    }
  }
}

impl Selection {
  /// The shape every brace-less / explicit form of "no names bare, every
  /// name qualified" shares: bare `use M`, `use M {}`, and the entry a
  /// `use M {Sub {…}}` registers for the sub-module itself.
  pub fn qualified_only() -> Self {
    Selection {
      bare: AllowedNames::Only(Set::default()),
      qual: AllowedNames::All,
    }
  }

  /// Union two selections of the same module (a file may `use M` more
  /// than once). `All` absorbs `Only`, and two `Only`s union.
  pub fn merge(&mut self, other: &Selection) {
    self.bare = merge_allowed_names(&self.bare, &other.bare);
    self.qual = merge_allowed_names(&self.qual, &other.qual);
  }

  /// Whether a declaration whose own spelled name is `full_path` may be
  /// written BARE (`List.length`) in the consumer.
  pub fn selects_bare(&self, full_path: &NamePath, is_constructor: bool) -> bool {
    match &self.bare {
      AllowedNames::All => true,
      AllowedNames::Only(names) => spelling_selected(names, full_path, is_constructor),
    }
  }

  /// Whether it may be written QUALIFIED (`std::list::List.length`).
  pub fn selects_qual(&self, full_path: &NamePath, is_constructor: bool) -> bool {
    match &self.qual {
      AllowedNames::All => true,
      AllowedNames::Only(names) => spelling_selected(names, full_path, is_constructor),
    }
  }
}

fn merge_allowed_names(a: &AllowedNames, b: &AllowedNames) -> AllowedNames {
  match (a, b) {
    (AllowedNames::All, _) | (_, AllowedNames::All) => AllowedNames::All,
    (AllowedNames::Only(x), AllowedNames::Only(y)) => {
      AllowedNames::Only(x.union(y).cloned().collect())
    }
  }
}

/// Whether a brace-list spelling selects a declaration whose own spelled
/// name is `full_path`.
///
/// Three ways to match, and the differences between them are the whole
/// point of the rule:
///
/// - **Exact spelling.** `{List.length}` selects `List.length`.
/// - **Dotted prefix.** A listed spelling also selects anything it is a
///   dotted prefix of, which is how `{List}` drags in `List.cons` and
///   `List.length` — naming a namespace names its members. The boundary
///   is a `.`, so `{length}` selects nothing of `List.length`: a partial
///   spelling is only ever a suggestion in the error, never a match.
/// During the migration window a constructor's own bare name is STILL a
/// match (`{cons}` selects `List.cons`), alongside its dotted spelling
/// (`{List.cons}`) and its type's name (`{List}`). The bare rule is what
/// keeps the last published nightly able to read the compiler-source
/// surface; step 2 of the rollout removes it once a nightly with dotted
/// support is published.
pub fn spelling_selected(
  names: &Set<Identifier>,
  full_path: &NamePath,
  is_constructor: bool,
) -> bool {
  let spelling = full_path.to_string();
  names.iter().any(|n| {
    let n = n.as_str();
    spelling == n
      || (is_constructor && full_path.last().as_str() == n)
      || (spelling.len() > n.len()
        && spelling.starts_with(n)
        && spelling.as_bytes().get(n.len()) == Some(&b'.'))
  })
}

impl UseItem {
  /// Expand a (possibly nested) `UseItem` into a flat map from module path
  /// to what that (sub)module is selected to contribute. Also registers an
  /// entry for the (sub)module itself so qualified access through it works
  /// even with no bare names selected (e.g. `sub {}`).
  pub fn flatten(&self, base_path: &ModulePath) -> Map<ModulePath, Selection> {
    let mut out = Map::new();
    self.flatten_into(base_path, &mut out);
    out
  }

  fn flatten_into(&self, base_path: &ModulePath, out: &mut Map<ModulePath, Selection>) {
    match self {
      // `n` is selected on both axes: bare `n`, and `M::n`.
      UseItem::Name(name) => {
        add_allowed(out, base_path.clone(), name.clone());
      }
      // `n as alias` binds `alias` bare, and still selects the
      // declaration `n` — so `M::n` stays reachable.
      UseItem::Rename(from, to) => {
        add_allowed(out, base_path.clone(), from.clone());
        add_bare_alias(out, base_path.clone(), to.clone());
      }
      UseItem::Glob => {
        out.insert(base_path.clone(), Selection::default());
      }
      UseItem::SubModule { name, items } => {
        let sub_path = base_path.append(vec![name.clone()]);
        // The sub-module is imported: every name in it is reachable
        // qualified (`M::Sub::x`), even if the brace list names none.
        out
          .entry(sub_path.clone())
          .or_insert_with(Selection::qualified_only);
        for item in items {
          item.flatten_into(&sub_path, out);
        }
      }
      UseItem::SubModuleRename { name, items, .. } => {
        let sub_path = base_path.append(vec![name.clone()]);
        out
          .entry(sub_path.clone())
          .or_insert_with(Selection::qualified_only);
        for item in items {
          item.flatten_into(&sub_path, out);
        }
      }
    }
  }
}

fn add_allowed(out: &mut Map<ModulePath, Selection>, path: ModulePath, name: Identifier) {
  let entry = out.entry(path).or_insert_with(Selection::qualified_only);
  match &mut entry.bare {
    AllowedNames::All => {}
    AllowedNames::Only(names) => {
      names.insert(name.clone());
    }
  }
  match &mut entry.qual {
    AllowedNames::All => {}
    AllowedNames::Only(names) => {
      names.insert(name);
    }
  }
}

/// The bare-only half of `add_allowed`, for a `use ... as` alias: the
/// ALIAS is what a bare reference spells, but it is not a spelling the
/// module declares, so it must not widen the qualified axis.
fn add_bare_alias(out: &mut Map<ModulePath, Selection>, path: ModulePath, alias: Identifier) {
  let entry = out.entry(path).or_insert_with(Selection::qualified_only);
  match &mut entry.bare {
    AllowedNames::All => {}
    AllowedNames::Only(names) => {
      names.insert(alias);
    }
  }
}

impl Display for UseItem {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      UseItem::Name(name) => write!(f, "{name}"),
      UseItem::Rename(name, alias) => write!(f, "{name} as {alias}"),
      UseItem::Glob => write!(f, "*"),
      UseItem::SubModule { name, items } => {
        write!(f, "{name} {{{}}}", vec_fmt(items))
      }
      UseItem::SubModuleRename { name, alias, items } => {
        write!(f, "{name} as {alias} {{{}}}", vec_fmt(items))
      }
    }
  }
}

impl Display for UseFilter {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      UseFilter::Bare => Ok(()),
      UseFilter::Items(items) => write!(f, " {{{}}}", vec_fmt(items)),
    }
  }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Use {
  pub source_location: SourceRange,
  pub(crate) module_path: ModulePath,
  pub(crate) filter: UseFilter,
  pub(crate) public: bool,
  pub attributes: Vec<Attribute>,
}

impl Use {
  /// Every BARE name this `use` explicitly selects -- `use m {A, B.c}` gives
  /// `A` and `c`, the spellings a file can then write unqualified.
  ///
  /// Used to keep an imported constructor from shadowing a name the file is
  /// also importing: `use lib::codec::sexpr {Sexpr}` must mean `Sexpr` the
  /// type even when a transitively imported module declares a constructor
  /// called `Sexpr` (or, as measured, when a constructor's atom otherwise
  /// took the place of a type annotation).
  pub fn selected_bare_names(&self) -> Vec<Identifier> {
    fn walk(items: &[UseItem], out: &mut Vec<Identifier>) {
      for item in items {
        match item {
          UseItem::Name(n) => out.push(n.clone()),
          UseItem::Rename(_, alias) => out.push(alias.clone()),
          UseItem::Glob => {}
          UseItem::SubModule { items, .. } | UseItem::SubModuleRename { items, .. } => {
            walk(items, out)
          }
        }
      }
    }
    let mut out = Vec::new();
    match &self.filter {
      UseFilter::Bare => {}
      UseFilter::Items(items) => walk(items, &mut out),
    }
    out
  }

  pub fn module_path(&self) -> &ModulePath {
    &self.module_path
  }
  pub fn has_cfg_test_attr(&self) -> bool {
    self.attributes.iter().any(|a| {
      a.name.as_str() == "cfg"
        && a
          .args
          .iter()
          .any(|arg| matches!(arg, AttrArg::Ident(id) if id.as_str() == "test"))
    })
  }
}

#[derive(Debug, Clone, PartialEq)]
pub enum OpenFilter {
  /// `open Module` — bare, no braces. Deprecated (see
  /// `bare_open_warnings`); semantics: import all, same as `Glob`.
  All,
  /// `open Module {*}` — explicit "import everything", the non-deprecated
  /// spelling of `All`'s semantics.
  Glob,
  Only(Vec<Identifier>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Open {
  pub source_location: SourceRange,
  pub(crate) path: NamePath,
  pub(crate) filter: OpenFilter,
  pub attributes: Vec<Attribute>,
}

impl Open {
  pub fn path(&self) -> &NamePath {
    &self.path
  }
  pub fn has_cfg_test_attr(&self) -> bool {
    self.attributes.iter().any(|a| {
      a.name.as_str() == "cfg"
        && a
          .args
          .iter()
          .any(|arg| matches!(arg, AttrArg::Ident(id) if id.as_str() == "test"))
    })
  }
}

#[derive(Debug, Clone, PartialEq, Hash, Eq, PartialOrd, Ord)]
pub struct InstanceKey {
  pub(crate) class: NamePath,
  type_cons: Vec<TypeConstraint>,
  pub(crate) args: Vec<Param>,
}

impl Display for InstanceKey {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    let args = self
      .args
      .iter()
      .map(|param| format!("({} => {})", param.name, param.typ))
      .collect::<Vec<String>>()
      .join(" ");
    write!(
      f,
      "instance key for {} with args {args} and constraints [{}]",
      self.class,
      vec_fmt(&self.type_cons)
    )
  }
}

impl InstanceKey {
  pub fn new(class: NamePath, type_cons: Vec<TypeConstraint>, args: Vec<Param>) -> Self {
    Self {
      class,
      type_cons,
      args,
    }
  }
}

/// Wrapper for adding meta info
#[derive(Clone, PartialEq, Debug)]
pub struct SourceContext<V> {
  pub(crate) loc: SourceRange,
  pub(crate) doc: Option<Documentation>,
  pub(crate) value: V,
}

impl<V> std::ops::Deref for SourceContext<V> {
  type Target = V;

  fn deref(&self) -> &Self::Target {
    &self.value
  }
}

impl<V: Display> Display for SourceContext<V> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(
      f,
      "{} at {}:{}",
      self.value, self.loc.start.line, self.loc.start.column
    )
  }
}

impl<V> SourceContext<V> {
  pub fn new(loc: SourceRange, value: V, doc: Option<Documentation>) -> Self {
    Self { loc, value, doc }
  }
  pub fn map<R>(self, f: impl FnOnce(V) -> R) -> SourceContext<R> {
    let value = f(self.value);
    SourceContext {
      loc: self.loc,
      value,
      doc: self.doc,
    }
  }

  pub fn no_ctx(value: V) -> Self {
    SourceContext {
      loc: Default::default(),
      value,
      doc: None,
    }
  }
  pub fn with<B>(&self, v: B) -> SourceContext<B> {
    SourceContext {
      loc: self.loc.clone(),
      value: v,
      doc: self.doc.clone(),
    }
  }

  pub fn value(&self) -> &V {
    &self.value
  }
}

/// Class function reference
#[derive(Clone, Debug, PartialEq)]
pub struct ClassDefRef<'a> {
  full_name: NamePath,
  pub name: &'a Identifier,
  pub typ: &'a Term,
  pub class: &'a Inductive,
}

pub fn class_def_ref<'a>(
  full_name: NamePath,
  name: &'a Identifier,
  typ: &'a Term,
  class: &'a Inductive,
) -> ClassDefRef<'a> {
  ClassDefRef {
    full_name,
    name,
    typ,
    class,
  }
}
impl<'a> Named for ClassDefRef<'a> {
  fn name(&self) -> &NamePath {
    &self.full_name
  }
}

impl<'a> ClassDefRef<'a> {
  pub fn typ(&self) -> &Term {
    self.typ
  }
  pub fn method_constraints(&self) -> Option<&Vec<TypeConstraint>> {
    self.class.method_constraints_for(self.name)
  }

  pub fn with_path(&self, path: NamePath) -> ClassDefRef<'_> {
    ClassDefRef {
      full_name: path,
      name: self.name,
      typ: self.typ,
      class: self.class,
    }
  }
}
#[derive(Debug, Clone)]
pub struct DefRef<'a> {
  module: &'a ModulePath,
  loc: &'a SourceRange,
  name: NamePath,
  full_path: NamePath,
  typ: &'a Term,
  term: &'a Term,
  /// Visibility of the declaration this ref points at — a top-level `Def`'s
  /// own `vis`, or (for instance method impls / constructors / class
  /// methods) the owning `Instance`/`Inductive`'s `vis`, per
  /// `visibility-declarations.md`: "visibility is on the instance/type
  /// itself", not the individual member. Used by `GlobalScopeData` to hide
  /// `Priv` declarations from other modules.
  pub(crate) vis: Visibility,
}

impl<'a> Typed for DefRef<'a> {
  fn typ(&self) -> &Term {
    self.typ
  }
}

impl<'a> DefRef<'a> {
  pub fn term(&self) -> &Term {
    self.term
  }

  pub fn with_name(&self, name: NamePath) -> DefRef<'_> {
    DefRef {
      name,
      full_path: self.full_path.clone(),
      typ: self.typ,
      term: self.term,
      loc: self.loc,
      module: self.module,
      vis: self.vis,
    }
  }

  pub fn vis(&self) -> Visibility {
    self.vis
  }

  /// The module this declaration was declared in.
  ///
  /// Load-bearing for two modules that declare the SAME bare name: the
  /// resolution must answer each module's own declaration, and comparing
  /// `full_path` alone cannot tell "this module's def" from "the other
  /// module's def of the same name" once both are registered.
  pub fn declared_in(&self) -> &ModulePath {
    self.module
  }

  pub fn to_var_ref(&self) -> VarRef<'_> {
    VarRef::Free {
      path: self.full_path.clone(),
      term: self.term,
      typ: self.typ,
    }
  }
  pub fn to_update_ref(&self) -> VarRef<'_> {
    VarRef::UpdateRef {
      new_path: &self.name,
      typ: self.typ,
      term: self.term,
      method_constraints: None,
    }
  }
}

impl<'a, T: AsVarRef> From<&'a T> for VarRef<'a> {
  fn from(value: &'a T) -> Self {
    value.as_var_ref()
  }
}

impl<'a> AsVarRef for DefRef<'a> {
  fn as_var_ref(&self) -> VarRef<'a> {
    VarRef::Free {
      path: self.full_path.clone(),
      term: self.term,
      typ: self.typ,
    }
  }
}

impl<'a> Named for DefRef<'a> {
  fn name(&self) -> &NamePath {
    &self.name
  }
}
#[derive(Clone, Debug, PartialEq)]
pub struct Infix {
  operator: Operator,
  name: NamePath,
  pub(crate) vis: Visibility,
}

impl Infix {
  pub fn name(&self) -> &NamePath {
    &self.name
  }
  pub fn operator(&self) -> &Operator {
    &self.operator
  }
}

impl Display for Infix {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    let Infix {
      operator,
      name,
      vis: _,
    } = self;
    write!(f, "({operator}) := {name}")
  }
}

pub fn infix(operator: Operator, name: NamePath) -> Infix {
  Infix {
    operator,
    name,
    vis: Visibility::default(),
  }
}

/// Declarations in a module
#[derive(Clone, Debug, PartialEq)]
pub enum Decl {
  Use(Use),
  Open(Open),
  /// `open ModulePath [{filter}] in <declaration>` — the module is opened
  /// only for the scope of the wrapped declaration.
  ScopedOpen {
    path: NamePath,
    filter: OpenFilter,
    attributes: Vec<Attribute>,
    decl: Box<Decl>,
  },
  Def(Def),
  DefMacro(Def),
  Type(Inductive),
  Ins(Instance),
  Infix(Infix),
  MacroCall {
    name: Identifier,
    args: Vec<Term>,
  },
  DeclGen(DeclGenDef),
  Generated(Vec<Decl>),
  /// `with Name { ... }`: the block's inner declarations, already carrying
  /// the block prefix in their names, plus the block namespace those bodies
  /// may reference bare. Parser-produced; `prefixed` composes nested blocks
  /// and the loader/checker open `path` for each inner declaration only.
  WithBody {
    path: NamePath,
    decls: Vec<Decl>,
  },
  /// `#![mote { name := "x", deps := [init, std] }]` — a file-level
  /// INNER attribute declaring this file's mote inline. Held as a bare
  /// `Attribute` (the only `Decl` variant of that shape; every other one
  /// carries a `Vec<Attribute>` on its payload struct), mirroring the
  /// self-hosted `Decl.mote_d (attr: Attribute)`
  /// (`lang/src/types.mo`).
  ///
  /// Valid ONLY as the first declaration of a file. The diagnostic for a
  /// misplaced one lives in the SELF-HOSTED compiler —
  /// `validate_mote_attr_position` (`lang/src/module.mo`) — deliberately as
  /// a module-load rule rather than a parser rule, so a misplaced attribute
  /// does not cost the rest of the file its parse. The host parses the
  /// attribute and stops there: it has no module-level metadata-validation
  /// pass at all, and `Module::add_decl` ignores this variant (nothing to
  /// register — it is metadata about the FILE, not a symbol).
  ///
  /// Appended LAST, matching the self-hosted variant's ordering.
  MoteAttr {
    attr: Attribute,
  },
}

impl Decl {
  /// The declaration's own name — a `NamePath` for every decl except
  /// `Use`/`ScopedOpen`-around-`Use`, where the "name" is the used
  /// module's path (returned owned, flattened, since `Use` stores a
  /// `ModulePath`).
  pub fn to_ref(&self) -> std::borrow::Cow<'_, NamePath> {
    use std::borrow::Cow;
    match self {
      Decl::Def(def) => Cow::Borrowed(&def.name),
      Decl::DefMacro(def) => Cow::Borrowed(&def.name),
      Decl::Type(induct) => Cow::Borrowed(induct.name()),
      Decl::Infix(i) => Cow::Borrowed(&i.name),
      Decl::Use(use_) => Cow::Owned(use_.module_path.clone().into()),
      Decl::Ins(instance) => Cow::Borrowed(&instance.name),
      Decl::Open(open) => Cow::Borrowed(&open.path),
      Decl::ScopedOpen { decl, .. } => decl.to_ref(),
      Decl::MacroCall { .. } => {
        use std::sync::OnceLock;
        static PLACEHOLDER: OnceLock<NamePath> = OnceLock::new();
        Cow::Borrowed(PLACEHOLDER.get_or_init(|| NamePath::top("__macro_call__")))
      }
      Decl::DeclGen(gd) => Cow::Borrowed(&gd.name),
      Decl::Generated(inner_decls) => inner_decls
        .first()
        .map(|d| d.to_ref())
        .expect("Generated decls cannot be empty"),
      Decl::WithBody { decls, .. } => decls
        .first()
        .map(|d| d.to_ref())
        .expect("WithBody decls cannot be empty"),
      // A file-level `#![mote { ... }]` names no symbol of its own, so
      // it takes the same placeholder `MacroCall` does rather than
      // pretending the attribute name is a declaration name.
      Decl::MoteAttr { .. } => {
        use std::sync::OnceLock;
        static PLACEHOLDER: OnceLock<NamePath> = OnceLock::new();
        Cow::Borrowed(PLACEHOLDER.get_or_init(|| NamePath::top("__mote_attr__")))
      }
    }
  }

  /// `with Dotted.Name { ... }`'s whole semantics: prepend `Dotted.Name.`
  /// to a declaration's own name, and change nothing else. The
  /// `with_decl_parser` (`core/src/parser.rs`) maps this over a block's
  /// inner declarations; segment-wise prepend matches the dotted
  /// declaration names `def_name` already parses (`def List.map` is
  /// `[List, map]`, so `with Foo { def map }` is `[Foo, map]`). Mirrors
  /// the self-hosted `prefix_parse_decl`
  /// (`lang/src/parser/lower_parse.mo`) -- there the prefixing happens
  /// on the parse tree's single-joined-dotted-identifier spelling, the
  /// two agree exactly on every rendering.
  ///
  /// Unnamed forms pass through: `Use`/`Open` name modules, `MacroCall`
  /// names a macro, `MoteAttr` names the file. `ScopedOpen` wraps ONE
  /// named declaration, so the wrappee is prefixed, and `Generated`
  /// (which is how a NESTED `with` block arrives) is descended so
  /// `with A { with B { def c } }` declares `A.B.c`.
  pub fn prefixed(prefix: &NamePath, decl: Decl) -> Decl {
    match decl {
      Decl::Def(mut def) => {
        def.name = prefix.extend_borrowed(&def.name);
        Decl::Def(def)
      }
      Decl::DefMacro(mut def) => {
        def.name = prefix.extend_borrowed(&def.name);
        Decl::DefMacro(def)
      }
      Decl::Type(mut ind) => {
        ind.name = prefix.extend_borrowed(&ind.name);
        Decl::Type(ind)
      }
      Decl::Ins(mut ins) => {
        ins.name = prefix.extend_borrowed(&ins.name);
        Decl::Ins(ins)
      }
      Decl::Infix(mut inf) => {
        inf.name = prefix.extend_borrowed(&inf.name);
        Decl::Infix(inf)
      }
      Decl::DeclGen(mut gd) => {
        gd.name = prefix.extend_borrowed(&gd.name);
        Decl::DeclGen(gd)
      }
      Decl::ScopedOpen {
        path,
        filter,
        attributes,
        decl,
      } => Decl::ScopedOpen {
        path,
        filter,
        attributes,
        decl: Box::new(Decl::prefixed(prefix, *decl)),
      },
      Decl::Generated(inner) => Decl::Generated(
        inner
          .into_iter()
          .map(|d| Decl::prefixed(prefix, d))
          .collect(),
      ),
      Decl::WithBody { path, decls } => Decl::WithBody {
        path: prefix.extend_borrowed(&path),
        decls: decls
          .into_iter()
          .map(|d| Decl::prefixed(prefix, d))
          .collect(),
      },
      other => other,
    }
  }
}
