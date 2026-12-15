#[cfg(test)]
pub mod test;

use super::*;
use crate::Set;
use crate::diag::{Diagnostic, Severity, Suggestion};
use crate::eval::r#type::{TypeError, derive_instance_key, render_type_error_with_source};
use crate::parser::ModuleContext;
use crate::term::{
  Inductive, Instance, InstanceKey, ModulePath, SourceContext, Term, TypeConstraint,
};
use crate::{
  parser::parse_file_with_path,
  term::{
    Decl, Identifier,
    NameRef::{self},
  },
};
use std::collections::HashSet;
use std::fs::read_to_string;
use std::sync::Arc;
use std::time::Instant;
use std::{fmt::Display, hash::Hash};

fn default_source_range() -> &'static SourceRange {
  use std::sync::OnceLock;
  static DEFAULT: OnceLock<SourceRange> = OnceLock::new();
  DEFAULT.get_or_init(SourceRange::default)
}

#[derive(Debug, Clone, PartialEq)]
pub enum ScopeError {
  Type(Box<TypeError>),
  PathNotFound(NamePath),
  IdNotFound(Identifier),
  OperatorNotDefined(Operator),
  InstanceNotFound(InstanceKey),
  AmbiguousName {
    name: NamePath,
    candidates: Vec<ModulePath>,
  },
  Generic(String),
}

impl From<TypeError> for ScopeError {
  fn from(value: TypeError) -> Self {
    ScopeError::Type(Box::new(value))
  }
}

fn nref_error(nref: NameRef) -> ScopeError {
  use ScopeError::*;
  match nref {
    Id(identifier) => IdNotFound(identifier),
    NameRef::Np(path) => PathNotFound(path),
    NameRef::Qn(qn) => PathNotFound(qn.to_flat_name_path()),
    NameRef::Macro(identifier) => Generic(format!("macro {identifier} not found")),
    NameRef::Op(operator) => OperatorNotDefined(operator),
    NameRef::Index(i) => Generic(format!("index var {i} not resolved")),
  }
}

impl Display for ScopeError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    use ScopeError::*;
    match self {
      PathNotFound(module_path) => {
        write!(f, "{} not found", module_path)
      }
      InstanceNotFound(instance_key) => {
        write!(f, "instance not found {}", instance_key)
      }
      AmbiguousName { name, candidates } => {
        let modules = candidates
          .iter()
          .map(|c| format!("{name} available as {c}"))
          .collect::<Vec<String>>()
          .join(", ");
        write!(f, "ambiguous name `{name}`, {}", modules)
      }
      Generic(s) => write!(f, "{s}"),
      OperatorNotDefined(s) => write!(f, "operator {s} not defined"),
      Type(type_error) => write!(f, "scope type: {type_error}"),
      IdNotFound(identifier) => write!(f, "id {identifier} not found"),
    }
  }
}

impl From<&ScopeError> for crate::diag::Diagnostic {
  fn from(err: &ScopeError) -> Self {
    use crate::diag::{Diagnostic, Severity};
    Diagnostic {
      severity: Severity::Error,
      message: err.to_string(),
      location: None,
      path: None,
      sub_diagnostics: vec![],
      suggestions: vec![],
      context_name: None,
      module_path: None,
    }
  }
}

#[derive(Clone, Debug, PartialEq)]
pub enum LocalVar<'a> {
  Owned { name: &'a Identifier, typ: Term },
  Borrowed { name: &'a Identifier, typ: &'a Term },
  Index { typ: &'a Term },
  Forall { name: &'a Identifier, typ: &'a Term },
}

impl<'a> LocalVar<'a> {
  pub fn name(&self) -> Option<&Identifier> {
    use LocalVar::*;
    match self {
      Owned { name, .. } => Some(name),
      Borrowed { name, .. } => Some(name),
      Forall { name, .. } => Some(name),
      Index { .. } => None,
    }
  }
}

impl<'a> Typed for LocalVar<'a> {
  fn typ(&self) -> &Term {
    use LocalVar::*;
    match self {
      Owned { typ, .. } => typ,
      Borrowed { typ, .. } => typ,
      Forall { typ, .. } => typ,
      Index { typ } => typ,
    }
  }
}

impl<'a> AsVarRef for LocalVar<'a> {
  fn as_var_ref(&self) -> VarRef<'_> {
    VarRef::Local { typ: self.typ() }
  }
}

pub fn local_var<'a>(name: &'a Identifier, typ: &'a Term) -> LocalVar<'a> {
  LocalVar::Borrowed { name, typ }
}
pub fn local_forall<'a>(name: &'a Identifier, typ: &'a Term) -> LocalVar<'a> {
  LocalVar::Forall { name, typ }
}
pub fn local_index_var<'a>(typ: &'a Term) -> LocalVar<'a> {
  LocalVar::Index { typ }
}
pub fn local_var_owned<'a>(name: &'a Identifier, typ: Term) -> LocalVar<'a> {
  LocalVar::Owned { name, typ }
}

/// Owner struct of loaded modules
#[derive(Debug, Clone)]
pub struct LoadedModulesConfig {
  pub test_mode: bool,
  pub benchmark: bool,
}

impl Default for LoadedModulesConfig {
  fn default() -> Self {
    Self {
      test_mode: false,
      benchmark: false,
    }
  }
}

// `modules` is `Arc`-wrapped -- `LoadedModules` is deep-cloned once per
// checked/tested FILE (`core/src/lib.rs`'s `evaluate_one_test_file`/
// `check_files`, deliberately, to keep each file's capturing check
// isolated from every other file's -- see those call sites' own doc
// comments), and a plain `#[derive(Clone)]` over a `BTreeMap` of every
// loaded module's entire checked AST measured (via `valgrind
// --tool=callgrind`, AGENTS.md item 13) as 83-99% of an isolated
// profile window -- the single largest cost anywhere in this whole
// pipeline. `Module`'s own large fields are `Arc`-wrapped too (below),
// so this makes the outer map's clone itself close to free as well
// (bump one refcount) rather than merely cheaper (one B-tree-node touch
// per loaded module). The one live mutator (`add_module`) uses
// `Arc::make_mut` (copy-on-write); every read path is unaffected since
// `&Arc<Map<K,V>>` derefs to `&Map<K,V>` at every existing call site.
#[derive(Debug, Clone)]
pub struct LoadedModules {
  modules: Arc<Map<ModulePath, Module>>,
  builtins: Builtins,
  pub config: LoadedModulesConfig,
  search_paths: SearchPaths,
}

impl Display for LoadedModules {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    writeln!(f, "Loaded Modules:")?;
    for module in self.modules.values() {
      writeln!(f, "{}", module)?;
    }
    Ok(())
  }
}

impl LoadedModules {
  pub fn modules(&self) -> Vec<&Module> {
    self.modules.values().collect()
  }
  pub fn from(modules: Vec<Module>) -> Self {
    let modules = modules.into_iter().map(|m| (m.path().clone(), m)).collect();
    let builtins = Builtins::new();
    LoadedModules {
      modules: Arc::new(modules),
      builtins,
      config: Default::default(),
      search_paths: SearchPaths::empty(),
    }
  }
  pub fn test_mode(&self) -> bool {
    self.config.test_mode
  }
  pub fn set_test_mode(&mut self, test_mode: bool) {
    self.config.test_mode = test_mode;
  }
  pub fn search_paths(&self) -> &SearchPaths {
    &self.search_paths
  }
  pub fn set_search_paths(&mut self, paths: SearchPaths) {
    self.search_paths = paths;
  }
  pub fn get_module_mut(&mut self, path: &ModulePath) -> Option<&mut Module> {
    Arc::make_mut(&mut self.modules).get_mut(path)
  }
  pub fn get_module(&self, path: &ModulePath) -> Option<&Module> {
    self.modules.get(path)
  }

  pub fn extend(&mut self, ms: LoadedModules) {
    let other = Arc::unwrap_or_clone(ms.modules);
    Arc::make_mut(&mut self.modules).extend(other);
  }
  /// Use type_check_module to add modules
  pub fn add_module(&mut self, module: Module) {
    Arc::make_mut(&mut self.modules).insert(module.path().clone(), module);
  }
  /// Drop a registration, so a later `get_module` sees it as absent.
  /// `init_module`'s two-phase load replaces a provisional (parsed,
  /// unchecked) entry with its checked rebuild, and `load_module_from_text_at`
  /// short-circuits on `get_module`, so the entry has to go first.
  pub fn remove_module(&mut self, path: &ModulePath) {
    Arc::make_mut(&mut self.modules).remove(path);
  }
  pub fn global<'a>(&'a self, for_module: &'a ModulePath) -> Option<GlobalScope<'a>> {
    GlobalScope::for_module(for_module, self)
  }

  pub fn empty() -> LoadedModules {
    LoadedModules {
      modules: Arc::new(Map::new()),
      builtins: Builtins::new(),
      config: Default::default(),
      search_paths: SearchPaths::empty(),
    }
  }

  pub fn add_modules(&mut self, loaded_modules: Map<ModulePath, Module>) {
    Arc::make_mut(&mut self.modules).extend(loaded_modules);
  }

  pub fn builtins(&self) -> &Builtins {
    &self.builtins
  }

  pub(crate) fn scope_of_decls<'a>(
    &'a self,
    path: &'a ModulePath,
    decls: &'a Vec<SourceContext<Decl>>,
  ) -> GlobalScope<'a> {
    GlobalScope::from_decls(path, decls, self)
  }

  pub fn scopes(&self) -> LoadedScopes<'_> {
    LoadedScopes::new(self, self.config.test_mode)
  }
}
#[derive(Debug, Clone)]
pub struct Builtins {
  path: ModulePath,
  loc: SourceRange,
  sort_0: Term,
  sort_1: Term,
  pub(crate) type_map: Map<u64, Term>,
  pub(crate) prelude_path: ModulePath,
}
impl Default for Builtins {
  fn default() -> Self {
    Self::new()
  }
}

impl Builtins {
  pub fn new() -> Self {
    Builtins {
      path: mpt("'builtins"),
      loc: Default::default(),
      sort_0: sort0(),
      sort_1: sort1(),
      type_map: Map::new(),
      prelude_path: mpt("'prelude"),
    }
  }
  pub fn get_sort_u_term(&mut self, level: u64) -> &Term {
    if !self.type_map.contains_key(&level) {
      self.type_map.insert(level, sort_u(level));
    }
    self.type_map.get(&level).unwrap()
  }

  fn get_sort_0(&self) -> DefRef<'_> {
    DefRef {
      module: &self.path,
      name: NamePath::top("Prop"),
      full_path: NamePath::top("Prop"),
      term: &self.sort_0,
      typ: &self.sort_0,
      loc: &self.loc,
      vis: Visibility::Pub,
    }
  }

  fn get_sort_1(&self) -> DefRef<'_> {
    DefRef {
      module: &self.path,
      name: NamePath::top("Type"),
      full_path: NamePath::top("Type"),
      term: &self.sort_1,
      typ: &self.sort_1,
      loc: &self.loc,
      vis: Visibility::Pub,
    }
  }

  fn get_pred(&self) -> DefRef<'_> {
    DefRef {
      module: &self.path,
      name: NamePath::top("Pred"),
      full_path: NamePath::top("Pred"),
      term: &self.sort_0,
      typ: &self.sort_0,
      loc: &self.loc,
      vis: Visibility::Pub,
    }
  }
}

/// Owned scope data for a module, built from the module and its dependencies
#[derive(Debug, Clone)]
pub struct GlobalScopeData {
  pub module_path: ModulePath,
  /// Bare / current-module def names (`cons`, `List.cons`) — dotted
  /// `NamePath` keys, matching what a `NameRef::Np` spells.
  def_refs: Map<NamePath, (Term, Term, ModulePath)>,
  /// `Module::name`-qualified entries (`std::list::List.cons`) — what a
  /// `NameRef::Qn` spells. Always the spelling's own key; resolution maps
  /// spellings to defs, per-spelling identity is intentional.
  qualified_refs: Map<QualifiedName, (Term, Term, ModulePath)>,
  /// Transition-only: the pre-qualified-names flattened insert
  /// (`std.list.cons` as one dotted path). Legacy dotted spellings still
  /// resolve through this map until the corpus migrates to `::`
  /// (qualified-names.md Phase 4).
  legacy_flat_refs: Map<NamePath, (Term, Term, ModulePath)>,
  class_defs: Map<NamePath, (Identifier, Term, ModulePath)>,
  instances: Map<NamePath, Vec<Instance>>,
  inductives: Map<NamePath, Inductive>,
  classes: Map<NamePath, Inductive>,
  infixes: Map<Operator, Infix>,
  conflicts: Map<NamePath, Vec<ModulePath>>,
}

impl GlobalScopeData {
  pub fn from_module(module: &Module, loaded: &LoadedModules, test_mode: bool) -> Self {
    let builtins = &loaded.builtins;

    // Collect opens from current module and prelude
    let mut opens: Vec<&Open> = module
      .get_opens()
      .iter()
      .map(|ctx| ctx.value())
      .filter(|o| test_mode || !o.has_cfg_test_attr())
      .collect();
    let prelude = loaded.get_module(&builtins.prelude_path);
    if let Some(prelude) = prelude {
      opens = opens
        .into_iter()
        .chain(prelude.get_opens().iter().map(|ctx| ctx.value()))
        .collect();
    }

    // Build visible modules set: current + used + implicit
    let mut visible_modules: Map<&ModulePath, &Module> = Map::new();
    visible_modules.insert(module.path(), module);

    // Include explicitly used modules
    for use_decl in module.get_uses() {
      if !test_mode && use_decl.has_cfg_test_attr() {
        continue;
      }
      if let Some(mo) = loaded.get_module(&use_decl.module_path) {
        visible_modules.insert(mo.path(), mo);
      }
    }

    // Include default implicit modules: prelude, init, std
    let default_names: Vec<ModulePath> = vec![
      builtins.prelude_path.clone(),
      ModulePath::top("init"),
      ModulePath::top("std"),
    ];
    for default_name in &default_names {
      if let Some(mo) = loaded.get_module(default_name) {
        visible_modules.insert(mo.path(), mo);
      }
    }

    // Include re-exported modules from all visible modules
    {
      let re_exports: Vec<(ModulePath, ModulePath)> = visible_modules
        .values()
        .flat_map(|modu| {
          modu
            .get_pub_uses()
            .into_iter()
            .map(|use_| (modu.path().clone(), use_.module_path.clone()))
        })
        .collect();
      for (through_module, re_export_path) in re_exports {
        let _ = through_module; // TODO: prefix re-exported defs with through_module path
        if let Some(mo) = loaded.get_module(&re_export_path) {
          visible_modules.insert(mo.path(), mo);
        }
      }
    }

    // Flatten each `use` declaration's filter (including nested sub-module
    // imports, e.g. `use io {file {read}}`) into a map from module path to
    // the bare names it's allowed to contribute. `UseFilter::Bare` (no
    // braces, deprecated) allows everything, matching pre-brace-syntax
    // behavior.
    let filter_map = use_selection_map(
      module.get_uses().iter().map(|ctx| ctx.value()).collect(),
      test_mode,
    );

    // Make sub-modules named in a nested `use` filter (e.g. `io.file` from
    // `use io {file {read}}`) visible for qualified access too, not just
    // the top-level `use`d module.
    for sub_path in filter_map.keys() {
      if !visible_modules.contains_key(sub_path)
        && let Some(mo) = loaded.get_module(sub_path)
      {
        visible_modules.insert(mo.path(), mo);
      }
    }

    // Build def_refs from all visible modules
    let mut def_refs: Map<NamePath, (Term, Term, ModulePath)> = Map::new();
    let mut qualified_refs: Map<QualifiedName, (Term, Term, ModulePath)> = Map::new();
    let mut legacy_flat_refs: Map<NamePath, (Term, Term, ModulePath)> = Map::new();
    let mut bare_names: Map<NamePath, ModulePath> = Map::new();
    let mut conflicts: Map<NamePath, Vec<ModulePath>> = Map::new();

    for (_mod_path, modu) in &visible_modules {
      let is_current = modu.path() == module.path();
      // `None` = no `use` line names this module: the consumer itself, and
      // the ambient modules (`prelude`/`init`/`std` + their `pub use`
      // re-exports), which every file sees whole.
      let selection = filter_map.get(modu.path());
      let is_used = selection.is_some();
      // Which of this module's `full_path`s are constructors. A brace item
      // names one by its DOTTED spelling (`List.cons`); the type's own name
      // (`List`) also selects it, by the dotted-prefix rule.
      //
      // Ordinary inductives only, matching `declared_names_of` below: a
      // `struct`/`class` is an inductive here too, but the self-hosted
      // `decl_local_name` names the type itself and not its members, so
      // widening this set past `Generic` would let the scope accept a
      // `{mk}` the `use`-name check rejects.
      let constructor_paths: Set<NamePath> = modu
        .inductives()
        .into_iter()
        .filter(|ind| *ind.variant() == InductiveVariant::Generic)
        .flat_map(|ind| ind.constructors().into_iter().map(|c| c.name().clone()))
        .collect();

      for d in modu.get_def_refs(&opens, test_mode) {
        let bare_name = d.name.clone();
        // A brace item matches a declaration's OWN SPELLED NAME
        // (`List.length`) — never its last segment, so `use M {length}`
        // no longer reaches `List.length`. `full_path` is that spelling.
        let full_path = &d.full_path;
        let is_constructor = constructor_paths.contains(full_path);

        let selected_bare =
          is_current || selection.is_none_or(|s| s.selects_bare(full_path, is_constructor));
        let selected_qual =
          is_current || selection.is_none_or(|s| s.selects_qual(full_path, is_constructor));

        if !selected_bare && !selected_qual {
          continue;
        }

        // `priv` declarations are invisible from every module except the
        // one that defines them — see `visibility-declarations.md`.
        if !is_current && d.vis == Visibility::Priv {
          continue;
        }

        if !is_current && is_used {
          // New `::`-qualified spelling (`std::list::List.cons`) and the
          // transition-only flattened spelling (`std.list.cons`), side by
          // side — see the `qualified_refs`/`legacy_flat_refs` field docs.
          if selected_qual {
            qualified_refs.insert(
              QualifiedName {
                module: modu.path().clone(),
                name: bare_name.clone(),
              },
              (d.typ.clone(), d.term.clone(), d.module.clone()),
            );
            legacy_flat_refs.insert(
              NamePath::new(
                modu
                  .path()
                  .segments()
                  .iter()
                  .cloned()
                  .chain(bare_name.segments().iter().cloned())
                  .collect(),
              ),
              (d.typ.clone(), d.term.clone(), d.module.clone()),
            );
          }

          // A brace-less `use M` / `use M {}` selects nothing BARE — that
          // is the difference between it and `use M {*}`.
          if !selected_bare {
            continue;
          }

          match bare_names.get(&bare_name) {
            Some(prev_module) if prev_module != modu.path() => {
              def_refs.remove(&bare_name);
              conflicts
                .entry(bare_name.clone())
                .or_default()
                .push(prev_module.clone());
              conflicts
                .entry(bare_name)
                .or_default()
                .push(modu.path().clone());
            }
            None => {
              bare_names.insert(bare_name.clone(), modu.path().clone());
              def_refs.insert(bare_name, (d.typ.clone(), d.term.clone(), d.module.clone()));
            }
            _ => {}
          }
        } else {
          def_refs.insert(
            d.name.clone(),
            (d.typ.clone(), d.term.clone(), d.module.clone()),
          );
        }
      }
    }

    def_refs.insert(
      NamePath::top("Type"),
      (
        builtins.get_sort_1().typ.clone(),
        builtins.get_sort_1().term.clone(),
        builtins.get_sort_1().module.clone(),
      ),
    );
    def_refs.insert(
      NamePath::top("Prop"),
      (
        builtins.get_sort_0().typ.clone(),
        builtins.get_sort_0().term.clone(),
        builtins.get_sort_0().module.clone(),
      ),
    );
    def_refs.insert(
      NamePath::top("Pred"),
      (
        builtins.get_sort_0().typ.clone(),
        builtins.get_sort_0().term.clone(),
        builtins.get_sort_0().module.clone(),
      ),
    );

    // Build class_defs from all visible modules
    let class_defs: Map<NamePath, (Identifier, Term, ModulePath)> = visible_modules
      .iter()
      .flat_map(|(_path, modu)| {
        modu
          .get_class_def_refs(&opens)
          .into_iter()
          .map(|d| {
            (
              d.full_name.clone(),
              (d.name.clone(), d.typ.clone(), module.path().clone()),
            )
          })
          .collect::<Vec<_>>()
      })
      .collect();

    // Build instances from all visible modules, minus the ones this
    // consumer may not use. An instance's visibility follows the same
    // boundary as a declaration's (`pub` everywhere, `priv` only in its
    // own module, the default only in its own mote); a hidden instance is
    // simply not a candidate, so `Copy` fails closed and dictionary
    // dispatch reports "no instance" rather than silently using another
    // mote's. `from_modules` (the whole-program scope the evaluator uses)
    // has no single consumer and stays unfiltered -- a documented gap in
    // `plans/implementations/visibility-declarations.md`.
    let consumer = module.path();
    let instances: Map<NamePath, Vec<Instance>> = visible_modules
      .iter()
      .flat_map(|(path, modu)| {
        modu
          .instances
          .iter()
          .filter(|ins| instance_visible_from(consumer, path, ins.value().vis))
          .map(|ins| (ins.class_name.clone(), ins.value().clone()))
      })
      .fold(Map::new(), merge_push_instance);

    // Build inductives from all visible modules
    let inductives: Map<NamePath, Inductive> = visible_modules
      .iter()
      .flat_map(|(_path, modu)| {
        modu
          .inductives()
          .into_iter()
          .map(|ind| (ind.name.clone(), ind.clone()))
      })
      .collect();

    // Build classes from all visible modules
    let classes: Map<NamePath, Inductive> = visible_modules
      .iter()
      .flat_map(|(_path, modu)| {
        modu
          .classes()
          .into_iter()
          .map(|class| (class.name.clone(), class.clone()))
      })
      .collect();

    // Build infixes from all visible modules
    let infixes: Map<Operator, Infix> = visible_modules
      .iter()
      .flat_map(|(_path, modu)| {
        modu
          .infix()
          .into_iter()
          .map(|ctx| (ctx.value.operator.clone(), ctx.value().clone()))
      })
      .collect();

    GlobalScopeData {
      module_path: module.path().clone(),
      def_refs,
      qualified_refs,
      legacy_flat_refs,
      class_defs,
      instances,
      inductives,
      classes,
      infixes,
      conflicts,
    }
  }
}

/// Merge a flattened `(ModulePath, Selection)` entry into the consumer's
/// selection map. A file may `use M` more than once; the union of what
/// those lines select is what `M` ends up contributing.
fn merge_selection(map: &mut Map<ModulePath, Selection>, path: ModulePath, selection: Selection) {
  match map.get_mut(&path) {
    None => {
      map.insert(path, selection);
    }
    Some(existing) => existing.merge(&selection),
  }
}

fn merge_push_instance<K, V>(mut map: Map<K, Vec<V>>, (key, value): (K, V)) -> Map<K, Vec<V>>
where
  K: Display + Eq + Ord + Hash + Clone,
{
  if let Some(v) = map.get_mut(&key) {
    v.push(value);
  } else {
    map.insert(key, vec![value]);
  }
  map
}

/// Owner of all loaded scope data, built eagerly from LoadedModules
pub struct LoadedScopes<'a> {
  loaded: &'a LoadedModules,
  scopes: Map<ModulePath, GlobalScopeData>,
}

impl<'a> LoadedScopes<'a> {
  pub fn new(loaded: &'a LoadedModules, test_mode: bool) -> Self {
    let mut scopes = Map::new();
    let module_paths: Vec<ModulePath> = loaded.modules.keys().cloned().collect();
    for path in module_paths {
      if let Some(module) = loaded.get_module(&path) {
        let data = GlobalScopeData::from_module(module, loaded, test_mode);
        scopes.insert(path, data);
      }
    }
    Self { loaded, scopes }
  }

  pub fn global(&'a self, path: &'a ModulePath) -> Option<GlobalScope<'a>> {
    let data = self.scopes.get(path)?;
    let all_scopes = self.scopes.iter().collect();
    Some(GlobalScope::from_data(path, data, self.loaded, all_scopes))
  }
}

/// Scope for a module
#[derive(Debug, Clone)]
pub struct GlobalScope<'a> {
  modules: Map<&'a ModulePath, &'a Module>,
  loaded: &'a LoadedModules,
  current_path: &'a ModulePath,
  def_refs: Map<NamePath, DefRef<'a>>,
  qualified_refs: Map<QualifiedName, DefRef<'a>>,
  legacy_flat_refs: Map<NamePath, DefRef<'a>>,
  pub(crate) class_defs: Map<NamePath, ClassDefRef<'a>>,
  pub(crate) instances: Map<&'a NamePath, Vec<&'a Instance>>,
  inductives: Map<&'a NamePath, &'a Inductive>,
  classes: Map<&'a NamePath, &'a Inductive>,
  infixes: Map<&'a Operator, &'a Infix>,
  all_scopes: Map<&'a ModulePath, &'a GlobalScopeData>,
  conflicts: Map<NamePath, Vec<ModulePath>>,
}

impl<'a> GlobalScope<'a> {
  pub fn from_decls(
    path: &'a ModulePath,
    decls: &'a Vec<SourceContext<Decl>>,
    loaded: &'a LoadedModules,
  ) -> GlobalScope<'a> {
    let test_mode = loaded.config.test_mode;
    let uses: Vec<&Use> = decls
      .iter()
      .filter_map(|ctx| match ctx.value() {
        Decl::Use(u) if test_mode || !u.has_cfg_test_attr() => Some(u),
        _ => None,
      })
      .collect();
    let mut opens: Vec<&Open> = decls
      .iter()
      .filter_map(|ctx| match ctx.value() {
        Decl::Open(u) if test_mode || !u.has_cfg_test_attr() => Some(u),
        _ => None,
      })
      .collect();
    let builtins = &loaded.builtins;
    let prelude = loaded.get_module(&builtins.prelude_path);
    let mut implicit: Map<&ModulePath, &Module> = Map::new();
    if let Some(prelude) = prelude {
      opens = opens
        .into_iter()
        .chain(prelude.get_opens().iter().map(|ctx| ctx.value()))
        .collect();
      implicit.insert(&builtins.prelude_path, prelude);
    }
    let default_implicit = vec![ModulePath::top("init"), ModulePath::top("std")];
    for name in default_implicit {
      if let Some(mo) = loaded.get_module(&name) {
        implicit.insert(mo.path(), mo);
      }
    }
    let mut modules = Self::load_modules(&uses, loaded);
    modules.extend(implicit);
    // Include re-exported modules from all visible modules
    {
      let re_exports: Vec<(ModulePath, ModulePath)> = modules
        .values()
        .flat_map(|modu| {
          modu
            .get_pub_uses()
            .into_iter()
            .map(|use_| (modu.path().clone(), use_.module_path.clone()))
        })
        .collect();
      for (_through_module, re_export_path) in re_exports {
        if let Some(mo) = loaded.get_module(&re_export_path) {
          modules.insert(mo.path(), mo);
        }
      }
    }

    let empty_all_scopes: Map<&ModulePath, &GlobalScopeData> = Map::new();
    let used_set: Set<ModulePath> = uses.iter().map(|u| u.module_path.clone()).collect();
    let mut global = GlobalScope::from_modules(
      path,
      modules,
      opens.clone(),
      loaded,
      empty_all_scopes,
      &used_set,
      loaded.test_mode(),
    );
    for ctx in decls {
      global.load_decl(ctx, &opens, path);
    }
    global
  }
  fn load_modules(uses: &Vec<&Use>, loaded: &'a LoadedModules) -> Map<&'a ModulePath, &'a Module> {
    let modules: Map<&ModulePath, &Module> = uses
      .iter()
      .map(|u| {
        let m = loaded
          .get_module(&u.module_path)
          .unwrap_or_else(|| panic!("uses unloaded module: {}", u.module_path));
        (m.path(), m)
      })
      .collect();
    modules
  }
  pub fn for_module(path: &'a ModulePath, loaded: &'a LoadedModules) -> Option<GlobalScope<'a>> {
    let builtins = &loaded.builtins;
    let current_module = loaded.modules.iter().find(|(k, _)| k == &path)?.1;

    // Collect opens from current module and prelude only
    let test_mode = loaded.config.test_mode;
    let mut opens: Vec<&Open> = current_module
      .get_opens()
      .iter()
      .map(|ctx| ctx.value())
      .filter(|o| test_mode || !o.has_cfg_test_attr())
      .collect();
    let prelude = loaded.get_module(&builtins.prelude_path);
    if let Some(prelude) = prelude {
      opens = opens
        .into_iter()
        .chain(prelude.get_opens().iter().map(|ctx| ctx.value()))
        .collect();
    }

    // Collect explicitly used modules
    let uses: Vec<&Use> = current_module
      .get_uses()
      .iter()
      .map(|ctx| ctx.value())
      .filter(|u| test_mode || !u.has_cfg_test_attr())
      .collect();
    let used_set: Set<ModulePath> = uses.iter().map(|u| u.module_path.clone()).collect();

    let mut modules: Map<&ModulePath, &Module> = Map::new();

    // Always include current module
    modules.insert(path, current_module);

    // Include explicitly used modules
    for use_decl in uses {
      if let Some(mo) = loaded.get_module(&use_decl.module_path) {
        modules.insert(&use_decl.module_path, mo);
      }
    }

    // Include default implicit modules: prelude, init, std
    let default_names: Vec<ModulePath> = vec![
      builtins.prelude_path.clone(),
      ModulePath::top("init"),
      ModulePath::top("std"),
    ];
    for default_name in default_names {
      if let Some(mo) = loaded.get_module(&default_name) {
        let mo_path = mo.path();
        modules.insert(mo_path, mo);
      }
    }
    // Include re-exported modules from all visible modules
    {
      let re_exports: Vec<(ModulePath, ModulePath)> = modules
        .values()
        .flat_map(|modu| {
          modu
            .get_pub_uses()
            .into_iter()
            .map(|use_| (modu.path().clone(), use_.module_path.clone()))
        })
        .collect();
      for (_through_module, re_export_path) in re_exports {
        if let Some(mo) = loaded.get_module(&re_export_path) {
          modules.insert(mo.path(), mo);
        }
      }
    }

    let empty_all_scopes: Map<&ModulePath, &GlobalScopeData> = Map::new();
    Some(GlobalScope::from_modules(
      path,
      modules,
      opens,
      loaded,
      empty_all_scopes,
      &used_set,
      loaded.test_mode(),
    ))
  }
  fn from_modules(
    current_path: &'a ModulePath,
    modules: Map<&'a ModulePath, &'a Module>,
    opens: Vec<&'a Open>,
    loaded: &'a LoadedModules,
    all_scopes: Map<&'a ModulePath, &'a GlobalScopeData>,
    used_modules: &Set<ModulePath>,
    test_mode: bool,
  ) -> Self {
    let builtins = &loaded.builtins;

    let mut def_refs: Map<NamePath, DefRef<'a>> = Map::new();
    let mut qualified_refs: Map<QualifiedName, DefRef<'a>> = Map::new();
    let mut legacy_flat_refs: Map<NamePath, DefRef<'a>> = Map::new();
    let mut bare_names: Map<NamePath, ModulePath> = Map::new();
    let mut conflicts: Map<NamePath, Vec<ModulePath>> = Map::new();

    for (mp_mod, module) in &modules {
      let is_current = **mp_mod == *current_path;
      let is_used = !is_current && used_modules.contains(mp_mod);

      for d in module.get_def_refs(&opens, test_mode) {
        // `priv` declarations are invisible from every module except the
        // one that defines them — see `visibility-declarations.md`.
        // `PackagePrivate` (the default) and `Pub` are unfiltered here (no
        // package-boundary enforcement exists yet).
        if !is_current && d.vis == Visibility::Priv {
          continue;
        }
        if is_used {
          let bare_name = d.name.clone();
          let qualified_def = DefRef {
            name: bare_name.clone(),
            full_path: d.full_path.clone(),
            typ: d.typ,
            term: d.term,
            module: d.module,
            loc: d.loc,
            vis: d.vis,
          };
          let qualified_name = QualifiedName {
            module: module.path().clone(),
            name: bare_name.clone(),
          };
          qualified_refs.insert(qualified_name.clone(), qualified_def);
          legacy_flat_refs.insert(
            qualified_name.to_flat_name_path(),
            DefRef {
              name: qualified_name.to_flat_name_path(),
              full_path: d.full_path.clone(),
              typ: d.typ,
              term: d.term,
              module: d.module,
              loc: d.loc,
              vis: d.vis,
            },
          );

          match bare_names.get(&bare_name) {
            Some(prev_mod) if prev_mod != module.path() => {
              def_refs.remove(&bare_name);
              conflicts
                .entry(bare_name.clone())
                .or_default()
                .extend([prev_mod.clone(), module.path().clone()]);
            }
            None => {
              bare_names.insert(bare_name.clone(), module.path().clone());
              def_refs.insert(bare_name, d);
            }
            _ => {}
          }
        } else {
          def_refs.insert(d.name.clone(), d);
        }
      }
    }

    def_refs.insert(NamePath::top("Type"), builtins.get_sort_1());
    def_refs.insert(NamePath::top("Prop"), builtins.get_sort_0());
    def_refs.insert(NamePath::top("Pred"), builtins.get_pred());

    let class_defs = modules
      .iter()
      .flat_map(|(_path, module)| module.get_class_def_refs(&opens).into_iter())
      .map(|d| (d.full_name.clone(), d))
      .collect();
    let classes: Map<&'a NamePath, &'a Inductive> = modules
      .iter()
      .flat_map(|(_path, module)| {
        module
          .classes()
          .into_iter()
          .map(|class| (&class.name, class))
      })
      .collect();
    let inductives: Map<&'a NamePath, &'a Inductive> = modules
      .iter()
      .flat_map(|(_path, module)| module.inductives().into_iter().map(|ind| (&ind.name, ind)))
      .collect();
    let instances: Map<&'a NamePath, Vec<&'a Instance>> = modules
      .iter()
      .flat_map(|(_path, module)| {
        module
          .instances
          .iter()
          .map(|ins| (&ins.class_name, ins.value()))
      })
      .fold(Map::new(), merge_push);
    let infixes = modules
      .iter()
      .flat_map(|(_path, module)| module.infix())
      .map(|d| (&d.value.operator, d.value()))
      .collect();

    GlobalScope {
      infixes,
      modules,
      loaded,
      current_path,
      def_refs,
      qualified_refs,
      legacy_flat_refs,
      class_defs,
      instances,
      classes,
      inductives,
      all_scopes,
      conflicts,
    }
  }

  fn from_data(
    current_path: &'a ModulePath,
    data: &'a GlobalScopeData,
    loaded: &'a LoadedModules,
    all_scopes: Map<&'a ModulePath, &'a GlobalScopeData>,
  ) -> Self {
    // Build borrowed DefRefs from owned data
    let from_owned = |name: &NamePath, typ: &'a Term, term: &'a Term, module: &'a ModulePath| {
      (
        name.clone(),
        DefRef {
          name: name.clone(),
          full_path: name.clone(),
          typ,
          term,
          module,
          loc: default_source_range(),
          // `data.def_refs` never contains `Priv` entries from other
          // modules to begin with (filtered out in `from_module`), so
          // any placeholder non-`Priv` value is safe here.
          vis: Visibility::Pub,
        },
      )
    };
    let def_refs: Map<NamePath, DefRef<'a>> = data
      .def_refs
      .iter()
      .map(|(name, (typ, term, module))| from_owned(name, typ, term, module))
      .collect();
    let qualified_refs: Map<QualifiedName, DefRef<'a>> = data
      .qualified_refs
      .iter()
      .map(|(qn, (typ, term, module))| {
        (
          qn.clone(),
          from_owned(&qn.to_flat_name_path(), typ, term, module).1,
        )
      })
      .collect();
    let legacy_flat_refs: Map<NamePath, DefRef<'a>> = data
      .legacy_flat_refs
      .iter()
      .map(|(name, (typ, term, module))| from_owned(name, typ, term, module))
      .collect();

    // Build borrowed ClassDefRefs from owned data
    let class_defs: Map<NamePath, ClassDefRef<'a>> = data
      .class_defs
      .iter()
      .filter_map(|(name, (short_name, typ, _module_path))| {
        // Extract class name from full name (first component)
        let class_name = if name.len() > 1 {
          let ids = name.clone().to_vec();
          NamePath::new(ids[..1].to_vec())
        } else {
          name.clone()
        };
        let class = data
          .classes
          .get(&class_name)
          .or_else(|| data.classes.values().find(|c| c.name == class_name))?;
        Some((
          name.clone(),
          ClassDefRef {
            full_name: name.clone(),
            name: short_name,
            typ,
            class,
          },
        ))
      })
      .collect();

    // Build borrowed references from owned data
    let inductives: Map<&'a NamePath, &'a Inductive> = data.inductives.iter().collect();

    let classes: Map<&'a NamePath, &'a Inductive> = data.classes.iter().collect();

    let instances: Map<&'a NamePath, Vec<&'a Instance>> = data
      .instances
      .iter()
      .map(|(class_name, instances)| (class_name, instances.iter().collect()))
      .collect();

    let infixes: Map<&'a Operator, &'a Infix> = data.infixes.iter().collect();

    let conflicts = data.conflicts.clone();

    GlobalScope {
      infixes,
      modules: Map::new(),
      loaded,
      current_path,
      def_refs,
      qualified_refs,
      legacy_flat_refs,
      class_defs,
      instances,
      classes,
      inductives,
      all_scopes,
      conflicts,
    }
  }

  pub fn get_module_scope(&self, module_path: &'a ModulePath) -> Option<GlobalScope<'a>> {
    let data = self.all_scopes.get(module_path)?;
    let all_scopes = self.all_scopes.clone();
    Some(GlobalScope::from_data(
      module_path,
      data,
      self.loaded,
      all_scopes,
    ))
  }

  pub fn scope(&'a self) -> Scope<'a> {
    Scope::new(self)
  }

  pub fn builtins(&self) -> &Builtins {
    &self.loaded.builtins
  }
  pub fn current_path(&self) -> &ModulePath {
    self.current_path
  }

  pub fn prelude(&self) -> Option<&Module> {
    self.get_module(&self.loaded.builtins.prelude_path)
  }
  pub fn instances(&self) -> Vec<(&NamePath, &Vec<&Instance>)> {
    self.instances.iter().map(|(c, i)| (*c, i)).collect()
  }

  pub fn get_module(&self, path: &ModulePath) -> Option<&Module> {
    self.modules.get(path).copied()
  }

  pub fn inductives(&self) -> Vec<&Inductive> {
    self.inductives.values().copied().collect()
  }
  pub fn classes(&self) -> Vec<&Inductive> {
    self.classes.values().copied().collect()
  }
  pub fn modules(&self) -> Vec<&Module> {
    self.modules.values().copied().collect()
  }
  pub fn all_known_names(&self) -> Set<&NamePath> {
    let mut names: Set<&NamePath> = self.def_refs.keys().collect();
    names.extend(self.inductives.keys().copied());
    names.extend(self.legacy_flat_refs.keys());
    names.extend(self.class_defs.keys());
    names
  }

  pub fn infix(&self) -> Vec<(&Operator, &SourceContext<Infix>)> {
    self
      .modules
      .values()
      .flat_map(|v| v.infix.iter().collect::<Vec<_>>())
      .collect()
  }

  pub fn find_class_def(&'_ self, name: &NamePath) -> Option<&'_ ClassDefRef<'_>> {
    self.class_defs.get(name)
  }

  pub fn find_inductive(&self, name: &NamePath) -> Option<&Inductive> {
    let inductive = self.inductives.get(name)?;
    Some(inductive)
  }

  pub fn find_instance(&self, ins_key: &InstanceKey) -> Option<&Instance> {
    let mut visiting = Set::default();
    self.find_instance_with_visiting(ins_key, &mut visiting)
  }

  pub fn find_instance_with_visiting(
    &self,
    ins_key: &InstanceKey,
    visiting: &mut Set<String>,
  ) -> Option<&Instance> {
    let class = &self.find_inductive(&ins_key.class)?;
    let instance = self.instances.get(&ins_key.class).and_then(|instances| {
      instances
        .iter()
        .find(|ins| ins.matches(ins_key, class, self, visiting))
    })?;
    Some(instance)
  }
  pub fn find_infix(&self, op: &Operator) -> Result<&Infix, ScopeError> {
    let infix = self
      .infixes
      .get(op)
      .ok_or_else(|| ScopeError::OperatorNotDefined(op.clone()))?;
    Ok(infix)
  }
  pub fn find_ref(&'_ self, name: &NamePath) -> Option<&DefRef<'_>> {
    self
      .def_refs
      .get(name)
      // Transition fallback: the pre-qualified-names flattened insert
      // (`std.list.cons`), so legacy dotted spellings still resolve until
      // the corpus migrates to `::` (qualified-names.md Phase 4).
      .or_else(|| self.legacy_flat_refs.get(name))
  }
  /// `Module::name`-qualified lookup (`std::list::List.cons`) — what a
  /// `NameRef::Qn` spells.
  pub fn find_qualified_ref(&'_ self, name: &QualifiedName) -> Option<&DefRef<'_>> {
    self.qualified_refs.get(name)
  }
  /// Search for a term in ANY module scope (transitive dependencies).
  /// Returns the term from the def if found in any loaded module.
  pub fn find_term_transitive(&self, name: &NamePath) -> Option<&Term> {
    if let Some(def) = self.find_ref(name) {
      return Some(def.term);
    }
    for (_mod_path, mod_data) in self.all_scopes.iter() {
      if let Some((_typ, term, _module)) = mod_data
        .def_refs
        .get(name)
        .or_else(|| mod_data.legacy_flat_refs.get(name))
      {
        return Some(term);
      }
    }
    None
  }
  /// Try to resolve a class method reference for the given name and type.
  /// Returns the instance definition reference, or an error.
  fn resolve_class_method<'s>(
    &'s self,
    _name: &NamePath,
    typ: &Term,
    def: &'s ClassDefRef<'s>,
  ) -> Result<VarRef<'s>, ScopeError> {
    let key = derive_instance_key(def, typ)?;
    let instance = self
      .find_instance(&key)
      .ok_or_else(|| ScopeError::InstanceNotFound(key.clone()))?;
    let ins_def_name = instance
      .name
      .extend_borrowed(&NamePath::single(def.name.clone()));
    let ins_def: &'s DefRef<'s> = self
      .find_ref(&ins_def_name)
      .ok_or(ScopeError::PathNotFound(ins_def_name))?;
    let method_constraints = def.method_constraints();
    Ok(VarRef::UpdateRef {
      new_path: &ins_def.name,
      typ: ins_def.typ,
      term: ins_def.term,
      method_constraints,
    })
  }

  pub fn find_any_ref(&'_ self, name: &NamePath, typ: &Term) -> Result<VarRef<'_>, ScopeError> {
    if let Some(candidates) = self.conflicts.get(name) {
      return Err(ScopeError::AmbiguousName {
        name: name.clone(),
        candidates: candidates.clone(),
      });
    }
    if let Some(def) = self.find_ref(name) {
      Ok(def.to_var_ref())
    } else if let Some(def) = self.find_class_def(name) {
      let result = self.resolve_class_method(name, typ, def);
      // Fallback: if IndexedMonad resolution fails, try Monad
      if result.is_err() && is_indexed_monad_method(name) {
        if let Some(monad_name) = to_monad_name(name) {
          if let Some(monad_def) = self.find_class_def(&monad_name) {
            return self.resolve_class_method(&monad_name, typ, monad_def);
          }
        }
      }
      result
    } else {
      Err(ScopeError::PathNotFound(name.clone()))
    }
  }
  pub fn find_any_name_ref(&'_ self, nref: &NameRef, typ: &Term) -> Result<VarRef<'_>, ScopeError> {
    if let Some(i) = nref.clone().to_name_path() {
      let var = self.find_any_ref(&i, typ)?;
      Ok(var)
    } else if let Some(qn) = nref.to_qualified() {
      let def = self
        .find_qualified_ref(qn)
        .ok_or_else(|| ScopeError::PathNotFound(qn.to_flat_name_path()))?;
      Ok(def.to_var_ref())
    } else if let NameRef::Op(op) = nref {
      let infix = self.find_infix(op)?;
      let var = self.find_any_ref(&infix.name, typ)?;
      Ok(var)
    } else if let NameRef::Macro(name) = nref {
      let path = NamePath::single(name.clone());
      let var = self.find_any_ref(&path, typ)?;
      Ok(var)
    } else {
      Err(nref_error(nref.clone()))
    }
  }

  /// Resolve a class method name to the first available instance's implementation term.
  /// Used by the evaluator when the type checker cannot resolve a class method to a
  /// concrete instance (e.g., constrained instances with abstract type variables).
  pub fn resolve_class_method_instance(&self, name: &NamePath) -> Option<&Term> {
    let class_def = self.find_class_def(name)?;
    let class_name = class_def.class.name();
    let instances = self.instances.get(class_name)?;
    for instance in instances.iter() {
      if instance.impls_map.contains_key(class_def.name) {
        let method_name = instance
          .name
          .clone()
          .extend(NamePath::single(class_def.name.clone()));
        let def = self.find_ref(&method_name)?;
        return Some(def.term);
      }
    }
    None
  }

  pub fn find_any_name_ref_with_constraints(
    &'_ self,
    nref: &NameRef,
    typ: &Term,
    constraints: &[TypeConstraint],
  ) -> Result<VarRef<'_>, ScopeError> {
    if let Some(i) = nref.clone().to_name_path() {
      let var = self.find_any_ref_with_constraints(&i, typ, constraints)?;
      Ok(var)
    } else if let Some(qn) = nref.to_qualified() {
      let def = self
        .find_qualified_ref(qn)
        .ok_or_else(|| ScopeError::PathNotFound(qn.to_flat_name_path()))?;
      Ok(def.to_var_ref())
    } else if let NameRef::Op(op) = nref {
      let infix = self.find_infix(op)?;
      let var = self.find_any_ref_with_constraints(&infix.name, typ, constraints)?;
      Ok(var)
    } else if let NameRef::Macro(name) = nref {
      let path = NamePath::single(name.clone());
      let var = self.find_any_ref_with_constraints(&path, typ, constraints)?;
      Ok(var)
    } else {
      Err(nref_error(nref.clone()))
    }
  }

  pub fn find_any_ref_with_constraints(
    &'_ self,
    name: &NamePath,
    typ: &Term,
    constraints: &[TypeConstraint],
  ) -> Result<VarRef<'_>, ScopeError> {
    if let Some(candidates) = self.conflicts.get(name) {
      return Err(ScopeError::AmbiguousName {
        name: name.clone(),
        candidates: candidates.clone(),
      });
    }
    if let Some(def) = self.find_ref(name) {
      Ok(def.to_var_ref())
    } else if let Some(def) = self.find_class_def(name) {
      let result = self.resolve_class_method_with_constraints(name, typ, def, constraints);
      if result.is_err() && is_indexed_monad_method(name) {
        if let Some(monad_name) = to_monad_name(name) {
          if let Some(monad_def) = self.find_class_def(&monad_name) {
            return self.resolve_class_method_with_constraints(
              &monad_name,
              typ,
              monad_def,
              constraints,
            );
          }
        }
      }
      result
    } else {
      Err(ScopeError::PathNotFound(name.clone()))
    }
  }

  fn resolve_class_method_with_constraints(
    &'_ self,
    _name: &NamePath,
    typ: &Term,
    def: &ClassDefRef,
    constraints: &[TypeConstraint],
  ) -> Result<VarRef<'_>, ScopeError> {
    let maybe_key = derive_instance_key(def, typ);
    // Check constraints for a matching class — produce a ClassMethod ref
    // for runtime resolution even if derive_instance_key failed.
    for constraint in constraints {
      if *constraint.class() == *def.class.name() {
        if let Some(ty) = constraint.vars().first() {
          let class_param_name = def.class.params.first().map(|p| p.name.clone());
          let param_name = class_param_name.unwrap_or_else(|| ty.clone());
          let constrained_key = InstanceKey::new(
            constraint.class().clone(),
            vec![],
            vec![crate::term::param(
              param_name,
              Term::Var {
                name: NameRef::Id(ty.clone()),
              },
            )],
          );
          if let Some(instance) = self.find_instance(&constrained_key) {
            let ins_def_name = instance
              .name
              .extend_borrowed(&NamePath::single(def.name.clone()));
            let ins_def = self
              .find_ref(&ins_def_name)
              .ok_or(ScopeError::PathNotFound(ins_def_name))?;
            return Ok(ins_def.to_update_ref());
          }
          // No concrete instance found for the type variable, but the
          // constraint guarantees one exists. Produce a ClassMethod ref
          // for runtime resolution.
          let method_name = def.name.clone();
          let class_name = def.class.name().clone();
          return Ok(VarRef::ClassMethod {
            class_name,
            method_name,
            type_var: ty.clone(),
            typ: typ.clone(),
          });
        }
      }
    }
    // No matching constraint found, try the concrete key (if it was derived)
    if let Ok(key) = maybe_key {
      if let Some(instance) = self.find_instance(&key) {
        let ins_def_name = instance
          .name
          .extend_borrowed(&NamePath::single(def.name.clone()));
        let ins_def = self
          .find_ref(&ins_def_name)
          .ok_or(ScopeError::PathNotFound(ins_def_name))?;
        return Ok(ins_def.to_update_ref());
      }
      Err(ScopeError::InstanceNotFound(key.clone()))
    } else {
      Err(maybe_key.unwrap_err().into())
    }
  }

  fn load_decl<'o>(
    &mut self,
    ctx: &'a SourceContext<Decl>,
    opens: &Vec<&'o Open>,
    module: &'a ModulePath,
  ) {
    self.load_decl_inner(ctx.value(), &ctx.loc, opens, module);
  }

  /// Core of `load_decl`, taking the declaration and its source location
  /// separately so `Decl::ScopedOpen` can recurse into its boxed inner
  /// declaration with a locally-synthesized `Open` chained onto `opens`
  /// (the synthesized `Open` only needs to live for this call, not for
  /// `'a`, hence the independent `'o` lifetime).
  fn load_decl_inner<'o>(
    &mut self,
    decl: &'a Decl,
    loc: &'a SourceRange,
    opens: &Vec<&'o Open>,
    module: &'a ModulePath,
  ) {
    match decl {
      Decl::WithBody { decls, .. } => {
        // Register the block's inner declarations under their already
        // block-prefixed names. The block-relative bare aliases are NOT
        // added to `def_refs`: that table also feeds elaboration's
        // `known_names`, and adding `map`/`run`/... there changed how
        // loaded modules' class instances elaborated. Bare sibling
        // resolution inside the block is the checker's scoped-open
        // conversion (and the self-hosted lowerer's job).
        for d in decls {
          self.load_decl_inner(d, loc, opens, module);
        }
      }
      Decl::ScopedOpen {
        path,
        filter,
        decl: inner,
        ..
      } => {
        let synthetic_open = Open {
          source_location: loc.clone(),
          path: path.clone(),
          filter: filter.clone(),
          attributes: vec![],
        };
        let augmented_opens: Vec<&Open> = opens
          .iter()
          .copied()
          .chain(std::iter::once(&synthetic_open))
          .collect();
        self.load_decl_inner(inner, loc, &augmented_opens, module);
      }
      Decl::Def(def) | Decl::DefMacro(def) => {
        let name = &def.name;
        let names = name.open(opens);
        let def_refs: Map<NamePath, DefRef> = names
          .iter()
          .map(|name| DefRef {
            name: name.clone(),
            full_path: def.name.clone(),
            typ: &def.typ,
            term: &def.term,
            module,
            loc,
            vis: def.vis,
          })
          .chain([DefRef {
            name: name.clone(),
            full_path: name.clone(),
            typ: &def.typ,
            term: &def.term,
            module,
            loc,
            vis: def.vis,
          }])
          .map(|d| (d.name.clone(), d))
          .collect();
        self.def_refs.extend(def_refs);
      }
      Decl::Type(ind) => {
        self.inductives.insert(&ind.name, ind);
        let def_refs: Map<NamePath, DefRef> = ind
          .constructors
          .iter()
          .flat_map(|cons| {
            let name = &cons.name;

            let names = name.open(opens);
            let refs = names
              .iter()
              .map(|name| DefRef {
                name: name.clone(),
                full_path: cons.name.clone(),
                typ: &cons.typ,
                term: &cons.term,
                module,
                loc,
                vis: ind.vis,
              })
              .chain([DefRef {
                name: name.clone(),
                full_path: name.clone(),
                typ: &cons.typ,
                term: &cons.term,
                module,
                loc,
                vis: ind.vis,
              }])
              .collect::<Vec<DefRef>>();

            if ind.variant == InductiveVariant::Class {
              let class_refs = cons
                .params
                .iter()
                .flat_map(|class_def| {
                  let def_name = ind
                    .name
                    .extend_borrowed(&NamePath::single(class_def.name.clone()));
                  let names = def_name.open(opens);
                  names
                    .into_iter()
                    .map(|path| class_def_ref(path, &class_def.name, &class_def.typ, ind))
                    .chain([class_def_ref(
                      def_name,
                      &class_def.name,
                      &class_def.typ,
                      ind,
                    )])
                    .collect::<Vec<ClassDefRef>>()
                })
                .map(|c| (c.full_name.clone(), c))
                .collect::<Vec<(NamePath, ClassDefRef)>>();
              self.class_defs.extend(class_refs);
              vec![]
            } else {
              refs
            }
          })
          .chain([DefRef {
            name: ind.name.clone(),
            full_path: ind.name.clone(),
            typ: &ind.typ,
            term: &ind.term,
            module,
            loc,
            vis: ind.vis,
          }])
          .map(|d| (d.name.clone(), d))
          .collect();

        self.def_refs.extend(def_refs);
      }
      Decl::Ins(instance) => {
        if let Some(v) = self.instances.get_mut(&instance.class_name) {
          v.push(instance);
        } else {
          self.instances.insert(&instance.class_name, vec![instance]);
        }
        let def_refs: Map<NamePath, DefRef> = instance
          .impls_map
          .iter()
          .map(|(name, imp)| {
            let full_name = instance.name.clone().extend(NamePath::single(name.clone()));

            DefRef {
              name: full_name.clone(),
              full_path: full_name,
              typ: &imp.typ,
              vis: instance.vis,
              term: &imp.term,
              module,
              loc,
            }
          })
          .map(|d| (d.name.clone(), d))
          .collect();
        self.def_refs.extend(def_refs);
      }
      Decl::Infix(infix) => {
        self.infixes.insert(&infix.operator, infix);
      }
      _ => (),
    };
  }
}

#[derive(Debug, Clone)]
pub enum Scope<'a> {
  Top {
    global: &'a GlobalScope<'a>,
    module_path: &'a ModulePath,
    constraints: Vec<TypeConstraint>,
  },
  Sub {
    local: LocalVar<'a>,
    parent: Box<Scope<'a>>,
    module_path: &'a ModulePath,
    constraints: Vec<TypeConstraint>,
  },
}

impl<'a> Scope<'a> {
  pub fn new(global: &'a GlobalScope<'a>) -> Scope<'a> {
    Scope::Top {
      global,
      module_path: global.current_path(),
      constraints: Vec::new(),
    }
  }
  pub fn constraints(&self) -> &[TypeConstraint] {
    match self {
      Scope::Top { constraints, .. } => constraints,
      Scope::Sub { constraints, .. } => constraints,
    }
  }

  pub fn with_constraints(&self, cs: Vec<TypeConstraint>) -> Scope<'a> {
    match self {
      Scope::Top {
        global,
        module_path,
        ..
      } => Scope::Top {
        global,
        module_path,
        constraints: cs,
      },
      Scope::Sub {
        local,
        parent,
        module_path,
        ..
      } => Scope::Sub {
        local: local.clone(),
        parent: parent.clone(),
        module_path,
        constraints: cs,
      },
    }
  }

  /// Extract term of NameRef
  pub fn resolve_name(&self, nref: &NameRef) -> Result<&Term, ScopeError> {
    let global = self.global();
    if let Some(qn) = nref.to_qualified() {
      let def = global
        .find_qualified_ref(qn)
        .ok_or_else(|| ScopeError::PathNotFound(qn.to_flat_name_path()))?;
      Ok(def.term)
    } else if let Some(name) = nref.clone().to_name_path() {
      if let Some(def) = global.find_ref(&name) {
        Ok(def.term)
      } else if let Some(_class_def) = global.find_class_def(&name) {
        if let Some(term) = global.resolve_class_method_instance(&name) {
          Ok(term)
        } else {
          Ok(_class_def.typ())
        }
      } else {
        Err(ScopeError::PathNotFound(name))
      }
    } else if let NameRef::Op(op) = nref {
      let infix = global.find_infix(op)?;
      if let Some(def) = global.find_ref(&infix.name) {
        Ok(def.term)
      } else if let Some(_class_def) = global.find_class_def(&infix.name) {
        if let Some(term) = global.resolve_class_method_instance(&infix.name) {
          Ok(term)
        } else {
          Ok(_class_def.typ())
        }
      } else {
        Err(ScopeError::PathNotFound(infix.name.clone()))
      }
    } else {
      Err(ScopeError::Generic(format!("{nref} not found")))
    }
  }

  pub fn find_inductive(&self, name: &NamePath) -> Result<&Inductive, ScopeError> {
    let ind = self
      .global()
      .find_inductive(name)
      .ok_or_else(|| ScopeError::PathNotFound(name.clone()))?;
    Ok(ind)
  }

  pub fn find_local(&'a self, local_name: &Identifier) -> Option<&'a LocalVar<'a>> {
    match self {
      Scope::Top { global: _, .. } => None,
      Scope::Sub { local, parent, .. } => {
        if let Some(name) = local.name()
          && name == local_name
        {
          Some(local)
        } else {
          parent.find_local(local_name)
        }
      }
    }
  }

  /// Named local variables
  pub fn locals(&'a self) -> Map<&'a Identifier, &'a LocalVar<'a>> {
    match self {
      Scope::Top { global: _, .. } => Map::new(),
      Scope::Sub { local, parent, .. } => {
        let mut loc = parent.locals();
        if let Some(name) = local.name() {
          loc.insert(name, local);
        }
        loc
      }
    }
  }
  pub fn local_foralls(&'a self) -> Map<&'a Identifier, &'a LocalVar<'a>> {
    match self {
      Scope::Top { global: _, .. } => Map::new(),
      Scope::Sub { local, parent, .. } => {
        let mut loc = parent.local_foralls();
        if let LocalVar::Forall { .. } = local
          && let Some(name) = local.name()
        {
          loc.insert(name, local);
        }
        loc
      }
    }
  }
  pub fn local_bindings(&self) -> Map<Identifier, Term> {
    self
      .locals()
      .into_iter()
      .map(|(name, var)| (name.clone(), var.typ().clone()))
      .collect()
  }

  pub fn find_var_ref_of(
    &'a self,
    nref: &NameRef,
    given_type: &Term,
  ) -> Result<VarRef<'a>, ScopeError> {
    use Scope::{Sub, Top};
    match self {
      Sub { local, parent, .. } => {
        if let Some(name) = nref.as_id()
          && let Some(local_name) = local.name()
          && name == local_name
        {
          Ok(local.into())
        } else {
          parent.find_var_ref_of(nref, given_type)
        }
      }
      Top { global, .. } => {
        let def = global.find_any_name_ref(nref, given_type)?;
        Ok(def)
      }
    }
  }

  pub fn with_param(&self, param: &'a Par) -> Scope<'a> {
    let constraints = self.constraints().to_vec();
    let module_path = self.module_path();
    match param {
      Par::P(param) => Scope::Sub {
        local: local_var(&param.name, param.typ.as_ref()),
        parent: Box::new(self.clone()),
        module_path,
        constraints,
      },
      Par::I { typ, .. } => {
        // Anonymous implicit param
        Scope::Sub {
          local: local_index_var(typ.as_ref()),
          parent: Box::new(self.clone()),
          module_path,
          constraints,
        }
      }
    }
  }
  pub fn with_local_var(&self, name: &'a Identifier, typ: &'a Term) -> Scope<'a> {
    Scope::Sub {
      local: local_var(name, typ),
      parent: Box::new(self.clone()),
      module_path: self.module_path(),
      constraints: self.constraints().to_vec(),
    }
  }
  pub fn with_forall(&self, name: &'a Identifier, typ: &'a Term) -> Scope<'a> {
    Scope::Sub {
      local: local_forall(name, typ),
      parent: Box::new(self.clone()),
      module_path: self.module_path(),
      constraints: self.constraints().to_vec(),
    }
  }
  pub fn with_local_index_var(&self, typ: &'a Term) -> Scope<'a> {
    Scope::Sub {
      local: local_index_var(typ),
      parent: Box::new(self.clone()),
      module_path: self.module_path(),
      constraints: self.constraints().to_vec(),
    }
  }
  pub fn with_type_owned(&self, name: &'a Identifier, typ: Term) -> Scope<'a> {
    Scope::Sub {
      local: local_var_owned(name, typ),
      parent: Box::new(self.clone()),
      module_path: self.module_path(),
      constraints: self.constraints().to_vec(),
    }
  }

  pub fn global(&self) -> &GlobalScope<'a> {
    match self {
      Scope::Top { global, .. } => global,
      Scope::Sub { parent, .. } => parent.global(),
    }
  }
  pub fn module_path(&self) -> &'a ModulePath {
    match self {
      Scope::Top { module_path, .. } => module_path,
      Scope::Sub { module_path, .. } => module_path,
    }
  }
}

pub fn find_builtin(_name: &ModulePath) -> Option<&Decl> {
  None
}

#[derive(Clone, Debug)]
pub enum LoadingError {
  Generic(String),
  Type(TypeError),
}

impl Display for LoadingError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      LoadingError::Generic(s) => write!(f, "{s}"),
      LoadingError::Type(type_error) => write!(f, "{type_error}"),
    }
  }
}

impl From<String> for LoadingError {
  fn from(value: String) -> Self {
    LoadingError::Generic(value)
  }
}
impl From<TypeError> for LoadingError {
  fn from(value: TypeError) -> Self {
    LoadingError::Type(value)
  }
}

fn load_decl_uses_modules(
  decls: &[SourceContext<Decl>],
  loaded: LoadedModules,
  in_progress: &mut Set<ModulePath>,
  ancestry: &mut Vec<ModulePath>,
  file: Option<&std::path::Path>,
) -> Result<LoadedModules, LoadingError> {
  // Before resolution, and before the `get_module` shortcut below, which
  // consults `init_package_sources`' seeded names first -- a check placed
  // at file resolution would never see a `use` the seed already answers.
  validate_use_qualification(decls, file)?;
  let test_mode = loaded.config.test_mode;
  let mut uses = decls.iter().filter_map(|ctx| match ctx.value() {
    Decl::Use(u) if test_mode || !u.has_cfg_test_attr() => Some(u),
    _ => None,
  });
  let loaded = uses.try_fold(
    loaded,
    |loaded, use_| -> Result<LoadedModules, LoadingError> {
      let loaded = if loaded.get_module(&use_.module_path).is_none() {
        load_module_files_inner_tracked(&use_.module_path, loaded, in_progress, ancestry)?
      } else {
        loaded
      };

      Ok(loaded)
    },
  )?;
  // Here rather than beside `validate_use_qualification` above, because
  // that check runs before the fold and this one needs the module each
  // `use` names to be LOADED -- which is exactly what the fold did.
  validate_use_names(decls, &loaded, file)?;
  Ok(loaded)
}

/// The loader's half of the completeness rule: a file that reaches a
/// non-ambient name without importing it fails to LOAD — which is what
/// makes the rule hold for every entry point at once (`run`, `test`,
/// `compile`, the LSP), not only for `check`. Enforced unconditionally:
/// the `MONAD_USE_COMPLETENESS` opt-in it grew up under is gone, so no
/// caller can weaken the rule by forgetting to set (or inheriting a
/// missing) environment variable. Public so `check_files` can run it for a
/// corpus file whose type check it reused from the dependency cache.
pub fn check_use_completeness(
  consumer: ModulePath,
  decls: &[SourceContext<Decl>],
  loaded: &LoadedModules,
  file: Option<&std::path::Path>,
) -> Result<(), LoadingError> {
  let consumer_mote = file.and_then(mote_name_of_file);
  let unimported = unimported_names_from(&consumer, consumer_mote.as_deref(), decls, loaded);
  if unimported.is_empty() {
    return Ok(());
  }
  let body = unimported
    .iter()
    .map(|u| u.to_string())
    .collect::<Vec<String>>()
    .join("\n");
  Err(match file {
    Some(f) => format!("{}: {body}", f.display()).into(),
    None => body.into(),
  })
}

pub fn load_module_files(
  path: &ModulePath,
  loaded: LoadedModules,
) -> Result<LoadedModules, LoadingError> {
  let mut in_progress = crate::empty_set();
  load_module_files_inner(path, loaded, &mut in_progress)
}

/// Load one module and, transitively, everything it `use`s.
///
/// A module CYCLE is an ERROR. `motes/json` used to be the standing example --
/// `json.mo` used `lib::parser` for `Parser.parse` while `json/parser.mo` used
/// `json::json` for the `Json`/`Json.Number` it builds -- and that 2-cycle is
/// gone: the shared value types now live in `json`'s `types.mo`, a leaf both
/// sides depend on. A cycle is a real defect (the two modules cannot be
/// type-checked in dependency order, so at least one name is resolved against a
/// partially-built module), so it is reported rather than papered over.
///
/// Note the two different sets, which is the whole subtlety: this function is
/// only ever entered for a path that is NOT already registered, so a module
/// reached twice by ordinary DAG sharing (a diamond dependency) is served by
/// `load_module_files_impl`'s `get_module` short-circuit and never gets here.
/// `in_progress` is the caller's own ANCESTRY -- the chain of modules whose
/// `use`s are being walked -- so a hit on it means this module (transitively)
/// uses itself. That is the definition of a cycle, and `in_progress` is exactly
/// the chain to print.
pub fn load_module_files_inner(
  path: &ModulePath,
  loaded: LoadedModules,
  in_progress: &mut Set<ModulePath>,
) -> Result<LoadedModules, LoadingError> {
  let mut ancestry: Vec<ModulePath> = Vec::new();
  load_module_files_inner_tracked(path, loaded, in_progress, &mut ancestry)
}

/// `load_module_files_inner` with the real ancestor STACK threaded through, so a
/// cycle can be reported as a path instead of a set of names.
///
/// `in_progress` and `ancestry` hold the same modules; the set answers "is this
/// a back-edge" in O(1) and the stack answers "what is the chain" in order.
fn load_module_files_inner_tracked(
  path: &ModulePath,
  loaded: LoadedModules,
  in_progress: &mut Set<ModulePath>,
  ancestry: &mut Vec<ModulePath>,
) -> Result<LoadedModules, LoadingError> {
  if !in_progress.insert(path.clone()) {
    return Err(LoadingError::Generic(module_cycle_message(ancestry, path)));
  }
  ancestry.push(path.clone());
  let result = load_module_files_impl(path, loaded, in_progress, ancestry);
  ancestry.pop();
  in_progress.remove(path);
  result
}

/// Render a module cycle the way the reference compiler does: the ancestry in
/// discovery order, with the module that closed the loop repeated at the end.
///
/// `stack` is the real chain, outermost first, so the message names the path the
/// user has to break. It is NOT a sorted `HashSet`: sorting an ancestry set
/// yields a stable but WRONG chain (`fx.b -> fx.b` for an `a`<->`b` cycle, since
/// the closing module's only surviving neighbour was itself), which is worse
/// than useless in a diagnostic.
///
/// No `error: ` prefix here. `synthetic_diagnostic` + `render_diagnostic` add
/// one, so including it produced `error: error: module cycle: ...`.
fn module_cycle_message(stack: &[ModulePath], closing: &ModulePath) -> String {
  let mut chain: Vec<String> = stack.iter().map(|p| p.to_string()).collect();
  chain.push(closing.to_string());
  format!("module cycle: {}", chain.join(" -> "))
}

fn load_module_files_impl(
  path: &ModulePath,
  loaded: LoadedModules,
  in_progress: &mut Set<ModulePath>,
  ancestry: &mut Vec<ModulePath>,
) -> Result<LoadedModules, LoadingError> {
  if let Some(_) = loaded.get_module(path) {
    return Ok(loaded);
  }
  let parse_start = Instant::now();
  let search_paths = loaded.search_paths().clone();
  let decls = load_decls(path, &search_paths)?;
  let parse_dur = parse_start.elapsed();
  // The same file `load_decls` just resolved, for the guard's message and
  // for the mote probe. Re-resolving is a handful of `exists` calls against
  // a parse-and-typecheck that already happened.
  let file = resolve_module_file(path, &search_paths);
  // `in_progress` holds this path plus every ancestor on the recursion, so
  // a depth of one is the module the caller actually asked for. Reported
  // only there: a dependency's own violation belongs to the dependency's
  // own file, which the caller (a corpus check, a CI sweep) checks on its
  // own pass. Without this every `monad check one.mo` would also fail on
  // its dependencies, and a migration could not proceed file by file.
  let top_level = in_progress.len() == 1;
  // Kept for the completeness check below, which must run on the PARSED
  // decls (elaboration erases the bare/qualified axis it is built on) but
  // only once this module has been built and added to `loaded` (so its own
  // decl-gen output counts as its own).
  let written_decls = decls.clone();
  // NO provisional registration here. This used to register the parsed form
  // before descending, so a `use` closing a cycle back to this module resolved
  // against it. That existed only to make a module cycle work, and it now
  // actively HIDES one: `load_decl_uses_modules` skips any `use` whose module
  // is already in `loaded`, so a registered ancestor looks loaded and the
  // back-edge never reaches `load_module_files_inner`'s cycle check. Cycles are
  // rejected now, so the module is registered once, type-checked, at the end.
  let mut loaded = load_decl_uses_modules(&decls, loaded, in_progress, ancestry, file.as_deref())?;
  let decls = filter_cfg_test_decls(decls, loaded.config.test_mode);
  validate_open_filters(&decls)?;
  let tc_start = Instant::now();
  let decls = crate::core_check_module::type_check_module_decls_new(path, decls, &loaded)?;
  let tc_dur = tc_start.elapsed();
  if loaded.config.benchmark {
    eprintln!(
      "  [{}] parse={} typeck={}",
      path,
      format_duration(parse_dur),
      format_duration(tc_dur),
    );
  }
  let mo = module(
    path.clone(),
    ParsedModule {
      decls,
      module_doc: None,
    },
  );
  loaded.add_module(mo);
  if top_level {
    check_use_completeness(path.clone(), &written_decls, &loaded, file.as_deref())?;
  }
  Ok(loaded)
}

/// The single file-resolution chain for a module path: search paths first,
/// then the bare literal join, then the mote reading (`<mote>/src/...`).
/// Exposed so callers that need the FILE (to find which mote it belongs to,
/// say) do not re-derive an order that could drift from the one `load_decls`
/// actually uses.
pub fn resolve_module_file(path: &ModulePath, search_paths: &SearchPaths) -> Option<PathBuf> {
  path
    .resolve_file_path(search_paths)
    .or_else(|| {
      let p = path.to_file_path();
      if p.exists() { Some(p) } else { None }
    })
    .or_else(|| {
      let p = path.to_mote_file_path();
      if p.exists() { Some(p) } else { None }
    })
    // A `<mote>.<module>` path for a module the AMBIENT set does not carry
    // (`init.view`, `std.ref`) resolves against the checkout this crate was
    // built from -- the same `<mote>/src/<module>.mo` layout the
    // self-hosted compiler reads. The two attempts above are CWD-relative,
    // and a host test (or any program run from another directory) has no
    // reason to be sitting in the checkout root, so `use init::view {...}`
    // was "module not found" no matter what the file said.
    .or_else(|| {
      let p = crate::repo_root().join(path.to_mote_file_path());
      if p.exists() { Some(p) } else { None }
    })
}

/// The mote a file belongs to: walk up for its `mote.toml` and read the
/// declared name. `None` for a file outside any mote (script mode --
/// `examples/`, a one-off file) or under a virtual workspace root, which
/// has `[workspace]` but no `[mote]`.
pub fn mote_name_of_file(file: &std::path::Path) -> Option<String> {
  let dir = file.parent()?;
  let (_manifest_path, manifest) = crate::term::mote::Manifest::discover(dir)?;
  manifest.mote.map(|m| m.name)
}

/// Rewrite `use lib.rest` to `use <this file's mote>.rest` (see
/// `ModulePath::resolve_lib_alias`). Does nothing -- and does not even look
/// for a manifest -- unless a `lib` use is actually present, so files
/// without one cost nothing.
fn resolve_lib_alias_uses(
  decls: Vec<SourceContext<Decl>>,
  file: &std::path::Path,
) -> Vec<SourceContext<Decl>> {
  let has_lib_use = decls.iter().any(|ctx| match ctx.value() {
    Decl::Use(u) => u.module_path.first().map(|i| i.as_str()) == Some("lib"),
    _ => false,
  });
  if !has_lib_use {
    return decls;
  }
  let Some(mote) = mote_name_of_file(file) else {
    return decls;
  };
  decls
    .into_iter()
    .map(|ctx| {
      ctx.map(|decl| match decl {
        Decl::Use(mut u) => {
          if let Some(resolved) = u.module_path.resolve_lib_alias(&mote) {
            u.module_path = resolved;
          }
          Decl::Use(u)
        }
        other => other,
      })
    })
    .collect()
}

// ─── A `use` must name a mote, or `lib` ──────────────────────────────
//
// The same rule, and the same messages, as the self-hosted compiler's
// `check_one_use_spelling` (lang/src/module.mo): a `use` path's first
// segment names a MOTE -- `init`, `std`, `runtime`, any `motes/*` -- or the
// reserved alias `lib`; and an explicit import of the ambient `prelude` is
// an error in either spelling.
//
// This OVERRIDES the design intent recorded on `ModulePath::to_mote_file_path`
// (core/src/term.rs: "the Rust host stays permissive ... enforcement is the
// self-hosted compiler's job"). It has to: a bare `use io` resolves to
// `init/src/io.mo` here and to `std/src/io.mo` under the self-hosted
// compiler when the importing file sits in `std/src/`, so a host that
// accepted it could not say which file a source meant. Keeping the two
// compilers agreeing on MEANING is the whole point of the rule.
//
// On the `Decl::Use`, never on resolution: the loader's own ambient seed
// (`init_package_sources`, which registers `'prelude` and the bare `io`
// these messages talk about) is not a declaration and must not trip this.

/// Whether a `use` path names the ambient prelude -- bare `prelude`, or
/// `init::prelude`, its one other spelling.
fn use_names_ambient_prelude(path: &ModulePath) -> bool {
  match path.segments() {
    [one] => one.as_str() == "prelude",
    [mote, name] => mote.as_str() == "init" && name.as_str() == "prelude",
    _ => false,
  }
}

/// The ambient trio, which every file may name without declaring anything.
/// `prelude` is the language's own; `init`/`std` are the re-export hubs the
/// loader seeds into every file's closure.
fn is_ambient_mote(name: &str) -> bool {
  matches!(name, "prelude" | "init" | "std")
}

/// The directory a mote called `name` was found in, working-directory
/// relative -- the three layouts `mote_named_at` (lang/src/module.mo)
/// probes, in the same order.
fn mote_named_at(name: &str) -> Option<std::path::PathBuf> {
  for dir in [
    std::path::PathBuf::from(name),
    std::path::Path::new("motes").join(name),
    std::path::Path::new("..").join(name),
  ] {
    if dir.join("mote.toml").is_file() {
      return Some(dir);
    }
  }
  None
}

/// `[host] verify` for the mote called `name`, through the same
/// `<name>` / `motes/<name>` / `../<name>` probe `mote_named_at` uses.
/// `Full` when the mote has no manifest or the key is absent.
pub(crate) fn mote_host_verify(name: &str) -> crate::term::mote::HostVerify {
  mote_named_at(name)
    .and_then(|dir| {
      crate::term::mote::Manifest::discover(&dir).map(|(_, manifest)| manifest.host_verify)
    })
    .unwrap_or_default()
}

/// Does this machine's toolchain root provide a mote called `name`? A mote
/// in its own repository has no checkout and may declare nothing, and
/// resolution answers a toolchain-provided name from the install, so the
/// guard must not demand a declaration nothing could supply. Same probe as
/// `is_installed_mote` (lang/src/module.mo).
fn is_installed_mote(name: &str) -> bool {
  stdlib_dir()
    .parent()
    .and_then(|p| p.parent())
    .map(|root| root.join(name).join("mote.toml").is_file())
    .unwrap_or(false)
}

/// Whether a bare name is a MOTE -- the only thing a one-segment `use` may
/// name, besides `lib`. Probed, never looked up: no side keeps a registry
/// of mote names, and both compilers ask the same questions.
fn head_names_mote(file: Option<&std::path::Path>, head: &str) -> bool {
  if is_ambient_mote(head) || is_installed_mote(head) || mote_named_at(head).is_some() {
    return true;
  }
  let Some(dir) = file.and_then(|f| f.parent()) else {
    return false;
  };
  let Some((_manifest_path, manifest)) = crate::term::mote::Manifest::discover(dir) else {
    return false;
  };
  if manifest.mote.as_ref().map(|m| m.name.as_str()) == Some(head) {
    return true;
  }
  // Both maps: the self-hosted `MoteManifest.deps` folds
  // `dev-dependencies` in with `dependencies`, and a test file may only
  // have the former.
  manifest.dependencies.contains_key(head) || manifest.dev_dependencies.contains_key(head)
}

/// The mote that owns the module a bare name resolves to, so the hint can
/// name the line to write rather than describe the rule. Probed with
/// resolution's own precedence: the importing file's directory first, then
/// the working directory's `init`/`std`/`lang`. `None` when no candidate
/// exists at all -- the bare name resolves nowhere, and a generic hint is
/// better than an invented owner.
fn bare_use_owner(file: Option<&std::path::Path>, head: &str) -> Option<String> {
  if let Some(dir) = file.and_then(|f| f.parent()) {
    let beside = dir.join(format!("{head}.mo"));
    if beside.is_file() {
      return mote_name_of_file(&beside);
    }
  }
  for mote in ["init", "std", "lang"] {
    if std::path::Path::new(mote)
      .join("src")
      .join(format!("{head}.mo"))
      .is_file()
    {
      return Some(mote.to_string());
    }
  }
  None
}

/// The message for a one-segment `use` that names a module rather than a
/// mote.
fn bare_use_error(
  file: Option<&std::path::Path>,
  path: &ModulePath,
  owner: Option<&str>,
) -> String {
  let spelled = path.to_string();
  let where_ = match file {
    Some(f) => format!(
      "  `use {spelled}` in {} is a module path relative to the importing file, so which module it names depends on where that file sits\n",
      f.display()
    ),
    None => format!(
      "  `use {spelled}` is a module path relative to the importing file, so which module it names depends on where that file sits\n"
    ),
  };
  let hint = match owner {
    Some(o) => format!(
      "write `use {o}::{spelled}` for that module, or `use lib::{spelled}` for this mote's own"
    ),
    None => format!(
      "name the mote that owns it (`use <mote>::{spelled}`), or write `use lib::{spelled}` for this mote's own"
    ),
  };
  format!("error: `use {spelled}` does not name a mote\n{where_}  hint: {hint}")
}

/// The message for an explicit import of the prelude, which is ambient.
///
/// The check sits on the DECLARATION and never on resolution: the loader
/// seeds `prelude` into every file's closure, and that alias is
/// load-bearing -- `MoteManifest.dep_dir_of`'s self arm (lang/src/mote.mo)
/// is what makes the prelude of the mote `init` reachable from inside
/// `init/` at all.
fn prelude_import_error(file: Option<&std::path::Path>, path: &ModulePath) -> String {
  let spelled = path.to_string();
  let included = match file {
    Some(f) => format!("{} included", f.display()),
    None => "this file included".to_string(),
  };
  format!(
    "error: `use {spelled}` names the prelude, which is ambient\n  every file already sees `prelude` -- the loader seeds it into each module's closure, {included}\n  hint: delete the `use {spelled}` line"
  )
}

/// Reject a `use` whose first segment names no mote, and any import of the
/// ambient prelude. Only ONE-segment paths are judged here: a multi-segment
/// head is a mote reference, which the self-hosted declared-dependency gate
/// already validates (`validate_declared_deps`, lang/src/module.mo). That
/// gate has no Rust counterpart -- like `gate_mote_targets` beside it, it is
/// self-hosted-only by design (the host's manifest consumers all swallow or
/// downgrade to a warning), so this is the one per-file hook that
/// propagates.
fn validate_use_qualification(
  decls: &[SourceContext<Decl>],
  file: Option<&std::path::Path>,
) -> Result<(), LoadingError> {
  for ctx in decls {
    let Decl::Use(u) = ctx.value() else {
      continue;
    };
    if use_names_ambient_prelude(&u.module_path) {
      return Err(LoadingError::Generic(prelude_import_error(
        file,
        &u.module_path,
      )));
    }
    let [head] = u.module_path.segments() else {
      continue;
    };
    let head = head.as_str();
    if head == "lib" || head_names_mote(file, head) {
      continue;
    }
    let owner = bare_use_owner(file, head);
    return Err(LoadingError::Generic(bare_use_error(
      file,
      &u.module_path,
      owner.as_deref(),
    )));
  }
  Ok(())
}

/// Reject a `use M {…}` entry that names nothing `M` declares.
///
/// `use M {n}` binds `n` only when `M` declares a top-level name that IS
/// `n`, matched against the declaration's own SPELLED name. A dotted def
/// is more than one segment on this side (`pub def List.length` is
/// `[List, length]`) and the brace item now spells those segments back
/// out (`use std::list {List.length}`, `use_item_name`,
/// `core/src/parser.rs`) -- so the bare tail `use std::list {length}`
/// names nothing. It used to be a silent no-op whose failure surfaced
/// later as `unknown variable` at the CALL site, if at all. `{*}` and
/// `{}` are deliberately unchanged -- this is a resolution rule, not
/// import-list minimalism.
///
/// Runs AFTER `load_decl_uses_modules`'s fold, which is what makes the
/// target module available to consult; `validate_use_qualification` above
/// runs before it and could not. Mirror of `validate_use_names`
/// (lang/src/module.mo): the two must agree, because CI checks the corpus
/// with both compilers.
fn validate_use_names(
  decls: &[SourceContext<Decl>],
  loaded: &LoadedModules,
  file: Option<&std::path::Path>,
) -> Result<(), LoadingError> {
  for ctx in decls {
    let Decl::Use(u) = ctx.value() else {
      continue;
    };
    let UseFilter::Items(items) = &u.filter else {
      continue;
    };
    check_use_items(loaded, &u.module_path, items, file)?;
  }
  Ok(())
}

/// One brace list, checked against the module its path names.
///
/// A path that resolves to no LOADED module is left alone: that is an
/// ordinary module-not-found (or a `lib::` alias, rewritten later), which
/// the loader reports where it happens. Reporting it here would say it
/// twice, and with the wrong reason.
fn check_use_items(
  loaded: &LoadedModules,
  module_path: &ModulePath,
  items: &[UseItem],
  file: Option<&std::path::Path>,
) -> Result<(), LoadingError> {
  let Some(target) = loaded.get_module(module_path) else {
    return Ok(());
  };
  let names = declared_names_of(target);
  for item in items {
    match item {
      UseItem::Name(n) => check_one_use_name(module_path, &names, n, file)?,
      // The name half is what has to exist; the alias is the caller's own
      // choice of spelling and is never checked against the target.
      UseItem::Rename(n, _) => check_one_use_name(module_path, &names, n, file)?,
      UseItem::Glob => {}
      // `use foo { bar { baz } }`: the sub-list is checked against the
      // module at the EXTENDED path, not against `foo`.
      UseItem::SubModule { name, items } => {
        let sub = module_path.append(vec![name.clone()]);
        check_use_items(loaded, &sub, items, file)?;
      }
      UseItem::SubModuleRename {
        name,
        alias: _,
        items,
      } => {
        let sub = module_path.append(vec![name.clone()]);
        check_use_items(loaded, &sub, items, file)?;
      }
    }
  }
  Ok(())
}

/// Every name a module declares at the top level, rendered the way it is
/// DECLARED, plus its inductives' constructor names.
///
/// "Declared" is the whole rule. A dotted def is written with its dot in
/// source (`def List.length`), so its rendering carries the dot and
/// `use M {length}` cannot name it -- the asymmetry W2 exists for.
/// A constructor is written BARE in the inductive body
/// (`cons (a : A) (List A)`), so its rendering is the bare name even
/// though this side stores it two-segment (`List.cons`, see
/// `term::induct_constructor`). That last-segment step is not tidiness:
/// `lang/src/parser.mo`'s constructors are single-segment already, so
/// rendering the full path here would make this check reject a
/// `use M {cons}` the self-hosted check accepts, and CI checks the
/// corpus with BOTH compilers -- they must agree on the SET, or a file
/// one accepts the other rejects.
///
/// Every map that can hold a declaration is walked, not just `defs`: a
/// brace list routinely names types and classes (`use init::io {IO}`,
/// `use std::show {Show}`), and `inductives` is where both live here
/// (`InductiveVariant::Class`). Constructors count because they are
/// ordinary scope entries -- see the `Generic` guard below for the two
/// inductive kinds whose constructors the self-hosted side does not
/// name. Instances count because `lang/src/module.mo`'s
/// `decl_local_name` counts them.
///
/// An UNNAMED instance's synthesized name (`instance-Semigroup-String`,
/// see `term::instance`) is inert here: it is not a parsable brace item,
/// so it can never match one. The self-hosted side synthesizes nothing
/// and contributes the empty string instead -- different junk, same
/// nothing.
fn declared_names_of(module: &Module) -> Vec<String> {
  let mut names: Vec<String> = module
    .defs
    .keys()
    .chain(module.inductives.keys())
    .chain(module.macro_defs.keys())
    .chain(module.decl_gens.keys())
    .map(|k| k.to_string())
    .collect();
  for ind in module.inductives.values() {
    // Only an ordinary inductive names constructors. A `struct` and a
    // `class` are stored as inductives here too, but the self-hosted side
    // keeps them as distinct decl kinds whose `decl_local_name` returns
    // the type's own name and NOTHING else, so pushing one here would
    // make this check accept a `use M {mk}` for a struct that the
    // self-hosted check rejects.
    if *ind.value().variant() == InductiveVariant::Generic {
      for con in ind.value().constructors() {
        // BOTH spellings, during the migration window. The target spelling
        // is the constructor's own DOTTED name (`List.cons`); the bare tail
        // (`cons`) is the legacy form that the last published nightly still
        // needs to read in the compiler-source surface, so it stays
        // accepted until a nightly carrying dotted support exists. Step 2
        // of the rollout drops `last()`. The self-hosted
        // `constructor_names` (lang/src/module.mo) must agree — CI checks
        // the corpus with both compilers.
        names.push(con.name().to_string());
        names.push(con.name().last().to_string());
      }
    }
  }
  for inst in module.instances.iter() {
    names.push(inst.value().name().to_string());
  }
  // A PUBLIC `use` re-exports the explicitly named items, so a consumer may
  // name them through THIS module (`use oak {Html.to_string}` where oak's
  // `pub use xml_html::html {Html.to_string}`). Globs and sub-lists cannot
  // be enumerated here; the self-hosted `use_item_declared_names`
  // (lang/src/module.mo) follows the same rule.
  for u in module.uses.iter() {
    let use_ = u.value();
    if use_.public {
      if let UseFilter::Items(items) = &use_.filter {
        for item in items {
          match item {
            UseItem::Name(n) => names.push(n.to_string()),
            UseItem::Rename(n, _) => names.push(n.to_string()),
            _ => {}
          }
        }
      }
    }
  }
  names
}

// ─── Completeness: a name you reach must be one you named ────────
//
// The other half of "`use` lines mean what they say". `validate_use_names`
// above guards SOUNDNESS — every name you write in a brace list must exist.
// This guards COMPLETENESS — every non-ambient name you REACH must have been
// named in one of your own `use`/`open` lines. Without it a `use` line is
// documentation, not a dependency: resolution is a flat whole-closure
// namespace (`GroundTruth`, `core/src/core_check_module.rs`), so a bare
// `HashMap` resolves whether or not any `use` names it.
//
// The oracle here is deliberately NOT "what resolution finds" — that is
// exactly the flat namespace this check exists to stop trusting — but the
// same per-module filter `GlobalScopeData::from_module` already applies to
// the LSP path. Both go through `use_selection_map`, so the scope the
// editor sees and the check the loader runs cannot drift apart.

/// One name a module reaches from another module without importing it.
/// Why a name is not usable here. The two are different failures with
/// different remedies: an unimported name is reachable once named in a
/// `use` line, while a hidden one is not reachable from this mote at all.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum FindingKind {
  Unimported,
  Hidden,
}

#[derive(Clone, Debug, PartialEq)]
pub struct UnimportedName {
  /// The name as written at the reference site.
  pub name: NamePath,
  /// The loaded module whose declaration that name resolves to.
  pub owner: ModulePath,
  /// The declaration's own spelled name in `owner`, which is what a brace
  /// item would have to say — constructors included (`List.cons`).
  pub spelling: NamePath,
  /// Whether the declaration is an inductive constructor (informational;
  /// the bare tail is no longer a selectable brace item).
  pub is_constructor: bool,
  pub kind: FindingKind,
  /// The declaration's visibility, for the hidden message's remedy.
  pub vis: Visibility,
}

/// The finding itself, WITHOUT a severity word: it is the load failure's
/// message body (`check_use_completeness` renders it straight into the
/// `LoadingError`), and the `error:` prefix the caller prints is the only
/// severity the rule has had since the warning channel was deleted along
/// with the env-var opt-in.
impl Display for UnimportedName {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    let module = module_path_spelling(&self.owner);
    match self.kind {
      FindingKind::Unimported => write!(
        f,
        "`{}` is not imported\n  `{}` is declared in `{}`\n  hint: add it to a `use {} {{...}}` line -- `use {} {{{}}}` names it",
        self.name, self.spelling, module, module, module, self.spelling
      ),
      FindingKind::Hidden => {
        let declaration = match self.vis {
          Visibility::Priv => {
            format!("`{}` is declared `priv` in `{}`", self.spelling, module)
          }
          _ => format!(
            "`{}` is declared in `{}` and is not marked `pub`",
            self.spelling, module
          ),
        };
        let mote = self
          .owner
          .first()
          .map(|m| format!(" in mote `{}`", m.as_str()))
          .unwrap_or_default();
        write!(
          f,
          "`{}` is not visible here\n  {}\n  hint: mark `{}` `pub`{}, or reword the reference",
          self.name, declaration, self.spelling, mote
        )
      }
    }
  }
}

/// May a module whose path is `consumer` -- whose MOTE is `consumer_mote`,
/// resolved from its manifest -- reference `row`'s declaration?
///
/// `pub` is visible everywhere; `priv` only inside the module that
/// declares it; the default (package-private) inside its own MOTE. The
/// own-module check comes first and does not consult motes: the entry
/// module of a single-file check is named by its file stem, not
/// mote-qualified, and a module always sees everything it declares.
///
/// `consumer_mote == None` means the file is outside any mote (a script,
/// or `examples/` at the virtual workspace root): no package boundary to
/// cross.
fn decl_row_visible(consumer: &ModulePath, consumer_mote: Option<&str>, row: &DeclRow) -> bool {
  if row.owner == *consumer {
    return true;
  }
  match row.vis {
    Visibility::Pub => true,
    Visibility::Priv => false,
    Visibility::PackagePrivate => match consumer_mote {
      None => true,
      Some(here) => match row.owner.first() {
        // A builtin or otherwise unowned declaration has no boundary.
        Some(m) => m.as_str() == here,
        None => true,
      },
    },
  }
}

/// May a module whose path is `consumer` use an instance that `owner`
/// declares with visibility `vis`? Same rule as `decl_row_visible`, minus
/// the file-stem caveat: `GlobalScopeData::from_module` is built from
/// canonical module paths only.
fn instance_visible_from(consumer: &ModulePath, owner: &ModulePath, vis: Visibility) -> bool {
  if owner == consumer {
    return true;
  }
  match vis {
    Visibility::Pub => true,
    Visibility::Priv => false,
    Visibility::PackagePrivate => match (consumer.first(), owner.first()) {
      (Some(c), Some(o)) => c.as_str() == o.as_str(),
      _ => true,
    },
  }
}

/// The import half of the judgment, ignoring visibility: is this candidate
/// accounted for by the consumer's own `use`/`open` lines, or by ambient
/// visibility?
fn row_imported(
  consumer: &ModulePath,
  ambient: &Set<ModulePath>,
  selection: &Map<ModulePath, Selection>,
  spelling: &NamePath,
  is_ctor: bool,
  owner: &ModulePath,
  qual: bool,
) -> bool {
  owner == consumer
    || ambient.contains(owner)
    || selection.get(owner).is_some_and(|s| {
      if qual {
        s.selects_qual(spelling, is_ctor)
      } else {
        s.selects_bare(spelling, is_ctor)
      }
    })
}

/// The selection each of a consumer's own `use` lines makes, keyed by the
/// module it names.
///
/// A module ABSENT from the map is not imported by name at all: it is the
/// consumer itself, or one of the ambient modules, which every file sees
/// whole (`ambient_seen_modules`).
///
/// Shared with `GlobalScopeData::from_module` so the LSP's scope and this
/// check can never disagree about what a brace list selects.
fn use_selection_map(uses: Vec<&Use>, test_mode: bool) -> Map<ModulePath, Selection> {
  let mut filter_map: Map<ModulePath, Selection> = Map::new();
  for use_decl in uses {
    if !test_mode && use_decl.has_cfg_test_attr() {
      continue;
    }
    let UseFilter::Items(items) = &use_decl.filter else {
      // Brace-less `use M` and `use M {}` mean the same thing: the whole
      // module importable, every name reachable QUALIFIED only.
      merge_selection(
        &mut filter_map,
        use_decl.module_path.clone(),
        Selection::qualified_only(),
      );
      continue;
    };
    // `use M {}` registers no item, so register the module itself here —
    // an absent entry would otherwise read as "unfiltered".
    if items.is_empty() {
      merge_selection(
        &mut filter_map,
        use_decl.module_path.clone(),
        Selection::qualified_only(),
      );
    }
    for item in items {
      for (path, selection) in item.flatten(&use_decl.module_path) {
        merge_selection(&mut filter_map, path, selection);
      }
    }
  }
  filter_map
}

/// `use oak {Html.to_string}` names a declaration OWNED by
/// `xml_html::html` through oak's `pub use`. The reference judge keys on the
/// owner, so a selection through the re-exporter must also select the name
/// under the owner path. Mirrors `sel_map_of_reexports`
/// (`lang/src/use_completeness.mo`).
///
/// The re-export is followed through EVERY hop, not one. A mote facade
/// routinely re-exports twice — `parsec/src/lib.mo`'s
/// `pub use lib::core {Text}` names `parsec::core`, whose own
/// `pub use lib::input {Text}` is where `Text` is actually declared — so a
/// single hop selects the middle module, not the owner, and the judge then
/// reports the name as unimported. Measured: `use parsec {Text}` in
/// `motes/css/src/lex.mo` was `Text is not imported` (declared in
/// `parsec::input`) even though the self-hosted compiler accepted it. Matches
/// `select_reexport_chain`'s own walk, including its depth bound, which is
/// what stops a re-export cycle.
fn reexport_selection(
  uses: Vec<&Use>,
  loaded: &LoadedModules,
  mut selection: Map<ModulePath, Selection>,
) -> Map<ModulePath, Selection> {
  /// One re-export hop: does `module`'s public `use` list name `name`?
  fn reexport_owner_of<'m>(module: &'m Module, name: &Identifier) -> Option<&'m Use> {
    module.get_pub_uses().into_iter().find(|public| {
      let UseFilter::Items(owner_items) = &public.filter else {
        return false;
      };
      owner_items.iter().any(|owner_item| match owner_item {
        UseItem::Name(n) | UseItem::Rename(n, _) => n.as_str() == name.as_str(),
        _ => false,
      })
    })
  }

  for use_decl in &uses {
    let UseFilter::Items(items) = &use_decl.filter else {
      continue;
    };
    for item in items {
      let name = match item {
        UseItem::Name(n) | UseItem::Rename(n, _) => n,
        _ => continue,
      };
      let mut at = use_decl.module_path.clone();
      // The depth bound `select_reexport_chain` uses, for the same reason: a
      // re-export cycle must terminate rather than loop.
      for _ in 0..16 {
        let Some(module) = loaded.get_module(&at) else {
          break;
        };
        let Some(public) = reexport_owner_of(module, name) else {
          break;
        };
        at = public.module_path.clone();
        merge_selection(&mut selection, at.clone(), only_name(name));
      }
    }
  }

  selection
}

/// `Selection` with both spellings restricted to exactly `name`.
fn only_name(name: &Identifier) -> Selection {
  let mut names: Set<Identifier> = Set::default();
  names.insert(name.clone());
  Selection {
    bare: AllowedNames::Only(names.clone()),
    qual: AllowedNames::Only(names),
  }
}

/// Every module every file sees WHOLE, without a `use`: the ambient trio
/// and whatever they re-export through `pub use`, transitively.
///
/// `prelude` is the language's own; `init`/`std` are the hub `lib.mo`
/// files, `pub use`-ing the submodules that make up their public surface.
/// Note what is NOT here: `std/lib.mo` re-exports only `path`/`io`/
/// `process`, so `std::list`, `std::map` and `std::array` are ordinary
/// modules a file has to name for itself.
pub fn ambient_seen_modules(_loaded: &LoadedModules) -> Set<ModulePath> {
  // Computed from the hub SOURCES, not from `loaded`, and cached: the hub
  // is loaded LAST of the default modules, so asking `loaded` for it gives
  // no re-exports at all while the first few `init/*` modules are being
  // loaded -- which is exactly when they are checked.
  static AMBIENT: std::sync::OnceLock<Set<ModulePath>> = std::sync::OnceLock::new();
  AMBIENT.get_or_init(compute_ambient_seen_modules).clone()
}

fn compute_ambient_seen_modules() -> Set<ModulePath> {
  let Ok(sources) = init_package_sources() else {
    return Set::default();
  };
  // Each default module's own `pub use` targets, so the closure can be
  // followed transitively whatever order the loader visits them in.
  let mut pub_targets: Map<ModulePath, Vec<ModulePath>> = Map::new();
  for (path, file, text) in &sources {
    let context = ModuleContext::new(path.clone(), Some(file.clone()));
    let Ok(decls) = load_decls_from_text_with_path(text, &context) else {
      continue;
    };
    let targets: Vec<ModulePath> = decls
      .iter()
      .filter_map(|ctx| match ctx.value() {
        Decl::Use(u) if u.public => Some(u.module_path.clone()),
        _ => None,
      })
      .collect();
    pub_targets.insert(path.clone(), targets);
  }
  let mut seen: Set<ModulePath> = Set::default();
  let mut frontier: Vec<ModulePath> = vec![
    mpt("'prelude"),
    ModulePath::top("init"),
    ModulePath::top("std"),
  ];
  while let Some(path) = frontier.pop() {
    if !seen.insert(path.clone()) {
      continue;
    }
    if let Some(targets) = pub_targets.get(&path) {
      frontier.extend(targets.iter().cloned());
    }
  }
  seen
}

/// The spellings the consumer's OWN decls declare, in the same key space as
/// [`declaration_index`] — because a name the consumer declares itself is not
/// "reached from another module", and must never be reported.
///
/// This, rather than comparing an owner to `consumer`, is what identifies the
/// consumer, and it is not a nicety. The `ModulePath` a caller hands the
/// loader is whatever the caller knows: `check_files` derives one from the
/// file it was given, so `monad check std/src/ansi.mo` checks that file as
/// `std::src::ansi`. Meanwhile the SAME file, loaded as a dependency of
/// `std::log` via `use lib::ansi`, is `std::ansi`. Both are correct in their
/// own context, so an equality test against `consumer` misses every
/// self-declaration of the first kind — which is to say, every constructor of
/// the file being checked, since only constructors are absent from
/// `names_of_decls`'s `to_ref` rendering.
fn own_declared_keys(decls: &[SourceContext<Decl>]) -> Set<String> {
  fn add(decl: &Decl, keys: &mut Set<String>) {
    match decl {
      Decl::WithBody { decls, .. } | Decl::Generated(decls) => {
        for d in decls {
          add(d, keys);
        }
      }
      _ => add_one(decl, keys),
    }
  }
  let mut keys: Set<String> = Set::default();
  for ctx in decls {
    add(ctx.value(), &mut keys);
  }
  keys
}

fn add_one(decl: &Decl, keys: &mut Set<String>) {
  {
    match decl {
      Decl::Def(d) => {
        keys.insert(d.name.to_string());
      }
      Decl::DefMacro(d) => {
        keys.insert(d.name.to_string());
      }
      Decl::DeclGen(g) => {
        keys.insert(g.name.to_string());
      }
      Decl::Type(ind) => {
        keys.insert(ind.name().to_string());
        for cons in ind.constructors() {
          // The BARE tail, for every variant. A `struct`/`class` is stored
          // as an inductive whose single constructor is `mk`
          // (`term::stru`), and `match p { mk x y => ... }` is how this
          // corpus writes one — so the consumer's own scope binds `mk`
          // whether or not `declared_names_of` will hear of it. Omitting
          // it is not a missed convenience: `mk` is a spelling half the
          // corpus uses for its own local structs, and a loaded module
          // that happens to declare a constructor named `mk`
          // (`lang::parser::core`'s `OpEntry`) then becomes the "owner" of
          // a name the file declares itself — a report whose suggested fix
          // is an import of a module the file has no business naming.
          keys.insert(cons.name().last().to_string());
          // The FULL spelling only for an ordinary inductive, which is
          // `declared_names_of`'s rule and has to stay this check's:
          // `{List.cons}` names no declaration (a brace item is a plain
          // identifier), so listing it would invite a `use` item the
          // validator then rejects.
          if *ind.variant() == InductiveVariant::Generic {
            keys.insert(cons.name().to_string());
          }
        }
      }
      _ => {}
    }
  }
}

/// The BARE tail of every constructor a loaded module declares, whatever
/// the inductive's variant. The elaborated twin of `own_declared_keys`'s
/// constructor half, and separate from [`declared_names_of`] on purpose:
/// that function is the SOUNDNESS oracle (`validate_use_names`), and a
/// `struct`'s constructor is deliberately absent from it — a `use M {mk}`
/// naming one must keep failing, because no brace item could ever select
/// it (`item_spelling`). Completeness needs the opposite answer for the
/// same declaration: the module that DECLARES a struct binds its `mk`
/// itself, so a reference to it is not a name reached from anywhere.
fn own_constructor_tails(module: &Module) -> Vec<String> {
  module
    .inductives
    .values()
    .flat_map(|ind| {
      ind
        .value()
        .constructors()
        .iter()
        .map(|cons| cons.name().last().to_string())
    })
    .collect()
}

/// Every spelling a loaded module's declarations can be REFERRED to by,
/// mapped to the declaration it names: the module that declares it, the
/// declaration's own spelled name, and whether it is a constructor.
///
/// Two spellings per constructor on purpose, both for REFERENCE lookup: a
/// reference inside the defining module may be written bare (`cons`), while
/// a reference elsewhere is `List.cons`. Both find their declaration here.
/// The `use` judgment then asks about the declaration's OWN spelling
/// (`item_spelling` = `List.cons`), so `{List.cons}` selects it and
/// `{cons}` does not — the bare form is still reachable through `open
/// T {cons}` and inside the defining module, which is why the bare key is
/// kept in the index.
/// One declaration a loaded module provides, as the judgment needs it:
/// the owner, the declaration's own spelled name, whether it is a
/// constructor, and its visibility (constructors and class methods inherit
/// the block's).
#[derive(Clone, Debug, PartialEq)]
struct DeclRow {
  owner: ModulePath,
  spelling: NamePath,
  is_ctor: bool,
  vis: Visibility,
}

fn declaration_index(loaded: &LoadedModules) -> Map<String, Vec<DeclRow>> {
  let mut index: Map<String, Vec<DeclRow>> = Map::new();
  let mut push =
    |key: String, owner: &ModulePath, spelling: NamePath, is_ctor: bool, vis: Visibility| {
      let entry = index.entry(key).or_default();
      let row = DeclRow {
        owner: owner.clone(),
        spelling,
        is_ctor,
        vis,
      };
      if !entry.contains(&row) {
        entry.push(row);
      }
    };
  for module in loaded.modules() {
    let owner = module.path().clone();
    for ctx in module.defs() {
      let def = ctx.value();
      let spelling = def.name.clone();
      // MACRO-GENERATED declarations are EXEMPT, matching the self-hosted
      // gate, whose index is built from parsed decls and so never contains
      // them (`use_completeness.mo`'s header records the asymmetry: "macro-
      // generated names are silent, on both sides of the rule"). Expansion
      // gives generated decls the default (zero) source location,
      // `SourceContext::no_ctx`; a parsed decl is always at line >= 1.
      //
      // The remedy a real rule would offer does not exist yet either:
      // `MetaDecl.d_def` carries no visibility, so a derive cannot emit
      // `pub`. Recorded as follow-up in
      // `plans/implementations/visibility-declarations.md`.
      let vis = if ctx.loc.start.line == 0 {
        Visibility::Pub
      } else {
        def.vis
      };
      push(spelling.to_string(), &owner, spelling, false, vis);
    }
    // Macro declarations are EXEMPT from the boundary: the decl-gen form
    // (`defmacro f p := decls { ... }`) carries no visibility field in
    // either compiler, so a macro name that crossed a mote could not be
    // marked `pub` -- the rule would have no remedy to offer. They are
    // compile-time-only and expanded away before checking; the
    // declarations they generate carry their own visibility.
    for ctx in module.get_macro_defs() {
      let spelling = ctx.value().name.clone();
      push(
        spelling.to_string(),
        &owner,
        spelling,
        false,
        Visibility::Pub,
      );
    }
    for (name, _) in module.decl_gens_map() {
      push(
        name.to_string(),
        &owner,
        name.clone(),
        false,
        Visibility::Pub,
      );
    }
    for ind in module.inductives() {
      let name = ind.name().clone();
      let vis = ind.vis;
      push(name.to_string(), &owner, name.clone(), false, vis);
      match ind.variant() {
        // Only an ordinary inductive names constructors — see
        // `declared_names_of` for why a struct/class must not widen this.
        InductiveVariant::Generic => {
          for cons in ind.constructors() {
            let spelling = cons.name().clone();
            push(
              spelling.last().to_string(),
              &owner,
              spelling.clone(),
              true,
              vis,
            );
            push(spelling.to_string(), &owner, spelling, true, vis);
          }
        }
        // A Rust class stores its methods as the params of the class's
        // single synthesized constructor. Indexed under the QUALIFIED
        // spelling only (`Map.empty`), matching the self-hosted gate: a
        // method is reached through its type's name, and a bare `empty`
        // would be a candidate of every class in the corpus.
        InductiveVariant::Class => {
          if let Some(con) = ind.constructors().first() {
            let cls = name.last().clone();
            for param in con.params() {
              let spelling = NamePath::new(vec![cls.clone(), param.name.clone()]);
              push(spelling.to_string(), &owner, spelling, false, vis);
            }
          }
        }
        InductiveVariant::Struct => {}
      }
    }
  }
  index
}

/// The spelling a brace item must use to select `spelling`: the whole
/// `NamePath`, constructors included.
///
/// `declared_names_of` — this check's own oracle, and the self-hosted
/// `decl_carried_names` it mirrors — lists a constructor by its dotted
/// spelling (`List.cons`), so `use std::list {List.cons}` selects it while
/// `{cons}` names nothing at all. Suggestion and reachability use the same
/// spelling, or the codemod emits a list item the validator rejects.
fn item_spelling(spelling: &NamePath, is_ctor: bool) -> NamePath {
  let _ = is_ctor;
  spelling.clone()
}

/// The bare names a consumer reaches from another module without saying so.
///
/// Runs on the PARSED decls, before elaboration — the same timing as
/// `validate_use_names`, and for the same reason: elaboration rewrites a
/// resolved bare reference into its defining module's own spelling, which
/// is exactly the information this check needs to NOT have.
///
/// Returns nothing at all for a module with an unfiltered `open` (`open T`
/// or `open T {*}`): such an `open` can put an unbounded set of names in
/// scope, so anything said about it would be a guess. Silence there is a
/// Record a `with` block's own member names as bare in the linter's opened
/// set: each inner declaration's name with the block prefix removed (and its
/// bare tail). Nested blocks recurse under their own composed prefix.
fn open_with_block_names(path: &NamePath, decls: &[Decl], opened: &mut Set<NamePath>) {
  for d in decls {
    if let Decl::WithBody {
      path: inner_path,
      decls: inner,
    } = d
    {
      open_with_block_names(inner_path, inner, opened);
      continue;
    }
    if let Some(tail) = d.to_ref().remove_prefix(path) {
      opened.insert(tail.clone());
      opened.insert(NamePath::single(tail.last().clone()));
    }
  }
}

/// false negative, never a false positive.
/// The gate's findings. `consumer_mote` is the consumer FILE's mote, from
/// its manifest, so the package-private boundary can be judged; `None`
/// means the file is outside any mote (a script, or a caller with no file
/// to resolve), where there is no boundary to cross.
pub fn unimported_names_from(
  consumer: &ModulePath,
  consumer_mote: Option<&str>,
  decls: &[SourceContext<Decl>],
  loaded: &LoadedModules,
) -> Vec<UnimportedName> {
  let test_mode = loaded.config.test_mode;
  let mut opened_bare: Set<NamePath> = Set::default();
  // The `open` SITE, for the visibility half: a reference judge skips every
  // opened name, so an `open` that reaches another mote's package-private
  // declaration has to be caught where it is written.
  let mut open_items: Vec<(NamePath, String)> = Vec::new();
  for ctx in decls {
    // A `with` block opens its own members inside its body. The linter works
    // at whole-file granularity, so treat each inner declaration's
    // block-relative name as opened (same policy as a real `open`).
    if let Decl::WithBody { path, decls: inner } = ctx.value() {
      open_with_block_names(path, inner, &mut opened_bare);
      continue;
    }
    let (path, filter) = match ctx.value() {
      Decl::Open(o) => (&o.path, &o.filter),
      Decl::ScopedOpen { path, filter, .. } => (path, filter),
      _ => continue,
    };
    let OpenFilter::Only(names) = filter else {
      // `open T` / `open T {*}` — see the doc comment.
      return Vec::new();
    };
    for name in names {
      // A brace item in an `open` list spells a MEMBER of `T`, and the
      // reference site writes its last segment (`open List {length}` makes
      // `length` bare).
      let segments = spelling_segments(name);
      opened_bare.insert(NamePath::new(segments.clone()));
      if let Some(last) = segments.last() {
        opened_bare.insert(NamePath::single(last.clone()));
      }
      open_items.push((
        path.clone(),
        segments
          .last()
          .map(|i| i.as_str().to_string())
          .unwrap_or_default(),
      ));
    }
  }

  let uses: Vec<&Use> = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::Use(u) => Some(u),
      _ => None,
    })
    .collect();
  let selection = reexport_selection(uses.clone(), loaded, use_selection_map(uses, test_mode));
  let ambient = ambient_seen_modules(loaded);
  let index = declaration_index(loaded);
  let own = names_of_decls(decls);
  let mut own_keys = own_declared_keys(decls);
  // The elaborated consumer, when it happens to be loaded already (a
  // corpus-wide run; never a single-file one), carries what the parse
  // cannot: the names decl-gen macros GENERATE. `derive_lens! Point`
  // makes `Point.x`, `derive_cli! C` makes `parse_<c>`, and neither is a
  // `Decl` in the file — so a file that generates them looks, to a
  // parse-time walk, exactly like a file that reaches them from wherever
  // else the flat namespace happens to have them (`examples::derive` has
  // its own `Point.x`). They are this module's OWN declarations and no
  // `use` line could ever name them, so they must never be reported.
  if let Some(current) = loaded.get_module(consumer) {
    own_keys.extend(declared_names_of(current));
    // ...and the constructor tails `declared_names_of` is not allowed to
    // carry, for the reason `own_declared_keys` gives: they are names this
    // module's own scope binds, and a loaded module that spells one the
    // same way must not be mistaken for its owner.
    own_keys.extend(own_constructor_tails(current));
  }

  let parsed = module(
    consumer.clone(),
    ParsedModule {
      decls: decls.to_vec(),
      module_doc: None,
    },
  );
  let written = collect_module_references(&parsed);
  let mut written_bare = written.bare;
  written_bare.extend(collect_macro_call_names(decls, loaded));

  let mut out: Vec<UnimportedName> = Vec::new();
  let mut seen: Set<NamePath> = Set::default();

  // The `open` SITE first: an opened name is skipped by both reference
  // judges below, so this is the only place a hidden declaration reached
  // through `open T {n}` can be caught. The declaration is found as the
  // dotted member (`open IO {println}` -> `IO.println`, `open MetaParam
  // {p}` -> `MetaParam.p`), then as a plain name.
  for (path, item) in &open_items {
    let dotted = format!("{}.{}", path, item);
    let Some(rows) = index.get(&dotted).or_else(|| index.get(item)) else {
      continue;
    };
    if rows
      .iter()
      .any(|row| decl_row_visible(consumer, consumer_mote, row))
    {
      continue;
    }
    let Some(row) = rows.first() else { continue };
    let name = NamePath::single(Identifier::new(item.clone()));
    if !seen.insert(name.clone()) {
      continue;
    }
    out.push(UnimportedName {
      name,
      owner: row.owner.clone(),
      spelling: row.spelling.clone(),
      is_constructor: row.is_ctor,
      kind: FindingKind::Hidden,
      vis: row.vis,
    });
  }

  // A QUALIFIED reference names its module outright (`std::map::HashMap`),
  // so it is judged against that module's qualified axis -- the axis
  // `use M {}` and bare `use M` leave wide open. Nothing here is ambiguous
  // the way a bare name is: there is no guessing which module was meant.
  for (module, name) in &written.qualified {
    // The declaration's OWN spelling in `module`, which is what a brace
    // item has to say: `std::list::cons` names the same declaration as
    // `List.cons`, and only the latter is a legal list item.
    let declared = index
      .get(&name.to_string())
      .and_then(|rows| rows.iter().find(|row| row.owner == *module));
    let Some(row) = declared else {
      // Not a top-level declaration of `module` at all: no brace item
      // could name it, so there is nothing to suggest. Whether the name
      // exists anywhere is resolution's business, not this check's.
      continue;
    };
    let spelling = item_spelling(&row.spelling, row.is_ctor);
    let is_ctor = row.is_ctor;
    let accounted_by_name =
      own.contains(name) || own_keys.contains(&name.to_string()) || opened_bare.contains(name);
    let selected = module == consumer
      || row_imported(
        consumer, &ambient, &selection, &spelling, is_ctor, module, true,
      );
    let visible = accounted_by_name || (selected && decl_row_visible(consumer, consumer_mote, row));
    if visible || !seen.insert(name.clone()) {
      continue;
    }
    let kind = if selected && !decl_row_visible(consumer, consumer_mote, row) {
      FindingKind::Hidden
    } else {
      FindingKind::Unimported
    };
    out.push(UnimportedName {
      name: name.clone(),
      owner: module.clone(),
      spelling,
      is_constructor: is_ctor,
      kind,
      vis: row.vis,
    });
  }

  for name in written_bare {
    if own.contains(&name)
      || own_keys.contains(&name.to_string())
      || opened_bare.contains(&name)
      || !seen.insert(name.clone())
    {
      continue;
    }
    let Some(candidates) = index.get(&name.to_string()) else {
      // Declared in no loaded module at all: either a local binding or a
      // genuinely unknown name, which resolution reports on its own terms.
      // Not this check's business.
      continue;
    };
    let imported = |row: &DeclRow| {
      row_imported(
        consumer,
        &ambient,
        &selection,
        &row.spelling,
        row.is_ctor,
        &row.owner,
        false,
      )
    };
    let reachable = candidates
      .iter()
      .any(|row| imported(row) && decl_row_visible(consumer, consumer_mote, row));
    if reachable {
      continue;
    }
    // An imported (or ambient) candidate that only visibility rejects: the
    // declaration itself has to be marked `pub`. Otherwise this is a
    // missing import.
    let hidden = candidates
      .iter()
      .find(|row| imported(row) && !decl_row_visible(consumer, consumer_mote, row));
    // Prefer naming a module the consumer already `use`s — the fix is then
    // one more item in an existing brace list, not a new line.
    let fallback = candidates
      .iter()
      .find(|row| selection.contains_key(&row.owner))
      .or_else(|| candidates.first())
      .expect("`index` values are never empty");
    let pick = hidden.unwrap_or(fallback);
    let kind = if hidden.is_some() {
      FindingKind::Hidden
    } else {
      FindingKind::Unimported
    };
    out.push(UnimportedName {
      name,
      owner: pick.owner.clone(),
      spelling: item_spelling(&pick.spelling, pick.is_ctor),
      is_constructor: pick.is_ctor,
      kind,
      vis: pick.vis,
    });
  }
  out.sort_by(|a, b| a.name.to_string().cmp(&b.name.to_string()));
  out
}

/// What a file would have to add to its own `use` lines to be complete,
/// computed the same way [`unimported_names`] computes it — from the file's
/// SOURCE, because the check needs the parsed decls and the loaded `Module`
/// has already been through elaboration (which rewrites a bare reference to
/// its defining module's qualified spelling, erasing the axis).
pub struct ImportCompletion {
  pub unimported: Vec<UnimportedName>,
  /// 1-indexed line a brand-new `use` line is inserted BEFORE: the first
  /// `use`/`open` in the file, or — for a file with neither — its first
  /// declaration that is not the `#![mote …]` attribute, so the new
  /// imports land below the attribute and above the code.
  pub insert_line: u32,
}

/// The `organize-imports` codemod's window into the completeness check: how
/// this file's own text falls short. `Err` only for a parse failure, which
/// the caller reports like any other (a file that does not parse has no
/// `use` lines to fix).
pub fn import_completion(
  path: &ModulePath,
  text: &str,
  file: Option<PathBuf>,
  loaded: &LoadedModules,
) -> Result<ImportCompletion, String> {
  let file_path = file.unwrap_or_else(|| path.to_file_path());
  let context = ModuleContext::new(path.clone(), Some(file_path.clone()));
  let decls = load_decls_from_text_with_path(text, &context)?;
  let insert_line = decls
    .iter()
    .find(|ctx| matches!(ctx.value(), Decl::Use(_) | Decl::Open(_)))
    .map(|ctx| ctx.loc.start.line)
    .or_else(|| {
      decls
        .iter()
        .find(|ctx| !matches!(ctx.value(), Decl::MoteAttr { .. }))
        .map(|ctx| ctx.loc.start.line)
    })
    .unwrap_or(1);
  Ok(ImportCompletion {
    unimported: unimported_names_from(
      path,
      mote_name_of_file(&file_path).as_deref(),
      &decls,
      loaded,
    ),
    insert_line,
  })
}

fn check_one_use_name(
  module_path: &ModulePath,
  names: &[String],
  n: &Identifier,
  file: Option<&std::path::Path>,
) -> Result<(), LoadingError> {
  let name = n.as_str();
  if names.iter().any(|x| x == name) {
    return Ok(());
  }
  Err(LoadingError::Generic(unknown_use_name_error(
    file,
    module_path,
    name,
    dotted_spelling_of(names, name),
  )))
}

/// The declared name `n` is the TAIL of, if the module declares one --
/// `length` is the tail of `List.length`. A brace item is matched by full
/// spelling, so an unqualified tail never binds; this is what turns that
/// error into one that names the spelling the user actually wanted.
fn dotted_spelling_of<'a>(names: &'a [String], n: &str) -> Option<&'a str> {
  names
    .iter()
    .find(|x| x.rsplit('.').next() == Some(n) && x.len() > n.len())
    .map(|x| x.as_str())
}

/// The `::` spelling of a module path, for messages that tell the user
/// what to WRITE. `ModulePath`'s own `Display` is `.`-joined on purpose
/// (`QualifiedName`'s `fmt` records why: qualify.mo's symbol encoding
/// depends on it), so a message built from it would name a `use` line no
/// one can type -- `use std.list {length}`. `lang/src/module.mo` renders
/// this error with `module_path_to_string`, which already joins with
/// `::`, so the two runtimes' messages read the same.
fn module_path_spelling(path: &ModulePath) -> String {
  path
    .segments()
    .iter()
    .map(|i| i.as_str())
    .collect::<Vec<&str>>()
    .join("::")
}

fn unknown_use_name_error(
  file: Option<&std::path::Path>,
  path: &ModulePath,
  n: &str,
  dotted: Option<&str>,
) -> String {
  let spelled = module_path_spelling(path);
  let where_ = match file {
    Some(f) => format!("  `use {spelled} {{{n}}}` in {}\n", f.display()),
    None => format!("  `use {spelled} {{{n}}}`\n"),
  };
  let hint = match dotted {
    Some(d) => format!(
      "  hint: `{d}` is declared there — a brace item is matched against a declaration's full spelled name, not its last segment\n  hint: write `use {spelled} {{{d}}}`"
    ),
    None => format!(
      "  hint: a brace item names a top-level declaration exactly; nothing in `{spelled}` is declared as `{n}`\n  hint: if the module is needed only for its qualified names, write `use {spelled} {{}}`"
    ),
  };
  format!("error: `{spelled}` declares no `{n}`\n{where_}{hint}")
}

pub fn load_decls(
  path: &ModulePath,
  search_paths: &SearchPaths,
) -> Result<Vec<SourceContext<Decl>>, String> {
  let file_path =
    resolve_module_file(path, search_paths).ok_or_else(|| format!("module not found: {path}"))?;
  let text = read_to_string(&file_path).map_err(|e| e.to_string())?;
  load_decls_from_text_with_path(
    &text,
    &ModuleContext {
      file: Some(file_path),
      path: path.clone(),
    },
  )
}

pub fn load_decls_from_text(text: &str) -> Result<Vec<SourceContext<Decl>>, String> {
  load_decls_from_text_with_path(text, &Default::default())
}

pub fn load_decls_from_text_with_path(
  text: &str,
  context: &ModuleContext,
) -> Result<Vec<SourceContext<Decl>>, String> {
  let parsed = parse_file_with_path(text, &context).map_err(|e| format!("{e}"))?;
  // Before `use` resolution, so a feature-gated `use` loads nothing.
  let decls = filter_cfg_feature_decls(parsed.decls, context)?;
  // Here rather than in `load_decls`, because the file the user names on
  // the command line never goes through `load_decls` -- only its
  // dependencies do -- and `use lib.x` has to work in it too.
  Ok(match &context.file {
    Some(file) => resolve_lib_alias_uses(decls, file),
    None => decls,
  })
}

/// Drop declarations whose `#[cfg]` is false under the active feature set
/// (`crate::cfg`). A feature is a `(mote, feature)` pair; the file's mote
/// is looked up only when some `#[cfg]` names a feature.
fn filter_cfg_feature_decls(
  decls: Vec<SourceContext<Decl>>,
  context: &ModuleContext,
) -> Result<Vec<SourceContext<Decl>>, String> {
  let mut gated = false;
  for d in &decls {
    gated |= crate::cfg::mentions_feature(crate::cfg::decl_attributes(d.value()));
  }
  if !gated {
    return Ok(decls);
  }
  // The file's own mote and its manifest `[features]`; a file outside any
  // mote falls back to its module path's first segment, with no defaults.
  let manifest = context
    .file
    .as_deref()
    .and_then(|f| f.parent())
    .and_then(crate::term::mote::Manifest::discover)
    .map(|(_, m)| m);
  let mote = manifest
    .as_ref()
    .and_then(|m| m.mote.as_ref().map(|meta| meta.name.clone()))
    .or_else(|| context.path.first().map(|i| i.as_str().to_owned()));
  let mut set = crate::cfg::active();
  if let (Some(m), Some(name)) = (&manifest, &mote) {
    set = set.with_manifest_features(name, &m.features);
  }
  let mut kept = Vec::with_capacity(decls.len());
  for d in decls {
    if crate::cfg::keep(
      crate::cfg::decl_attributes(d.value()),
      &set,
      mote.as_deref(),
    ) {
      kept.push(d);
    }
  }
  Ok(kept)
}

fn filter_cfg_test_decls(
  decls: Vec<SourceContext<Decl>>,
  test_mode: bool,
) -> Vec<SourceContext<Decl>> {
  if test_mode {
    return decls;
  }
  decls
    .into_iter()
    .filter(|ctx| match ctx.value() {
      Decl::Use(u) => !u.has_cfg_test_attr(),
      Decl::Open(o) => !o.has_cfg_test_attr(),
      _ => true,
    })
    .collect()
}

pub fn load_module_from_text(
  text: &str,
  path: &ModulePath,
  loaded: &mut LoadedModules,
) -> Result<(), LoadingError> {
  load_module_from_text_at(text, path, None, loaded)
}

/// `load_module_from_text` for a caller that knows the REAL file `text` came
/// from. Worth passing whenever it is known: a `ModulePath` cannot represent
/// an absolute path (`From<PathBuf>` drops the root component), so the
/// `path.to_file_path()` fallback turns `/tmp/x/a.mo` into `tmp/x/a.mo` --
/// a path that resolves to nothing. `use lib.x` needs the real one to find
/// which mote the file belongs to.
pub fn load_module_from_text_at(
  text: &str,
  path: &ModulePath,
  file: Option<PathBuf>,
  loaded: &mut LoadedModules,
) -> Result<(), LoadingError> {
  let file_path = file.unwrap_or_else(|| path.to_file_path());
  let module_context = ModuleContext::new(path.clone(), Some(file_path.clone()));
  let parse_start = Instant::now();
  let init_decls = load_decls_from_text_with_path(text, &module_context)
    .map_err(|e| format!("parse error for {}: {e}", path))?;
  let parse_dur = parse_start.elapsed();
  let mut in_progress = crate::empty_set();
  // The chain of modules whose `use`s are being walked, for the cycle
  // message. This entry point seeds it with the module under check, so a
  // `use` that reaches back here reports a real chain.
  let mut ancestry: Vec<ModulePath> = vec![path.clone()];
  // A caller-supplied source is always the module being asked about, never
  // a dependency the loader reached on its own — so it is checked for
  // completeness once built, below. `written_decls` is kept parsed for
  // that (see `load_module_files_impl`).
  let written_decls = init_decls.clone();
  *loaded = load_decl_uses_modules(
    &init_decls,
    loaded.clone(),
    &mut in_progress,
    &mut ancestry,
    Some(&file_path),
  )?;
  let init_decls = filter_cfg_test_decls(init_decls, loaded.config.test_mode);
  if let Err(e) = validate_open_filters(&init_decls) {
    let file_path = path.to_file_path();
    let rendered = render_type_error_with_source(text, &e, false, Some(&file_path));
    return Err(LoadingError::Generic(rendered));
  }
  let tc_start = Instant::now();
  // The De-Bruijn/MetaId-based checker — see
  // plans/implementations/typechecker-de-bruijn-core.md and
  // plans/implementations/core-term-closure-evaluator.md (the old
  // name-keyed-unifier checker this replaced has been removed entirely).
  let init_decls_result =
    crate::core_check_module::type_check_module_decls_new(&path, init_decls, loaded);
  let init_decls = init_decls_result.map_err(|e| {
    let file_path = path.to_file_path();
    let rendered = render_type_error_with_source(text, &e, false, Some(&file_path));
    LoadingError::Generic(rendered)
  })?;
  let tc_dur = tc_start.elapsed();
  if loaded.config.benchmark {
    eprintln!(
      "  [{}] parse={} typeck={}",
      path,
      format_duration(parse_dur),
      format_duration(tc_dur),
    );
  }
  loaded.add_module(module(
    path.clone(),
    ParsedModule {
      decls: init_decls,
      module_doc: None,
    },
  ));
  check_use_completeness(path.clone(), &written_decls, loaded, Some(&file_path))?;
  Ok(())
}

/// Like `load_module_from_text`, but for a caller (`check_files`) that
/// wants the STRUCTURED `TypeError` a type-check failure produced —
/// `LoadingError::Type(e)`, not `load_module_from_text`'s own
/// `LoadingError::Generic(rendered_string)` — so it can turn each
/// individual error into its own positioned `Diagnostic` instead of one
/// opaque pre-rendered text blob. A separate function rather than a
/// parameter on `load_module_from_text` itself: that function's callers
/// (`Run`/`Test`/`Repl`, via `load_module`/`load_module_files`) all just
/// `Display` the error as one human-readable string today, and changing
/// its own error branch would flow through to `LoadingError::Type`'s
/// plainer `Display` (no source-context box) for those, an unrelated UX
/// regression this function avoids entirely by never touching the
/// original. Everything before the type-check step is intentionally
/// identical to `load_module_from_text` (parsing/scope logic is shared,
/// unchanged, and not what this function exists to affect).
pub fn load_module_from_text_typed(
  text: &str,
  path: &ModulePath,
  loaded: &mut LoadedModules,
) -> Result<(), LoadingError> {
  load_module_from_text_typed_at(text, path, None, loaded)
}

/// `load_module_from_text_typed` for a caller that knows the real file --
/// see `load_module_from_text_at` for why that matters.
pub fn load_module_from_text_typed_at(
  text: &str,
  path: &ModulePath,
  file: Option<PathBuf>,
  loaded: &mut LoadedModules,
) -> Result<(), LoadingError> {
  load_module_from_text_typed_at_opts(text, path, file, loaded, true)
}

/// `load_module_from_text_typed_at` with the use-completeness gate made
/// optional. Only the module the user actually asked about is checked for
/// completeness (`load_module_files_impl`'s `top_level`): a dependency's
/// own violation belongs to the dependency's own file, which a corpus
/// check reaches on its own pass, so an importer must not fail on it.
/// `check_files`' dependency cache checks each dependency once, without
/// completeness, and the corpus loop then checks that same file as a
/// top-level one -- which is where its completeness is enforced.
pub fn load_module_from_text_typed_at_opts(
  text: &str,
  path: &ModulePath,
  file: Option<PathBuf>,
  loaded: &mut LoadedModules,
  top_level: bool,
) -> Result<(), LoadingError> {
  let file_path = file.unwrap_or_else(|| path.to_file_path());
  let module_context = ModuleContext::new(path.clone(), Some(file_path.clone()));
  let init_decls = load_decls_from_text_with_path(text, &module_context)
    .map_err(|e| format!("parse error for {}: {e}", path))?;
  let mut in_progress = crate::empty_set();
  // See `load_module_from_text_at`: same ancestry seed, same reason.
  let mut ancestry: Vec<ModulePath> = vec![path.clone()];
  // See `load_module_from_text_at`: a caller-supplied source is checked for
  // completeness once built, and `written_decls` is the parsed set it needs.
  let written_decls = init_decls.clone();
  *loaded = load_decl_uses_modules(
    &init_decls,
    loaded.clone(),
    &mut in_progress,
    &mut ancestry,
    Some(&file_path),
  )?;
  let init_decls = filter_cfg_test_decls(init_decls, loaded.config.test_mode);
  validate_open_filters(&init_decls)?;
  // Capture macro-call / `#[derive]` references from the pre-expansion
  // decls (macro calls are expanded away by `type_check_module_decls_new`
  // below, so this is the last chance to record them for
  // `collect_referenced_names`'s unused-import analysis).
  let macro_call_names = collect_macro_call_names(&init_decls, loaded);
  let init_decls_result =
    crate::core_check_module::type_check_module_decls_new(&path, init_decls, loaded);
  let init_decls = init_decls_result.map_err(LoadingError::Type)?;
  let mut built = module(
    path.clone(),
    ParsedModule {
      decls: init_decls,
      module_doc: None,
    },
  );
  built.set_macro_call_names(macro_call_names);
  loaded.add_module(built);
  if top_level {
    check_use_completeness(path.clone(), &written_decls, loaded, Some(&file_path))?;
  }
  Ok(())
}

/// Returns the directory holding the `init` mote's sources when loading from
/// the filesystem — `init/src`, not `init`, since every mote keeps its modules
/// under `src/` (`plans/packaging/package-system.md` §5a). `MONAD_STDLIB`
/// overrides it and is likewise expected to name the *source* directory.
fn stdlib_dir() -> std::path::PathBuf {
  if let Ok(dir) = std::env::var("MONAD_STDLIB") {
    return std::path::PathBuf::from(dir);
  }
  // `crate::repo_root()` is the checkout root; init/src/ hangs off it.
  crate::repo_root().join("init").join("src")
}

/// Sibling of `stdlib_dir()` for the `std` mote (see AGENTS.md's
/// "init vs std" section) — derived as `stdlib_dir()`'s own sibling
/// rather than an independent `MONAD_STDLIB`-style override, since both
/// motes are expected to live side by side in any real deployment layout
/// (default or `MONAD_STDLIB`-relocated alike). Two levels up, because
/// `stdlib_dir()` now points inside `init/src`.
fn std_dir() -> std::path::PathBuf {
  stdlib_dir()
    .parent()
    .and_then(|p| p.parent())
    .map(|p| p.join("std").join("src"))
    .unwrap_or_else(|| std::path::PathBuf::from("std").join("src"))
}

/// Sibling of `std_dir()` for the `sys` mote: the OS floor `std` is built
/// on. Same derivation, so a relocated toolchain keeps the three side by
/// side.
fn sys_dir() -> std::path::PathBuf {
  stdlib_dir()
    .parent()
    .and_then(|p| p.parent())
    .map(|p| p.join("sys").join("src"))
    .unwrap_or_else(|| std::path::PathBuf::from("sys").join("src"))
}

/// `(module path, source text)` pairs for the always-loaded `init`+`std`
/// packages, in dependency order (`prelude`/`init.id`/`init.io`/
/// `init.number` have no deps; `init.math` depends on `init.number`;
/// `init.string` depends on `init.math`; `init.list` has no deps;
/// `init` — `init/lib.mo`, the ambient re-export hub — depends on
/// `init.id`/`init.io`/`init.number`/`init.math`/`init.string`/
/// `init.list`; `std.path` has no deps; `std.io` depends on `std.path`;
/// `std.process` has no deps; `std` — `std/lib.mo`, the ambient re-export
/// hub — depends on `std.path`/`std.io`/`std.process`) — the same order
/// `init_module` below loads them in, factored out so a caller that needs
/// the raw `Decl`s (not just an already-checked `Module`) can get them
/// without hand-duplicating this path/order list. Sources are read from
/// disk at runtime (via `stdlib_dir()`/`std_dir()`).
///
/// Every entry is a full two-segment `<mote>.<module>` path, and that is
/// load-bearing rather than tidiness: a `use` must name a mote or `lib`
/// (`validate_use_qualification`, above), so the hubs' own re-exports —
/// `init/lib.mo`'s `pub use lib::io {*}` and `std/lib.mo`'s
/// `pub use lib::path {*}` — reach the loader as `init.io`, `std.path`,
/// and nothing declares a module under a bare name any more. A seed
/// registered as bare `io` would be a module no `Decl::Use` could ever
/// name, and `build_core_program`'s capture set (which keys the init
/// package by these paths) would then hold a hub whose own `use`s point
/// at paths it does not contain — `uses unloaded module: init.io`. The
/// one exception is `'prelude`, which is deliberately not nameable at all.
/// See AGENTS.md's "init vs std" section.
pub fn init_package_sources() -> Result<Vec<(ModulePath, PathBuf, String)>, LoadingError> {
  {
    let init_dir = stdlib_dir();
    let std_dir = std_dir();
    let sys_dir = sys_dir();
    // `sys` is seeded ahead of `std` because `std/io.mo` now uses it: the
    // floor's `Sys.*` wrappers are what `file_exists`/`is_dir`/`file_size`/
    // `get_env`/`list_dir` are built on. Order is dependency order, the
    // same rule the rest of this list follows (`errno` and `signal` first:
    // `sys.sys` uses both).
    let entries: [(ModulePath, std::path::PathBuf); 27] = [
      (mpt("'prelude"), init_dir.join("prelude.mo")),
      (
        ModulePath::new(vec![id("init"), id("id")]),
        init_dir.join("id.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("io")]),
        init_dir.join("io.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("number")]),
        init_dir.join("number.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("math")]),
        init_dir.join("math.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("string")]),
        init_dir.join("string.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("list")]),
        init_dir.join("list.mo"),
      ),
      // Lockstep with the hub: `init/src/lib.mo` re-exports
      // `lib::copy`, so `init.copy` must be as loadable as
      // `init.list`. See the embed branch's comment above.
      (
        ModulePath::new(vec![id("init"), id("copy")]),
        init_dir.join("copy.mo"),
      ),
      // `shared` is imported by name (`use init::shared {Shared}`), and
      // `clone` is re-exported by the hub alongside `copy`; both must be
      // loadable for the same reason `init.copy` is.
      //
      // `view` comes FIRST: `shared.mo` is a `Shared A` around a `View A`, so
      // it names `Cell`/`View`/`View.clone` from `init::view`. Absent from
      // this list, loading `shared` panics in `load_modules` with
      // "uses unloaded module: init.view" -- which is how every doc fence
      // (and every `check`) failed once `Shared` became view-backed.
      (
        ModulePath::new(vec![id("init"), id("view")]),
        init_dir.join("view.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("shared")]),
        init_dir.join("shared.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("clone")]),
        init_dir.join("clone.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("bigint")]),
        init_dir.join("bigint.mo"),
      ),
      (mpt("init"), init_dir.join("lib.mo")),
      // `Buf E` / `ByteBuf` are portable memory, so they live in `init/`
      // (AGENTS.md, "init vs std"); `std/bytebuf.mo` and `std/buf.mo` are
      // re-export shims. `buf` uses `lib::bytebuf`, so it loads after it.
      (
        ModulePath::new(vec![id("init"), id("bytebuf")]),
        init_dir.join("bytebuf.mo"),
      ),
      (
        ModulePath::new(vec![id("init"), id("buf")]),
        init_dir.join("buf.mo"),
      ),
      (
        ModulePath::new(vec![id("sys"), id("errno")]),
        sys_dir.join("errno.mo"),
      ),
      (
        ModulePath::new(vec![id("sys"), id("signal")]),
        sys_dir.join("signal.mo"),
      ),
      (
        ModulePath::new(vec![id("sys"), id("text")]),
        sys_dir.join("text.mo"),
      ),
      (
        ModulePath::new(vec![id("sys"), id("raw")]),
        sys_dir.join("raw.mo"),
      ),
      (
        ModulePath::new(vec![id("sys"), id("sys")]),
        sys_dir.join("sys.mo"),
      ),
      (mpt("sys"), sys_dir.join("lib.mo")),
      (
        ModulePath::new(vec![id("std"), id("path")]),
        std_dir.join("path.mo"),
      ),
      // Ahead of `std.io`, which uses them: see the embed branch.
      (
        ModulePath::new(vec![id("std"), id("bytebuf")]),
        std_dir.join("bytebuf.mo"),
      ),
      (
        ModulePath::new(vec![id("std"), id("stream")]),
        std_dir.join("stream.mo"),
      ),
      (
        ModulePath::new(vec![id("std"), id("io")]),
        std_dir.join("io.mo"),
      ),
      (
        ModulePath::new(vec![id("std"), id("process")]),
        std_dir.join("process.mo"),
      ),
      (mpt("std"), std_dir.join("lib.mo")),
    ];
    let mut sources = Vec::with_capacity(entries.len());
    for (path, file) in entries {
      let text = std::fs::read_to_string(&file)
        .map_err(|e| LoadingError::Generic(format!("failed to read {}: {}", file.display(), e)))?;
      sources.push((path, file, text));
    }
    Ok(sources)
  }
}

pub fn init_module(mut loaded: LoadedModules) -> Result<LoadedModules, LoadingError> {
  let sources = init_package_sources()?;
  // Two phases. The default modules are NOT a DAG in practice: under the
  // `bignat` feature (now `init`'s manifest `default`) the prelude's
  // `nat_to_big`/`nat_of_big` and its `Nat` arithmetic name `BigNat.*`,
  // which lives in `init/bigint.mo`, while `bigint.mo` itself names
  // `List`/`U64` from the prelude. Type-checking each module as it loads
  // therefore fails whichever of a mutual pair comes second, because the
  // first's decls are not in `loaded` yet -- which is exactly how `main`'s
  // `default = []` used to hide it.
  //
  // Phase 1 registers every module's PARSED decls (each `Def` already
  // carries its declared `typ`), so both halves of a mutual pair resolve.
  // Phase 2 rebuilds each module from its CHECKED decls, so nothing
  // downstream observes an unchecked body. This mirrors the self-hosted
  // loader, which collects every `ModuleInfo` before it elaborates.
  for (path, file, text) in &sources {
    let module_context = ModuleContext::new(path.clone(), Some(file.clone()));
    let decls = load_decls_from_text_with_path(text, &module_context)
      .map_err(|e| format!("parse error for {}: {e}", path))?;
    // Elaborate before registering: every `Def` above carries its declared
    // `typ`, but a type like `BigNat` is only a name until elaboration
    // resolves it against what is already loaded, and `ground_truth_from_loaded`
    // registers that LOWERED type. Without this the second half of a mutual
    // pair checks against a `LowerContext` that cannot see the first's
    // structure and reports `BigNat vs A`.
    let decls = crate::eval::r#type::elaborate_decls(decls, &loaded);
    loaded.add_module(module(
      path.clone(),
      ParsedModule {
        decls,
        module_doc: None,
      },
    ));
  }
  for (path, file, text) in &sources {
    // Drop the provisional entry first: `load_module_from_text_at`'s
    // `use`-resolving walk short-circuits on a registered module, so its
    // own dependencies are already satisfied by phase 1.
    loaded.remove_module(path);
    load_module_from_text_at(text, path, Some(file.clone()), &mut loaded)?;
  }
  Ok(loaded)
}

/// The on-disk source files backing the embedded/default modules
/// (`init_module` above), as canonicalized paths. Used by `check_files`/
/// `run_tests`/`organize_imports_for_files` to recognize "this CLI argument
/// literally is one of the always-loaded default modules" precisely — by
/// comparing actual files, not by comparing the last segment of a module
/// path, which false-positives on any file that merely happens to share a
/// name with a default module (e.g. `lang/parser/number.mo` vs the
/// top-level `number` default module).
///
/// Not feature-gated: the `init/src` directory is part of the repo, so the
/// same path list is valid for the sources read at run time.
pub fn default_module_source_files() -> Vec<std::path::PathBuf> {
  let root = crate::repo_root();
  let init_dir = root.join("init").join("src");
  let std_dir = root.join("std").join("src");
  let init_files = [
    "prelude.mo",
    "id.mo",
    "io.mo",
    "number.mo",
    "math.mo",
    "string.mo",
    "list.mo",
    "copy.mo",
    "shared.mo",
    "clone.mo",
    "bigint.mo",
    "lib.mo",
    // `Buf E` / `ByteBuf` moved to `init/` (portable memory); `std/bytebuf.mo`
    // and `std/buf.mo` are re-export shims. Kept in lockstep with the
    // `init_package_sources` entries above.
    "bytebuf.mo",
    "buf.mo",
  ];
  let std_files = [
    "path.mo",
    "bytebuf.mo",
    "stream.mo",
    "io.mo",
    "process.mo",
    "lib.mo",
  ];
  init_files
    .iter()
    .filter_map(|name| init_dir.join(name).canonicalize().ok())
    .chain(
      std_files
        .iter()
        .filter_map(|name| std_dir.join(name).canonicalize().ok()),
    )
    .collect()
}

pub(crate) fn format_duration(d: std::time::Duration) -> String {
  let nanos = d.as_nanos();
  if nanos < 1_000 {
    format!("{nanos}ns")
  } else if nanos < 1_000_000 {
    format!("{:.0}µs", d.as_micros())
  } else if nanos < 1_000_000_000 {
    format!("{:.2}ms", d.as_secs_f64() * 1000.0)
  } else {
    format!("{:.2}s", d.as_secs_f64())
  }
}

pub fn default_modules() -> Result<LoadedModules, LoadingError> {
  let prelude = LoadedModules::empty();
  init_module(prelude)
}

pub struct ParsedModule {
  pub decls: Vec<SourceContext<Decl>>,
  pub module_doc: Option<Documentation>,
}

// `inductives`/`defs`/`macro_defs`/`decl_gens`/`infix`/`instances` are all
// `Arc`-wrapped -- these are the fields that actually hold real AST
// (every checked `Def`/`Inductive`/`Instance`/`DeclGenDef`/`Infix`'s full
// `Term` tree), so a plain `#[derive(Clone)]` on this struct used to be a
// genuine deep clone of a module's entire checked body. `Module` gets
// cloned as a side effect of `LoadedModules` being cloned once per
// checked/tested file (see `LoadedModules`'s own doc comment) -- wrapping
// these in `Arc` makes `Module::clone()` itself O(1) (a handful of
// refcount bumps) instead of O(this module's own AST size). `uses`/
// `opens`/`scoped_opens`/`doc`/`path` stay plain -- they hold lightweight
// decl metadata (paths/filters), not full ASTs, and there's no evidence
// (from the `valgrind` profiling that motivated this) that they
// contribute measurably, so they're left alone rather than churned on
// spec. The one live mutator (`add_decl`, REPL-only) uses
// `Arc::make_mut` (copy-on-write); every read path is unaffected since
// `&Arc<Map<K,V>>`/`&Arc<Vec<T>>` deref to `&Map<K,V>`/`&[T]` at every
// existing call site.
#[derive(Clone, Debug, PartialEq)]
pub struct Module {
  path: ModulePath,
  inductives: Arc<Map<NamePath, SourceContext<Inductive>>>,
  uses: Vec<SourceContext<Use>>,
  opens: Vec<SourceContext<Open>>,
  defs: Arc<Map<NamePath, SourceContext<Def>>>,
  macro_defs: Arc<Map<NamePath, SourceContext<Def>>>,
  /// Decl-gen macros (`defmacro name params := decls { ... }`) — kept
  /// alongside `macro_defs` (rather than folded into it, since
  /// `DeclGenDef` isn't a `Def`) so `use`-ing a module makes its decl-gen
  /// macros callable too, not just the file that defines them. Previously
  /// `Decl::DeclGen` was dropped entirely at module-storage time (see the
  /// historical comment in `add_decl`), which meant decl-gen macros only
  /// ever worked within the single file that declared them.
  decl_gens: Arc<Map<NamePath, SourceContext<DeclGenDef>>>,
  infix: Arc<Map<Operator, SourceContext<Infix>>>,
  instances: Arc<Vec<SourceContext<Instance>>>,
  /// Names invoked via `derive_lens! Point`-style macro calls
  /// (`Decl::MacroCall`) or `#[derive BEq]` attribute dispatch (mapped to
  /// `derive_beq` via `derive_macro_name`), captured from the
  /// **pre-expansion** decls in `load_module_from_text_typed`. Macro calls
  /// are expanded away before the `Module` is stored, so this set is the
  /// only record `collect_referenced_names` has that they were used —
  /// without it, `use std.derive {derive_beq, ...}` imports that are
  /// *required* for `#[derive]`/`derive!` macro resolution get a spurious
  /// "unused import" warning (and `organize_imports` would wrongly strip
  /// them). Empty for modules not built through the full load pipeline.
  macro_call_names: Set<NamePath>,
  doc: Option<Documentation>,
  /// `open Module [{filter}] in <decl>` scopes recorded for defs/types/
  /// instances that are otherwise stored normally in the maps above. The
  /// `SourceContext<Decl>` is the (unwrapped) inner declaration this open
  /// applies to, used to look up which def a scoped open covers.
  pub(crate) scoped_opens: Vec<(Open, SourceContext<Decl>)>,
}

/// Bare `use Module` (no braces) is deprecated in favor of explicit
/// `use Module {...}` selection. Scans a file's own `use` declarations
/// (not transitively-loaded dependencies — callers should only run this
/// against the directly-requested top-level file's `Module::get_uses()`,
/// to avoid duplicate warnings for a shared module every dependent file
/// happens to `use`) and returns one warning `Diagnostic` per bare `use`.
pub fn bare_use_warnings(
  uses: &[SourceContext<Use>],
  path: Option<&std::path::PathBuf>,
) -> Vec<Diagnostic> {
  uses
    .iter()
    .filter_map(|ctx| {
      let u = ctx.value();
      if u.filter != UseFilter::Bare {
        return None;
      }
      Some(Diagnostic {
        severity: Severity::Warning,
        message: format!("bare `use {}` without braces is deprecated", u.module_path),
        location: Some(u.source_location.clone()),
        path: path.cloned(),
        suggestions: vec![Suggestion {
          message: format!("use `use {} {{*}}` instead", u.module_path),
        }],
        ..Default::default()
      })
    })
    .collect()
}

/// Bare `open Module` (no braces at all) is deprecated in favor of explicit
/// `open Module {*}` — mirrors `bare_use_warnings`. Note `open Module
/// {name1, name2}` (an `OpenFilter::Only` selection) is not bare and does
/// not warn; only the fully-implicit "no braces" form does.
pub fn bare_open_warnings(
  opens: &[SourceContext<Open>],
  path: Option<&std::path::PathBuf>,
) -> Vec<Diagnostic> {
  opens
    .iter()
    .filter_map(|ctx| {
      let o = ctx.value();
      if o.filter != OpenFilter::All {
        return None;
      }
      Some(Diagnostic {
        severity: Severity::Warning,
        message: format!("bare `open {}` without braces is deprecated", o.path),
        location: Some(o.source_location.clone()),
        path: path.cloned(),
        suggestions: vec![Suggestion {
          message: format!("use `open {} {{*}}` instead", o.path),
        }],
        ..Default::default()
      })
    })
    .collect()
}

/// `#[extern "c" ...]` FFI declarations are lowered ONLY by the
/// self-hosted compiler's LLVM path (the `monad_extern_*` C-ABI wrappers
/// in `codegen/emit.mo`, plus `lang/main.mo`'s link-libs plumbing).
/// The Rust host has no C bridge: the parser accepts the attribute and
/// lowers the def to an ordinary native under its own name, so a mote
/// declaring externs still LOADS and type-checks here — but forcing such
/// a def fails at runtime with `unknown native: <name>` from
/// `core_native::exec_native`'s fallback arm. This warns at load time so
/// that failure isn't the first sign something is off. One warning per
/// attributed def, located on the `#[...]` block itself.
pub fn extern_attr_warnings(module: &Module, path: Option<&std::path::PathBuf>) -> Vec<Diagnostic> {
  module
    .defs()
    .into_iter()
    .filter_map(|ctx| {
      let def = ctx.value();
      let attr = def
        .attributes
        .iter()
        .find(|a| a.name.as_str() == "extern")?;
      Some(Diagnostic {
        severity: Severity::Warning,
        message: format!(
          "`#[extern]` on `{}` is ignored by the Rust host; FFI is only supported by the \
           self-hosted compiler",
          def.name
        ),
        location: Some(attr.source_location.clone()),
        path: path.cloned(),
        suggestions: vec![Suggestion {
          message: "compile this program with the self-hosted compiler (lang/main.mo) to call \
                    this C function"
            .into(),
        }],
        ..Default::default()
      })
    })
    .collect()
}

/// `open Module {}` — an explicit but empty name filter — is a hard error,
/// not just a deprecation warning like `bare_open_warnings` above: unlike
/// a bare `open Module`, there's no non-empty spelling to suggest instead,
/// since (per `docs/src/reference.md`'s own "access by path always works"
/// rule) an empty filter imports nothing a plain `use Module {...}` didn't
/// already provide. Scans both plain `Decl::Open` and (recursively, since
/// `decl` can itself be another `ScopedOpen`) `Decl::ScopedOpen`, over the
/// raw parsed decls — called once per file, before `unwrap_scoped_opens`
/// flattens `ScopedOpen` away, from each of `load_module_from_text`/
/// `load_module_from_text_typed`/the recursive dependency loader.
pub fn validate_open_filters(decls: &[SourceContext<Decl>]) -> Result<(), TypeError> {
  fn check_one(
    module_path: &NamePath,
    filter: &OpenFilter,
    loc: &SourceRange,
  ) -> Result<(), TypeError> {
    match filter {
      OpenFilter::Only(names) if names.is_empty() => Err(TypeError::EmptyOpenFilter {
        module_path: module_path.clone(),
        loc: loc.clone(),
      }),
      _ => Ok(()),
    }
  }
  // `ScopedOpen` carries no `source_location` of its own (unlike `Open`)
  // — `fallback_loc` (the enclosing `SourceContext`'s own location) is
  // the closest thing available to point a diagnostic at, and is what
  // `decl` recurses with for any `ScopedOpen` nested inside it too.
  fn check_decl(decl: &Decl, fallback_loc: &SourceRange) -> Result<(), TypeError> {
    match decl {
      Decl::Open(o) => check_one(&o.path, &o.filter, &o.source_location),
      Decl::ScopedOpen {
        path, filter, decl, ..
      } => {
        check_one(path, filter, fallback_loc)?;
        check_decl(decl, fallback_loc)
      }
      _ => Ok(()),
    }
  }
  for ctx in decls {
    check_decl(ctx.value(), &ctx.loc)?;
  }
  Ok(())
}

/// The names a module's own declarations reference, kept apart by the axis
/// each one was WRITTEN on.
///
/// A flat `Set<NamePath>` cannot answer the completeness question, because
/// `M::x` and `M.x` are different claims about the same declaration: a bare
/// `M.x` needs a brace item that selects the declaration BARE, while
/// `M::x` — the same declaration, written module-qualified — is satisfied by
/// `use M {}`, which selects every name of `M` on the qualified axis and
/// none of them bare. Merging the two (as `collect_referenced_names` must,
/// for its own unused-import purpose) would make `use std::base {}` plus
/// `std::base::Ordering.lt` look like an unimported name.
#[derive(Debug, Default)]
struct References {
  /// Written with no module qualifier — `HashMap`, `Map.insert`, `List.cons`.
  bare: Set<NamePath>,
  /// Written `module::name` — judged against the QUALIFIED axis of the
  /// module that was named, not against a declaration's owner.
  qualified: Set<(ModulePath, NamePath)>,
}

impl References {
  fn add_bare(&mut self, path: NamePath) {
    self.bare.insert(path);
  }

  fn add_qualified(&mut self, module: ModulePath, name: NamePath) {
    self.qualified.insert((module, name));
  }

  /// The flat, axis-erased view `collect_referenced_names` publishes.
  fn flatten(&self) -> Set<NamePath> {
    let mut names = self.bare.clone();
    for (_, name) in &self.qualified {
      names.insert(name.clone());
    }
    names
  }
}

/// The names bound by the lambda/pi/forall/match-pattern scopes currently
/// enclosing the term being walked, innermost last.
///
/// A reference whose first segment is on this stack is a LOCAL, not a
/// module-level declaration, so it is no business of the completeness
/// check: `std/src/map.mo` has `(fn mk mv _ _ _ => ...)`, and
/// `lang::parser::core` separately declares a top-level `mk` — without
/// this stack the check would demand `use lang::parser::core {mk}` for a
/// lambda parameter, and (because the codemod then ACTS on that) add a
/// load edge from `std::map` to `lang::parser::core` that cycles.
type Binders = Vec<Identifier>;

fn is_bound(bound: &Binders, name: &NamePath) -> bool {
  name.first().is_some_and(|head| bound.contains(head))
}

/// Walk a `Par` (lambda/pi parameter) for referenced names — its type, and
/// (for explicit `Par::P` params) its default value expression, if any.
///
/// The parameter's own name is NOT referenced here; the caller binds it
/// around the body only, since a parameter type is written in the scope
/// outside the parameter.
fn collect_par_names(par: &Par, refs: &mut References, bound: &mut Binders) {
  match par {
    Par::P(param) => collect_param_names(param, refs, bound),
    Par::I { typ, .. } => collect_term_names(typ, refs, bound),
  }
}

fn collect_param_names(param: &Param, refs: &mut References, bound: &mut Binders) {
  collect_term_names(&param.typ, refs, bound);
  if let Some(default) = &param.default {
    collect_term_names(default, refs, bound);
  }
}

fn collect_literal_names(lit: &Literal, refs: &mut References, bound: &mut Binders) {
  match lit {
    Literal::Str { .. }
    | Literal::Char { .. }
    | Literal::Num { .. }
    | Literal::Float { .. }
    | Literal::Foreign(_) => {}
    Literal::Term(t) => collect_term_names(t, refs, bound),
    Literal::Match { value, cases } => {
      collect_term_names(value, refs, bound);
      for case in cases {
        // The pattern's constructor name is a bare `Identifier` here (not a
        // `Term::Var`) — this is how `open`-imported constructors used only
        // in match arms (never as a call-position reference) get counted.
        refs.add_bare(NamePath::single(case.name.clone()));
        let mut pushed = 0;
        for arg in &case.args {
          bound.push(arg.clone());
          pushed += 1;
        }
        // Pre-elaboration only (`field_pattern` is `None` afterwards): a
        // `{ f := x }`/`Cons { f := x }` pattern binds each named binder.
        // The `..`-covered fields are not modelled — `..` discards, and a
        // name the pattern never mentions can only make this walk more
        // conservative, never wrongly claim a global was reached.
        if let Some(fp) = &case.field_pattern {
          for (_, binder) in &fp.fields {
            bound.push(binder.clone());
            pushed += 1;
          }
        }
        collect_term_names(&case.value, refs, bound);
        for _ in 0..pushed {
          bound.pop();
        }
      }
    }
    Literal::If { value, then, els } => {
      collect_term_names(value, refs, bound);
      collect_term_names(then, refs, bound);
      collect_term_names(els, refs, bound);
    }
    Literal::StructLit { fields, type_name } => {
      for t in fields.values() {
        collect_term_names(t, refs, bound);
      }
      if let Some(tn) = type_name {
        collect_term_names(tn, refs, bound);
      }
    }
    Literal::StructUpdate { base, fields } => {
      // `base` is an ordinary expression — nearly always a local, and
      // since 2026-10-05 possibly a parenthesized call — so it is walked
      // like any other child rather than read as a name.
      collect_term_names(base, refs, bound);
      for t in fields.values() {
        collect_term_names(t, refs, bound);
      }
    }
  }
}

/// Collect every name referenced as a free variable anywhere in `term`
/// (its own name if it's a `Var`, plus everything nested inside it), with
/// the enclosing binder scopes in `bound` excluded. Runs on the raw parsed
/// AST — see `collect_referenced_names` for why.
fn collect_term_names(term: &Term, refs: &mut References, bound: &mut Binders) {
  match term {
    Term::Forall { name, typ, body } => {
      collect_term_names(typ, refs, bound);
      bound.push(name.clone());
      collect_term_names(body, refs, bound);
      bound.pop();
    }
    Term::Pi {
      arg_name, arg, ret, ..
    } => {
      collect_term_names(arg, refs, bound);
      bound.extend(arg_name.clone());
      collect_term_names(ret, refs, bound);
      if arg_name.is_some() {
        bound.pop();
      }
    }
    Term::Var { name } => {
      // Bare `Id`/`Np` refs record their name path; a post-elaboration
      // `Qn` ref (a bare name type-checking resolved to its defining
      // module) records the qualified flat path — its last segment is
      // what `referenced_contains_name` matches on either way, but
      // keeping the full path also covers the exact-qualified check.
      if let Some(p) = name.to_name_path() {
        if !is_bound(bound, &p) {
          refs.add_bare(p);
        }
      } else if let Some(q) = name.to_qualified() {
        // A `module::name` reference spells its module outright, so no
        // binder can shadow it.
        refs.add_qualified(q.module.clone(), q.name.clone());
      }
    }
    Term::Lam { param, body } => {
      collect_par_names(param, refs, bound);
      match param {
        Par::P(p) => {
          bound.push(p.name.clone());
          collect_term_names(body, refs, bound);
          bound.pop();
        }
        // An implicit parameter (`(' : T)`) is anonymous — nothing to bind.
        Par::I { .. } => collect_term_names(body, refs, bound),
      }
    }
    Term::App { fun, arg } => {
      collect_term_names(fun, refs, bound);
      collect_term_names(arg, refs, bound);
    }
    Term::Ann { term, typ } => {
      collect_term_names(term, refs, bound);
      collect_term_names(typ, refs, bound);
    }
    Term::Lit { value } => collect_literal_names(value, refs, bound),
    Term::Ntv { native } => {
      for arg in native.args() {
        if let Some(t) = arg {
          collect_term_names(t, refs, bound);
        }
      }
    }
    Term::Con(c) => {
      refs.add_bare(c.typ_name.clone());
      for arg in &c.args {
        if let Some(t) = arg {
          collect_term_names(t, refs, bound);
        }
      }
    }
    Term::Ctx { term, .. } => collect_term_names(term, refs, bound),
    Term::Sort { .. } | Term::Hole => {}
    Term::Quote { term } => collect_term_names(term, refs, bound),
  }
}

/// Every TERM-position macro name (`name!`) appearing in `term`, at any
/// depth. A macro call is a `Term::Var` whose `NameRef` is `Macro`, so the
/// var itself is the evidence unused-import analysis needs; over-inclusion
/// (a name that turns out not to be load-bearing) is the safe direction.
fn collect_term_macro_names(term: &Term, names: &mut Set<NamePath>) {
  fn par(param: &Par, names: &mut Set<NamePath>) {
    match param {
      Par::P(p) => {
        collect_term_macro_names(&p.typ, names);
        if let Some(default) = &p.default {
          collect_term_macro_names(default, names);
        }
      }
      Par::I { typ, .. } => collect_term_macro_names(typ, names),
    }
  }
  fn literal(value: &Literal, names: &mut Set<NamePath>) {
    match value {
      Literal::If { value, then, els } => {
        collect_term_macro_names(value, names);
        collect_term_macro_names(then, names);
        collect_term_macro_names(els, names);
      }
      Literal::Match { value, cases } => {
        collect_term_macro_names(value, names);
        for case in cases {
          collect_term_macro_names(&case.value, names);
        }
      }
      Literal::StructLit { fields, type_name } => {
        for value in fields.values() {
          collect_term_macro_names(value, names);
        }
        if let Some(type_name) = type_name {
          collect_term_macro_names(type_name, names);
        }
      }
      Literal::StructUpdate { base, fields } => {
        collect_term_macro_names(base, names);
        for value in fields.values() {
          collect_term_macro_names(value, names);
        }
      }
      Literal::Term(inner) => collect_term_macro_names(inner, names),
      Literal::Str { .. }
      | Literal::Char { .. }
      | Literal::Num { .. }
      | Literal::Float { .. }
      | Literal::Foreign(_) => {}
    }
  }
  match term {
    Term::Var { name } => {
      if let NameRef::Macro(id) = name {
        names.insert(NamePath::single(id.clone()));
      }
    }
    Term::Forall { typ, body, .. } => {
      collect_term_macro_names(typ, names);
      collect_term_macro_names(body, names);
    }
    Term::Pi { arg, ret, .. } => {
      collect_term_macro_names(arg, names);
      collect_term_macro_names(ret, names);
    }
    Term::Lam { param, body } => {
      par(param, names);
      collect_term_macro_names(body, names);
    }
    Term::App { fun, arg } => {
      collect_term_macro_names(fun, names);
      collect_term_macro_names(arg, names);
    }
    Term::Ann { term, typ } => {
      collect_term_macro_names(term, names);
      collect_term_macro_names(typ, names);
    }
    Term::Lit { value } => literal(value, names),
    Term::Ntv { native } => {
      for arg in native.args() {
        if let Some(t) = arg {
          collect_term_macro_names(t, names);
        }
      }
    }
    Term::Con(c) => {
      for arg in &c.args {
        if let Some(t) = arg {
          collect_term_macro_names(t, names);
        }
      }
    }
    Term::Ctx { term, .. } => collect_term_macro_names(term, names),
    Term::Sort { .. } | Term::Hole => {}
    Term::Quote { term } => collect_term_macro_names(term, names),
  }
}

/// Every term-position macro name in one declaration's embedded terms.
/// Used alongside `collect_macro_call_names` so a `use`d term macro
/// (`use init::format {fmt}` + `fmt! "..."`) is not reported unused.
fn collect_decl_macro_names(decl: &Decl, names: &mut Set<NamePath>) {
  fn def(def: &Def, names: &mut Set<NamePath>) {
    collect_term_macro_names(&def.term, names);
    collect_term_macro_names(&def.typ, names);
  }
  match decl {
    Decl::Def(d) | Decl::DefMacro(d) => def(d, names),
    Decl::WithBody { decls, .. } => {
      for d in decls {
        collect_decl_macro_names(d, names);
      }
    }
    Decl::Type(ind) => {
      collect_term_macro_names(ind.typ(), names);
      for param in ind.params() {
        collect_term_macro_names(&param.typ, names);
        if let Some(default) = &param.default {
          collect_term_macro_names(default, names);
        }
      }
      for cons in ind.constructors() {
        collect_term_macro_names(cons.typ(), names);
        for param in cons.params() {
          collect_term_macro_names(&param.typ, names);
          if let Some(default) = &param.default {
            collect_term_macro_names(default, names);
          }
        }
      }
    }
    Decl::Ins(ins) => {
      for arg in &ins.args {
        collect_term_macro_names(arg, names);
      }
      for d in ins.impls_map.values() {
        def(d, names);
      }
    }
    Decl::MacroCall { args, .. } => {
      for arg in args {
        collect_term_macro_names(arg, names);
      }
    }
    Decl::ScopedOpen { decl, .. } => collect_decl_macro_names(decl, names),
    Decl::DeclGen(gd) => {
      for d in &gd.decls {
        collect_decl_macro_names(d, names);
      }
    }
    Decl::Generated(inner) => {
      for d in inner {
        collect_decl_macro_names(d, names);
      }
    }
    Decl::Use(_) | Decl::Open(_) | Decl::Infix(_) | Decl::MoteAttr { .. } => {}
  }
}

/// Collect the macro names a module *invokes* — `derive_lens! Point`-style
/// `Decl::MacroCall`s and `#[derive BEq]` attribute dispatch (mapped to
/// its registered `defmacro` via the `#[derive_handler ...]` registry,
/// which spans these decls plus the already-loaded modules) — from
/// **pre-expansion** decls. `collect_referenced_names` can't see these any
/// other way: macro calls are expanded away before the `Module` is stored,
/// and `#[derive]` attribute args aren't ordinary `Term::Var`s. Run this on
/// the parsed decls in `load_module_from_text_typed` (before
/// `type_check_module_decls_new` expands them) and store the result on the
/// `Module` via `set_macro_call_names`. Errors from
/// `derive_attribute_targets` (malformed `#[derive]` args) are ignored
/// here — they'll be reported as real errors during expansion; this pass
/// only needs the well-formed names for unused-import analysis.
pub fn collect_macro_call_names(
  decls: &[SourceContext<Decl>],
  loaded: &LoadedModules,
) -> Set<NamePath> {
  let handler_names = crate::eval::macro_expand::derive_handler_macro_names(decls, loaded);
  let mut names = Set::default();
  for ctx in decls {
    match ctx.value() {
      Decl::MacroCall { name, .. } => {
        names.insert(NamePath::single(name.clone()));
      }
      Decl::Type(ind) => {
        if let Ok(targets) = crate::eval::macro_expand::derive_attribute_targets(ind) {
          for target in targets {
            if let Some(macro_name) = handler_names.get(&target) {
              names.insert(NamePath::single(macro_name.clone()));
            }
          }
        }
      }
      _ => {}
    }
    // TERM-position calls (`fmt! "..."`) are not `Decl::MacroCall`s and
    // are gone by the time the post-expansion module is walked, so this
    // pre-expansion pass is the only place unused-import analysis can see
    // them.
    collect_decl_macro_names(ctx.value(), &mut names);
  }
  names
}

/// Collect every name referenced anywhere in a module's own declarations —
/// as a free variable (`Term::Var`), a match-pattern constructor
/// (`MatchCase::name`), a type-constraint class, or an infix target.
///
/// Intended to run on the raw parsed AST, before lowering/de-Bruijn-
/// indexing (the same timing as `bare_use_warnings`) — a conservative
/// approximation where a local binding that shadows an imported name
/// makes that import look "used" even where every real reference is
/// shadowed. This can only cause false negatives (misses some genuinely-
/// dead imports), never false positives — the correct bias for both
/// `unused_use_name_warnings` (a spurious warning is worse than a missed
/// one) and the `organize-imports` codemod's minimal-set computation (a
/// superset is safe; a subset that omits an actually-used name would break
/// compilation).
///
/// IMPORTANT: in the real pipeline (`check_one_source`,
/// `organize_imports_for_files`), the `Module` this actually runs on has
/// already been through `load_module_from_text_typed` — i.e. it's the
/// POST-elaboration term tree, not the pristine parse. Elaboration
/// resolves a bare reference like `println` to its *declaring* def's own
/// full name (`IO.println`, since that's how `io.mo` itself wrote it) —
/// which is not necessarily `<use-target-module>.<name>`. Callers matching
/// against this set MUST therefore check by an entry's LAST segment (see
/// `referenced_contains_name`), not just the bare name or
/// `<module>.<name>` qualification, or they'll wrongly conclude an
/// actually-used name is unreferenced. A fully scope-aware, pre-
/// elaboration-only version is future work — deliberately not done here.
pub fn collect_referenced_names(module: &Module) -> Set<NamePath> {
  let mut names = module.macro_call_names().clone();
  names.extend(collect_module_references(module).flatten());
  names
}

/// [`collect_referenced_names`] without the flattening: the same walk, with
/// the axis preserved. The completeness check needs the split; every other
/// caller wants the union.
fn collect_module_references(module: &Module) -> References {
  let mut refs = References::default();
  let mut bound: Binders = Vec::new();
  for ctx in module.defs() {
    let def = ctx.value();
    collect_term_names(&def.term, &mut refs, &mut bound);
    collect_term_names(&def.typ, &mut refs, &mut bound);
    for tc in &def.type_constraints {
      refs.add_bare(tc.class().clone());
    }
  }
  for ctx in module.get_macro_defs() {
    let def = ctx.value();
    collect_term_names(&def.term, &mut refs, &mut bound);
    collect_term_names(&def.typ, &mut refs, &mut bound);
  }
  for ind in module.inductives() {
    collect_term_names(ind.typ(), &mut refs, &mut bound);
    for tc in &ind.constraints {
      refs.add_bare(tc.class().clone());
    }
    for cons in ind.constructors() {
      collect_term_names(cons.typ(), &mut refs, &mut bound);
      for p in cons.params() {
        collect_param_names(p, &mut refs, &mut bound);
      }
    }
    for default in ind.defaults.values() {
      collect_term_names(default, &mut refs, &mut bound);
    }
    for tcs in ind.method_constraints.values() {
      for tc in tcs {
        refs.add_bare(tc.class().clone());
      }
    }
  }
  for ctx in module.instances() {
    let inst = ctx.value();
    refs.add_bare(inst.class_name.clone());
    for tc in &inst.constraints {
      refs.add_bare(tc.class().clone());
    }
    for arg in &inst.args {
      collect_term_names(arg, &mut refs, &mut bound);
    }
    for def in inst.impls_map.values() {
      collect_term_names(&def.term, &mut refs, &mut bound);
      collect_term_names(&def.typ, &mut refs, &mut bound);
      for tc in &def.type_constraints {
        refs.add_bare(tc.class().clone());
      }
    }
  }
  for ctx in module.infix() {
    refs.add_bare(ctx.value().name().clone());
  }
  refs
}

/// Split a brace item back into the segments it spells: a `use` list item
/// is recorded as ONE `Identifier` whose text still carries its dots
/// (`List.length` — see `use_item_name` in `core/src/parser.rs`), so any
/// comparison against a `NamePath` has to re-split it first.
fn spelling_segments(name: &Identifier) -> Vec<Identifier> {
  name.as_str().split('.').map(Identifier::from).collect()
}

/// Whether `referenced` (from `collect_referenced_names`) shows evidence
/// that `name` was used, allowing for post-elaboration qualification: a
/// bare match, a qualified match under `context_path` (e.g. `<use-target>.
/// <name>`), OR — the case elaboration actually produces, see
/// `collect_referenced_names`'s doc comment — any entry whose LAST
/// segment is `name`, regardless of its prefix (`IO.println` still counts
/// as evidence `println` was used, even though `IO` isn't `context_path`
/// at all). That last check is deliberately broad: a coincidental same-
/// name def from a genuinely unrelated module would also pass it, but
/// that only ever causes a *safe* over-inclusion (a name listed in a
/// `use`/`open` brace list that turns out not to be strictly needed —
/// harmless), never the unsafe direction (omitting a name that's
/// genuinely needed, which would break compilation).
///
/// A DOTTED item (`List.length`) is the exception to that looseness: it
/// names exactly one declaration, so it matches on its whole rendered
/// spelling instead of on a last segment (which would make it
/// indistinguishable from `length` — the very confusion the spelled-name
/// rule exists to remove).
pub fn referenced_contains_name(
  referenced: &Set<NamePath>,
  context_path: &ModulePath,
  name: &Identifier,
) -> bool {
  let segments = spelling_segments(name);
  let bare = NamePath::new(segments.clone());
  let qualified = NamePath::from(context_path.clone()).append(segments);
  if referenced.contains(&bare) || referenced.contains(&qualified) {
    return true;
  }
  if name.as_str().contains('.') {
    return referenced.iter().any(|p| p.to_string() == name.as_str());
  }
  referenced.iter().any(|p| p.last() == name)
}

/// Unused names in `use`-filter selections: for every non-`pub`
/// `UseFilter::Items` filter, flags any `UseItem::Name`/`Rename` entry never
/// referenced in
/// `referenced` (checked both bare and fully-qualified) — see
/// `collect_referenced_names` for how `referenced` is built and its
/// conservative-approximation tradeoff. `UseFilter::Bare` (no explicit
/// list) has nothing to flag. Glob items and bare sub-module names are not
/// themselves checked (there's no single name to be "unused"); names
/// nested inside a `SubModule`/`SubModuleRename` filter are checked via the
/// same recursive flattening `UseItem::flatten` does.
pub fn unused_use_name_warnings(
  uses: &[SourceContext<Use>],
  referenced: &Set<NamePath>,
  path: Option<&std::path::PathBuf>,
) -> Vec<Diagnostic> {
  uses
    .iter()
    .flat_map(|ctx| {
      let u = ctx.value();
      // A `pub use` is a re-export: naming something IS the point, and the
      // importers that consume it are in other files this pass cannot see.
      // Flagging one as unused would be wrong on its face, and acting on the
      // suggestion would delete the re-export -- exactly what a mote's
      // `lib.mo` hub is made of.
      if u.public {
        return Vec::new();
      }
      let UseFilter::Items(items) = &u.filter else {
        return Vec::new();
      };
      let mut flat: Map<ModulePath, Selection> = Map::new();
      for item in items {
        for (k, v) in item.flatten(&u.module_path) {
          merge_selection(&mut flat, k, v);
        }
      }
      flat
        .into_iter()
        .filter_map(|(module_path, selection)| {
          // The BARE axis is what an "unused import" is about: a name only
          // reachable qualified was never expected to be spelled bare.
          let AllowedNames::Only(names) = selection.bare else {
            return None;
          };
          // Only a single-name entry (the common case for a leaf import)
          // can be pinpointed as "this specific name is unused" — report
          // the whole `use` line's location since `UseItem` doesn't carry
          // its own per-item span.
          let unused: Vec<&Identifier> = names
            .iter()
            .filter(|name| !referenced_contains_name(referenced, &module_path, name))
            .collect();
          if unused.is_empty() {
            return None;
          }
          let names_str = unused
            .iter()
            .map(|n| n.as_str())
            .collect::<Vec<_>>()
            .join(", ");
          Some(Diagnostic {
            severity: Severity::Warning,
            message: format!("unused import `{names_str}` from `{module_path}`"),
            location: Some(u.source_location.clone()),
            path: path.cloned(),
            suggestions: vec![Suggestion {
              message: format!("remove `{names_str}` from `use {}`", u.module_path),
            }],
            ..Default::default()
          })
        })
        .collect::<Vec<_>>()
    })
    .collect()
}

/// Whole-*program* "unused def" warning: a `def` that's `Priv`/
/// `PackagePrivate` (not `Pub` — a `pub` def may be consumed by another
/// mote entirely, invisible to this checker), not `#[test]`-attributed
/// (called by the test harness, never referenced by name from any def
/// body), and not named `main` (the entry point, never self-referential),
/// whose own `ModulePath` never shows up as a reference anywhere across
/// EVERY module currently loaded. Unlike `module_warnings`/
/// `collect_referenced_names` (deliberately per-file, since an unused
/// *import* is a property of the one file that wrote it), this genuinely
/// needs the whole corpus: a def used only by a sibling module would be a
/// false "unused" positive if checked one file at a time.
///
/// Matching deliberately does NOT reuse `referenced_contains_name`'s own
/// third, broadest fallback (any referenced path anywhere ending in this
/// identifier) — that one is calibrated for ONE file's typically-small
/// reference set (checking one specific already-known imported name), and
/// applying the same "matches literally anywhere in the whole loaded
/// program" rule across a large multi-hundred-file corpus made it match
/// almost every def by coincidence (confirmed empirically: it suppressed
/// every real warning in this project's own ~100-file corpus). Only two
/// checks survive here: the def's own exact qualified path (a reference
/// written/resolved fully-qualified), and its bare last segment as a
/// single-segment path (a reference resolved to just the local name,
/// e.g. after `open`) — the same two precise forms
/// `referenced_contains_name` itself checks before falling back to its
/// broad third rule.
/// Returns each warning paired with the `ModulePath` of the module it
/// belongs to — `SourceRange`/`Diagnostic::path` is never populated at
/// parse time in this codebase (the file path is threaded explicitly by
/// callers instead, e.g. `module_warnings`'s own `path` parameter), so a
/// caller that wants a real `PathBuf` on each `Diagnostic` (`check_files`
/// does, to fold these into its own per-file `FileCheckResult`s) needs
/// its own `ModulePath -> PathBuf` mapping to attach one — `Module::path`
/// is what identifies WHICH loaded module each returned warning came
/// from.
pub fn unused_def_warnings(loaded: &LoadedModules) -> Vec<(ModulePath, Diagnostic)> {
  let all_modules = loaded.modules();
  let mut referenced: Set<NamePath> = Set::default();
  for module in &all_modules {
    referenced.extend(collect_referenced_names(module));
  }
  let main_name = id("main");
  all_modules
    .iter()
    .flat_map(|module| {
      module
        .defs()
        .into_iter()
        .filter_map(|ctx| {
          let def = ctx.value();
          // Synthesized typeclass-instance dictionary def (`instance()`,
          // `core/src/term.rs`'s `instance-{class}-{args}` naming
          // convention) — confirmed a real, non-hypothetical false-positive
          // source: an instance is found and applied by the type system's
          // own dictionary-resolution machinery (matching on TYPE, at
          // typecheck/eval time), never through a named `Term::Var`
          // reference a programmer wrote, so `collect_referenced_names`
          // structurally can never see it as "used" even when it's the
          // sole implementation backing every `==`/`show`/etc. call on
          // that type — exempted the same way `main` is (a root the
          // ordinary reachability model doesn't apply to).
          let is_instance_dict = def.name.last().as_str().starts_with("instance-");
          if def.vis == Visibility::Pub
            || def.has_test_attr()
            || def.name.last() == &main_name
            || is_instance_dict
          {
            return None;
          }
          let bare = NamePath::single(def.name.last().clone());
          let used = referenced.contains(&def.name) || referenced.contains(&bare);
          if used {
            return None;
          }
          Some((
            module.path().clone(),
            Diagnostic {
              severity: Severity::Warning,
              message: format!("unused def `{}`", def.name),
              location: Some(ctx.loc.clone()),
              ..Default::default()
            },
          ))
        })
        .collect::<Vec<_>>()
    })
    .collect()
}

/// All non-fatal, style/deprecation-level warnings for a successfully
/// loaded module, combined: bare `use`, bare `open`, `#[extern]`
/// declarations the Rust host can't lower (`extern_attr_warnings`), and
/// unused `use`-filter names (`unused_use_name_warnings`). This is the single
/// entry point every warning-surfacing call site (`run`, the test runner,
/// `check_files`/`check_source`, the LSP) should call, so new warning
/// kinds only need wiring in once. Does NOT include `unused_def_warnings`
/// — that one is whole-*program*, not per-module, so it's called
/// separately, once per whole loaded corpus, not once per file — see its
/// own doc comment.
///
/// The cross-mote package-private rule is NOT a warning: it is enforced by
/// the loader's `use`-completeness gate (`check_use_completeness`), so a
/// violation fails the load before any warning is produced.
pub fn module_warnings(module: &Module, path: Option<&std::path::PathBuf>) -> Vec<Diagnostic> {
  let mut warnings = bare_use_warnings(module.get_uses(), path);
  warnings.extend(bare_open_warnings(module.get_opens(), path));
  warnings.extend(unused_use_name_warnings(
    module.get_uses(),
    &collect_referenced_names(module),
    path,
  ));
  warnings.extend(extern_attr_warnings(module, path));
  warnings
}

/// Recursively unwrap `Decl::ScopedOpen` wrappers, recording each one's
/// `Open` + inner declaration into `scoped_opens` and returning the
/// declarations with `ScopedOpen` replaced by their inner decl, so normal
/// decl-kind filtering (by `Decl::Def`, `Decl::Type`, etc.) still applies.
pub(crate) fn unwrap_scoped_opens(
  decls: Vec<SourceContext<Decl>>,
  scoped_opens: &mut Vec<(Open, SourceContext<Decl>)>,
) -> Vec<SourceContext<Decl>> {
  let mut out = Vec::new();
  for ctx in decls {
    match ctx.value {
      // A `with` block stores its inner declarations flat: their names are
      // already block-prefixed, and the block open is a resolution aid the
      // stored module does not need (its own `scope_of_decls`/checker see
      // the raw parsed tree instead).
      Decl::WithBody { decls, .. } => {
        for d in decls {
          out.push(unwrap_scoped_open(SourceContext::no_ctx(d), scoped_opens));
        }
      }
      _ => out.push(unwrap_scoped_open(ctx, scoped_opens)),
    }
  }
  out
}

fn unwrap_scoped_open(
  ctx: SourceContext<Decl>,
  scoped_opens: &mut Vec<(Open, SourceContext<Decl>)>,
) -> SourceContext<Decl> {
  match ctx.value {
    Decl::ScopedOpen {
      path,
      filter,
      attributes,
      decl,
    } => {
      let open = Open {
        source_location: ctx.loc.clone(),
        path,
        filter,
        attributes,
      };
      let inner_ctx = SourceContext {
        loc: ctx.loc,
        doc: ctx.doc,
        value: *decl,
      };
      let inner_ctx = unwrap_scoped_open(inner_ctx, scoped_opens);
      scoped_opens.push((open, inner_ctx.clone()));
      inner_ctx
    }
    other => SourceContext {
      loc: ctx.loc,
      doc: ctx.doc,
      value: other,
    },
  }
}

impl Module {
  pub fn defs(&self) -> Vec<&SourceContext<Def>> {
    self.defs.values().collect()
  }
  pub fn get_macro_defs(&self) -> Vec<&SourceContext<Def>> {
    self.macro_defs.values().collect()
  }
  pub fn macro_defs_map(&self) -> &Map<NamePath, SourceContext<Def>> {
    &self.macro_defs
  }
  pub fn decl_gens_map(&self) -> &Map<NamePath, SourceContext<DeclGenDef>> {
    &self.decl_gens
  }
  /// Convert module back to Decls again
  pub fn to_decls(self) -> Vec<SourceContext<Decl>> {
    let inductives = self
      .inductives
      .values()
      .map(|ctx| ctx.clone().map(Decl::Type));
    let instances = self.instances.iter().map(|ctx| ctx.clone().map(Decl::Ins));
    let infix = self
      .infix
      .values()
      .map(|ctx| ctx.with(Decl::Infix(ctx.value().clone())));
    let uses = self.uses.into_iter().map(|ctx| ctx.map(Decl::Use));
    let opens = self.opens.into_iter().map(|ctx| ctx.map(Decl::Open));
    let decl_gens = Arc::unwrap_or_clone(self.decl_gens)
      .into_values()
      .map(|ctx| ctx.map(Decl::DeclGen));
    self
      .defs
      .values()
      .map(|ctx| ctx.clone().map(Decl::Def))
      .chain(
        self
          .macro_defs
          .values()
          .map(|ctx| ctx.clone().map(Decl::DefMacro)),
      )
      .chain(decl_gens)
      .chain(uses)
      .chain(opens)
      .chain(inductives)
      .chain(instances)
      .chain(infix)
      .collect()
  }
  pub fn infix(&self) -> Vec<&SourceContext<Infix>> {
    self.infix.values().collect()
  }
  pub fn classes(&self) -> Vec<&Inductive> {
    self
      .inductives
      .values()
      .map(|ctx| ctx.value())
      .filter(|i| i.variant == InductiveVariant::Class)
      .collect()
  }
  pub fn inductives(&self) -> Vec<&Inductive> {
    self.inductives.values().map(|ctx| ctx.value()).collect()
  }
  pub fn path(&self) -> &ModulePath {
    &self.path
  }
  pub fn get_def(&self, name: &NamePath) -> Option<&SourceContext<Def>> {
    self.defs.get(name)
  }

  pub fn get_infix(&self, op: &Operator) -> Option<&Infix> {
    self.infix.get(op).map(|ctx| ctx.value())
  }
  /// The same checked module re-labelled under a different module path. One
  /// file can be named two ways -- a corpus check discovers it by the path
  /// it was swept under, a `use` names it mote-qualified -- and its checked
  /// body is identical either way, so a caller that has already checked the
  /// file can reuse that work instead of type-checking it again. Cheap: the
  /// body's maps are `Arc`-shared, only `path` changes.
  pub fn with_path(mut self, path: ModulePath) -> Self {
    self.path = path;
    self
  }
  pub fn get_uses(&self) -> &Vec<SourceContext<Use>> {
    &self.uses
  }
  pub fn get_opens(&self) -> &Vec<SourceContext<Open>> {
    &self.opens
  }
  pub fn get_pub_uses(&self) -> Vec<&Use> {
    self
      .uses
      .iter()
      .filter_map(|ctx| {
        if ctx.value().public {
          Some(ctx.value())
        } else {
          None
        }
      })
      .collect()
  }

  pub fn add_decl(&mut self, decl: Decl) {
    match decl {
      Decl::ScopedOpen {
        path,
        filter,
        attributes,
        decl,
      } => {
        let open = Open {
          source_location: Default::default(),
          path,
          filter,
          attributes,
        };
        self
          .scoped_opens
          .push((open, SourceContext::no_ctx((*decl).clone())));
        self.add_decl(*decl);
      }
      Decl::Use(u) => self.uses.push(SourceContext::no_ctx(u)),
      Decl::Open(o) => self.opens.push(SourceContext::no_ctx(o)),
      Decl::Infix(inf) => {
        Arc::make_mut(&mut self.infix).insert(inf.operator.clone(), SourceContext::no_ctx(inf));
      }
      Decl::Def(def) => {
        Arc::make_mut(&mut self.defs).insert(def.name.clone(), SourceContext::no_ctx(def));
      }
      Decl::DefMacro(def) => {
        Arc::make_mut(&mut self.macro_defs).insert(def.name.clone(), SourceContext::no_ctx(def));
      }
      Decl::DeclGen(gd) => {
        Arc::make_mut(&mut self.decl_gens).insert(gd.name.clone(), SourceContext::no_ctx(gd));
      }
      Decl::MacroCall { .. } => {
        panic!("MacroCall should be expanded before add_decl");
      }
      Decl::Generated(inner) => {
        for d in inner {
          self.add_decl(d);
        }
      }
      Decl::WithBody { decls, .. } => {
        for d in decls {
          self.add_decl(d);
        }
      }
      // A file-level `#![mote { ... }]` registers nothing: it is metadata
      // about the FILE (which mote it belongs to, what it depends on),
      // consumed by `Manifest`-resolution rather than by the module's own
      // scope. Reaching here is normal, not an error — unlike
      // `Decl::MacroCall`, which panics because expansion should have
      // consumed it.
      Decl::MoteAttr { .. } => {}
      Decl::Type(ind) => {
        Arc::make_mut(&mut self.inductives).insert(ind.name.clone(), SourceContext::no_ctx(ind));
      }
      Decl::Ins(_ins) => {
        todo!()
        // if let Some(map) = self.instances.get_mut(&ins.class_name) {
        //   let key = ins.to_instance_key(self);
        //   map.insert(, ins);
        // } else {
        //   let class_name = ins.class_name.clone();
        //   let map = Map::from([(ins.to_instance_key(), ins)]);
        //   self.instances.insert(class_name, map);
        // }
      }
    }
  }

  fn get_def_refs<'a>(&'a self, opens: &Vec<&'a Open>, test_mode: bool) -> Vec<DefRef<'a>> {
    let instance_defs: Vec<DefRef> = self
      .instances
      .iter()
      .flat_map(|instance| {
        instance.impls_map.iter().map(|(name, imp)| {
          let name = instance.name.clone().extend(NamePath::single(name.clone()));

          DefRef {
            module: &self.path,
            loc: &instance.loc,
            name: name.clone(),
            full_path: name,
            typ: &imp.typ,
            term: &imp.term,
            vis: instance.vis,
          }
        })
      })
      .collect();
    let ind_defs: Vec<DefRef> = self
      .inductives
      .iter()
      .flat_map(|(_, ctx)| {
        let ind = ctx.value();
        if ind.variant == InductiveVariant::Class {
          vec![DefRef {
            name: ind.name.clone(),
            full_path: ind.name.clone(),
            typ: &ind.typ,
            term: &ind.term,
            module: &self.path,
            loc: &ctx.loc,
            vis: ind.vis,
          }]
        } else {
          ind
            .constructors
            .iter()
            .flat_map(|cons| {
              let name = &cons.name;

              let names = name.open(opens);
              names
                .iter()
                .map(|name| DefRef {
                  name: name.clone(),
                  full_path: cons.name.clone(),
                  typ: &cons.typ,
                  term: &cons.term,
                  module: &self.path,
                  loc: &ctx.loc,
                  vis: ind.vis,
                })
                .chain([DefRef {
                  name: name.clone(),
                  full_path: name.clone(),
                  typ: &cons.typ,
                  term: &cons.term,
                  module: &self.path,
                  loc: &ctx.loc,
                  vis: ind.vis,
                }])
                .collect::<Vec<DefRef>>()
            })
            .chain([DefRef {
              name: ind.name.clone(),
              full_path: ind.name.clone(),
              typ: &ind.typ,
              term: &ind.term,
              module: &self.path,
              loc: &ctx.loc,
              vis: ind.vis,
            }])
            .collect()
        }
      })
      .collect();
    self
      .defs
      .iter()
      .filter(|(_, def)| test_mode || !def.value().has_test_attr())
      .flat_map(|(name, def)| {
        let full_name = name.clone();
        let names = name.open(opens);
        names
          .iter()
          .map(|name| DefRef {
            name: name.clone(),
            full_path: full_name.clone(),
            typ: &def.typ,
            term: &def.term,
            module: &self.path,
            loc: &def.loc,
            vis: def.vis,
          })
          .chain([DefRef {
            name: name.clone(),
            full_path: full_name.clone(),
            typ: &def.typ,
            term: &def.term,
            module: &self.path,
            loc: &def.loc,
            vis: def.vis,
          }])
          .collect::<Vec<DefRef>>()
      })
      .chain(instance_defs)
      .chain(ind_defs)
      .collect()
  }

  fn get_class_def_refs(&'_ self, opens: &Vec<&Open>) -> Vec<ClassDefRef<'_>> {
    self
      .classes()
      .iter()
      .flat_map(|class| {
        let cons = class
          .constructors
          .first()
          .expect("At least one constructor of class");
        cons
          .params
          .iter()
          .flat_map(|class_def| {
            let def_name = class
              .name
              .extend_borrowed(&NamePath::single(class_def.name.clone()));
            let names = def_name.open(opens);
            names
              .into_iter()
              .map(|path| class_def_ref(path, &class_def.name, &class_def.typ, class))
              .chain([class_def_ref(
                def_name,
                &class_def.name,
                &class_def.typ,
                class,
              )])
              .collect::<Vec<ClassDefRef>>()
          })
          .collect::<Vec<ClassDefRef>>()
      })
      .collect()
  }

  pub fn instances(&self) -> &Vec<SourceContext<Instance>> {
    &self.instances
  }

  /// Macro names this module invokes via `derive!` calls / `#[derive]`
  /// attributes (captured pre-expansion — see the `macro_call_names` field
  /// doc). Used by `collect_referenced_names` so required derive imports
  /// aren't flagged as unused.
  pub fn macro_call_names(&self) -> &Set<NamePath> {
    &self.macro_call_names
  }

  pub(crate) fn set_macro_call_names(&mut self, names: Set<NamePath>) {
    self.macro_call_names = names;
  }
}

pub fn extract_constructors(
  d: &SourceContext<Decl>,
) -> Vec<(NamePath, SourceContext<InductConstructor>)> {
  match &d.value {
    Decl::Type(Inductive {
      constructors,
      variant: InductiveVariant::Generic,
      ..
    }) => constructors
      .iter()
      .flat_map(|c| {
        let cons_name = c.name().clone();
        let path_cons = d.with(c.clone());
        vec![(cons_name, path_cons)]
      })
      .collect(),
    _ => vec![],
  }
}

/// Merge fold
pub fn merge_push<K, V>(mut map: Map<K, Vec<V>>, (key, value): (K, V)) -> Map<K, Vec<V>>
where
  K: Display + Eq + Ord + Hash + Clone,
{
  if let Some(v) = map.get_mut(&key) {
    v.push(value);
  } else {
    map.insert(key, vec![value]);
  }
  map
}

pub fn merge_detect<K, V>(mut map: Map<K, V>, (k, v): (K, V)) -> Result<Map<K, V>, String>
where
  K: Display + Eq + Ord + Hash + Clone,
{
  let r = map.insert(k.clone(), v);
  match r {
    None => Ok(map),
    Some(_) => Err(format!("duplicate definition in module: {}", k)),
  }
}
fn merge_dup_detect<K, V>(map: Map<K, V>, (k, v): (K, V)) -> Map<K, V>
where
  K: Display + Eq + Ord + Hash + Clone,
{
  match merge_detect(map, (k, v)) {
    Ok(m) => m,
    Err(e) => panic!("{e}"),
  }
}

pub fn names_of_decls(decls: &[SourceContext<Decl>]) -> HashSet<NamePath> {
  fn add(decl: &Decl, out: &mut HashSet<NamePath>) {
    match decl {
      Decl::WithBody { decls, .. } | Decl::Generated(decls) => {
        for d in decls {
          add(d, out);
        }
      }
      _ => {
        out.insert(decl.to_ref().into_owned());
      }
    }
  }
  let mut out = HashSet::new();
  for ctx in decls {
    add(ctx.value(), &mut out);
  }
  out
}

/// Create a new module
pub fn module(path: ModulePath, parsed: ParsedModule) -> Module {
  let mut scoped_opens: Vec<(Open, SourceContext<Decl>)> = Vec::new();
  let decls = unwrap_scoped_opens(parsed.decls, &mut scoped_opens);
  let defs = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::Def(def) => Some((def.name.clone(), ctx.with(def.clone()))),
      _ => None,
    })
    .fold(Map::new(), merge_dup_detect);
  let macro_defs = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::DefMacro(def) => Some((def.name.clone(), ctx.with(def.clone()))),
      _ => None,
    })
    .fold(Map::new(), merge_dup_detect);
  let decl_gens = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::DeclGen(gd) => Some((gd.name.clone(), ctx.with(gd.clone()))),
      _ => None,
    })
    .fold(Map::new(), merge_dup_detect);
  let inductives = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::Type(induct) => {
        let name = induct.name.clone();
        Some((name, ctx.with(induct.clone())))
      }
      _ => None,
    })
    .fold(Map::new(), merge_dup_detect);
  let uses = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::Use(u) => Some(ctx.with(u.clone())),
      _ => None,
    })
    .collect();
  let opens = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::Open(u) => Some(ctx.with(u.clone())),
      _ => None,
    })
    .collect();
  let infix = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::Infix(
        infix @ Infix {
          operator,
          name: _,
          vis: _,
        },
      ) => Some((operator.clone(), ctx.with(infix.clone()))),
      _ => None,
    })
    .fold(Map::new(), merge_dup_detect);
  let instances = decls
    .iter()
    .filter_map(|ctx| match ctx.value() {
      Decl::Ins(instance) => Some(ctx.with(instance.clone())),
      _ => None,
    })
    .collect();

  Module {
    instances: Arc::new(instances),
    path,
    defs: Arc::new(defs),
    macro_defs: Arc::new(macro_defs),
    decl_gens: Arc::new(decl_gens),
    inductives: Arc::new(inductives),
    uses,
    opens,
    infix: Arc::new(infix),
    macro_call_names: Set::default(),
    doc: parsed.module_doc,
    scoped_opens,
  }
}
impl Display for Module {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    let path = self.path();
    let defs = self
      .defs()
      .iter()
      .enumerate()
      .map(|(i, ctx)| format!("\t{i}. {} : {}", ctx.value().name, ctx.typ))
      .collect::<Vec<String>>()
      .join("\n");
    let uses = self
      .get_uses()
      .iter()
      .map(|ctx| format!("{}", ctx.module_path))
      .collect::<Vec<String>>()
      .join(", ");
    let opens = self
      .get_opens()
      .iter()
      .map(|ctx| format!("{}", ctx.path))
      .collect::<Vec<String>>()
      .join(", ");
    let classes = self
      .classes()
      .iter()
      .map(|class| format!("{}", class.name))
      .collect::<Vec<String>>()
      .join(", ");
    let instances = self
      .instances()
      .iter()
      .map(|ins| format!("{}", ins.name))
      .collect::<Vec<String>>()
      .join(", ");
    write!(
      f,
      "{path} :> \n\tuses = {uses}\n\topens = {opens}\n\tdefs =\n{defs}\n\tclasses = {classes}\n\tinstances = {instances}"
    )
  }
}
impl<'a> Display for GlobalScope<'a> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    writeln!(f, "modules:")?;
    for m in self.modules() {
      writeln!(f, "{m}")?;
    }
    writeln!(
      f,
      "inductives: {}",
      self
        .inductives
        .keys()
        .map(|o| format!("{o}"))
        .collect::<Vec<String>>()
        .join(", ")
    )?;
    write!(
      f,
      "defs refs:\n{}\n",
      self
        .def_refs
        .iter()
        .enumerate()
        .map(|(i, (o, r))| format!("\t{i}. {o}: {}", r.typ))
        .collect::<Vec<String>>()
        .join("\n")
    )?;
    write!(
      f,
      "class defs:\n{}\n",
      self
        .class_defs
        .iter()
        .enumerate()
        .map(|(i, (o, r))| format!("\t{i}. {o}: {}", r.typ))
        .collect::<Vec<String>>()
        .join("\n")
    )?;
    write!(
      f,
      "infix:\n{}\n",
      self
        .infix()
        .iter()
        .enumerate()
        .map(|(i, (_, m))| format!("\t{i}. {m}"))
        .collect::<Vec<String>>()
        .join("\n")
    )
  }
}
impl<'a> Display for Scope<'a> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    writeln!(f, "global: {}", self.global())?;
    write!(
      f,
      "locals: {}",
      self
        .locals()
        .iter()
        .map(|(i, l)| format!("{i} : {}", l.typ()))
        .collect::<Vec<String>>()
        .join(", ")
    )
  }
}

/// Check if a name refers to an IndexedMonad class method (e.g., `IndexedMonad.bind`).
fn is_indexed_monad_method(name: &NamePath) -> bool {
  let prefix = NamePath::single(Identifier::new("IndexedMonad".to_string()));
  name.is_prefix(&prefix)
}

/// Convert an IndexedMonad method name to the corresponding Monad method name.
/// e.g., `IndexedMonad.bind` -> `Monad.bind`
fn to_monad_name(name: &NamePath) -> Option<NamePath> {
  let prefix = NamePath::single(Identifier::new("IndexedMonad".to_string()));
  let rest = name.remove_prefix(&prefix)?;
  Some(NamePath::single(Identifier::new("Monad".to_string())).extend(rest))
}
