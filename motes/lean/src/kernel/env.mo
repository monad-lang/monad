/// The environment: every declaration the kernel knows about.
///
/// A declaration is one of Lean's eight `ConstantInfo` shapes. The plan's
/// sketch named five (axiom, definition, theorem, opaque, quotient); the three
/// it omitted -- `inductInfo`, `ctorInfo`, `recInfo` -- are not optional.
/// Inductives, their constructors and their recursors are the overwhelming
/// majority of what a real `.olean` contains, and a kernel without them can
/// check nothing but `Nat`-free arithmetic.
///
/// ## Recursors, and why ι-reduction lives here
///
/// Lean's kernel compiles every inductive declaration into a recursor: `match`
/// never reaches the kernel, and neither does anything recursive. So the
/// kernel's OWN reduction rule for computation is ι -- "a recursor applied to a
/// constructor with enough arguments reduces to that constructor's minor
/// premise, applied to its fields" -- and `RecursorVal.rules` is what makes it
/// decidable. Each `RecursorRule` names its constructor, how many fields that
/// constructor contributes, and the right-hand side; `whnf` finds the matching
/// rule by name and instantiates its `rhs`.
///
/// `is_k` is the K-like-reduction flag. It matters for CONVERSION and not for
/// reduction: at `Prop`, two proofs of the same type are definitionally equal,
/// so a `Prop`-valued match can be decided by proof irrelevance. A recursor
/// with `is_k` set is one whose index arguments Lean proves irrelevant. The
/// kernel still checks it, because a recursor's typing rule does not depend on
/// the flag -- only conversion's short-cut does.
///
/// ## The environment is a list
///
/// The plan's Decision 2: "the environment is a list, not a hash map, for
/// simplicity of the correctness proof". A later hash map is a Phase-4
/// optimization behind the same `Environment.find` interface, so nothing above
/// this file changes when it lands.
///
/// Depends on `kernel::expr`, `kernel::name`, `kernel::level` and the prelude.
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {Expr}
use std::list {}

/// How eagerly a definition unfolds during δ-reduction.
///
/// Lean's `ReducibilityHints`: `opaque` does not unfold at all; `abbrev`
/// (Lean's `reducible`) unfolds whenever δ is considered; `regular` (Lean's
/// `regular`/`semireducible`) unfolds once the definition is applied to at
/// least `arity` arguments; `instance` (Lean's default) behaves like
/// `regular` with the declared arity. The kernel's `whnf` takes the hints as
/// given -- it never re-classifies a definition.
pub type ReducibilityHints {
    /// Never unfold (Lean's `opaque` / an `opaque` declaration).
    hints_opaque,
    /// Unfold at any application (Lean's `abbrev`, `@[reducible]`).
    hints_abbrev,
    /// Unfold once applied to at least `arity` arguments. `arity` is
    /// `some n` for the regular case and `none` for "always" -- Lean stores
    /// `Option Nat` here, and `none` means the definition is a plain
    /// non-recursive value, which unfolds immediately.
    hints_regular (arity : Option I64),
}

pub instance Copy ReducibilityHints {
    def copy (h : ReducibilityHints) : Pair ReducibilityHints ReducibilityHints := Pair.pair h h
}

/// One ι-reduction rule of a recursor.
///
/// `rhs` is a term over the recursor's own parameters, motives, minors and
/// this constructor's fields -- so instantiating it needs the caller to supply
/// all of those in the recursor's declaration order. Lean's kernel builds each
/// `rhs` at declaration time, and this kernel consumes them the same way.
pub struct RecursorRule {
    /// The constructor this rule is about.
    ctor : Name,
    /// How many fields the constructor contributes to `rhs` (Lean's
    /// `nfields`).
    nfields : I64,
    /// The right-hand side, in the recursor's parameter/motive/minor/field
    /// order.
    rhs : Expr,
}

pub instance Copy RecursorRule {
    def copy (r : RecursorRule) : Pair RecursorRule RecursorRule := Pair.pair r r
}

/// One constructor of an inductive type.
pub struct ConstructorVal {
    name : Name,
    /// Universe parameters (Lean's `ctorInfo.levelParams`).
    levels : List Name,
    /// The constructor's type, `Π`-abstracted over the inductive's parameters
    /// and this constructor's fields.
    ty : Expr,
    /// The inductive type this constructor belongs to.
    induct : Name,
    /// Position in the inductive's constructor list (Lean's `cidx`). ι's
    /// "which constructor is this" test uses the tag, and `cidx` is it.
    cidx : I64,
    /// How many of the constructor's `Π` binders are the INDUCTIVE's
    /// parameters (as opposed to this constructor's own fields).
    num_params : I64,
    /// How many own fields the constructor carries (`arity - numParams`).
    num_fields : I64,
}

pub instance Copy ConstructorVal {
    def copy (c : ConstructorVal) : Pair ConstructorVal ConstructorVal := Pair.pair c c
}

/// An inductive type's declaration.
pub struct InductiveVal {
    name : Name,
    /// The universe parameters this inductive is quantified over. Lean records
    /// them on `InductiveVal` exactly as on a definition, and OMITTING them is
    /// how a use site's `const Membership [u, v]` came to disagree with a
    /// declaration that appeared to take none.
    levels : List Name,
    /// The type former's type (`Nat : Type`, `List : Type -> Type`).
    ty : Expr,
    /// Every inductive in the mutual block this one belongs to, itself
    /// included.
    all : List Name,
    /// The constructors, in `cidx` order.
    ctors : List Name,
    /// How many `Π` binders are the inductive's parameters.
    num_params : I64,
    /// How many are its INDICES (`Vec : Nat -> Type -> Type` has one).
    num_indices : I64,
    /// Whether the type is recursive (a constructor takes it as an argument).
    is_rec : Bool,
    /// Whether it is reflexive (a constructor takes a function returning it)
    /// -- the `Acc`/`Eq` shape, which is what K-reduction needs.
    is_reflexive : Bool,
}

pub instance Copy InductiveVal {
    def copy (v : InductiveVal) : Pair InductiveVal InductiveVal := Pair.pair v v
}

/// A recursor's declaration.
pub struct RecursorVal {
    name : Name,
    /// Universe parameters (Lean's `recInfo.levelParams`).
    levels : List Name,
    /// The recursor's type: parameters, motives, minors, then the major
    /// premise.
    ty : Expr,
    /// The inductive types this recursor eliminates (the mutual block).
    all : List Name,
    num_params : I64,
    num_indices : I64,
    /// One motive per inductive in `all`.
    num_motives : I64,
    /// One minor premise per constructor, plus one per inductive for the
    /// `below`/`ih` arguments.
    num_minors : I64,
    /// The ι rules, one per constructor.
    rules : List RecursorRule,
    /// K-like reduction support: the scrutinee's indices are irrelevant, so a
    /// `Prop`-valued match is decidable by proof irrelevance.
    is_k : Bool,
}

pub instance Copy RecursorVal {
    def copy (v : RecursorVal) : Pair RecursorVal RecursorVal := Pair.pair v v
}

/// What kind of quotient a constant is (Lean's `QuotKind`). A quotient is
/// primitive: `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` are introduced by
/// ONE declaration (`quot`) and are the only builtins the kernel recognizes by
/// name.
pub type QuotKind {
    quot_type,
    quot_ctor,
    quot_lift,
    quot_ind,
}

pub instance Copy QuotKind {
    def copy (k : QuotKind) : Pair QuotKind QuotKind := Pair.pair k k
}

/// A declaration. Lean's `ConstantInfo` shapes, one-to-one, except that every
/// variant carries its level parameters and type in the same order so a caller
/// that only wants those does not need seven matches.
pub type ConstantInfo {
    /// An axiom: a type with no value. Unsound only if the exporter invents
    /// one, which is why `axiom` is reported separately from `theorem`.
    const_axiom (name : Name) (levels : List Name) (ty : Expr),
    /// A definition. `hints` decides how eager δ-reduction is.
    const_def (name : Name) (levels : List Name) (ty : Expr) (val : Expr) (hints : ReducibilityHints),
    /// A theorem: a definition whose value is erased. Treated exactly as a
    /// definition for typing, but its body is never unfolded for reduction
    /// (its statement is all that matters, and its proof is a proof).
    const_thm (name : Name) (levels : List Name) (ty : Expr) (val : Expr),
    /// An `opaque` definition: a value that δ never unfolds.
    const_opaque (name : Name) (levels : List Name) (ty : Expr) (val : Expr),
    /// One of the four quotient primitives.
    const_quot (name : Name) (levels : List Name) (ty : Expr) (kind : QuotKind),
    /// An inductive type.
    const_induct (val : InductiveVal),
    /// A constructor of an inductive type.
    const_ctor (val : ConstructorVal),
    /// A recursor for an inductive type.
    const_rec (val : RecursorVal),
}

pub instance Copy ConstantInfo {
    def copy (c : ConstantInfo) : Pair ConstantInfo ConstantInfo := Pair.pair c c
}

/// The environment: every declaration known, plus the quotients' initialized
/// flag.
///
/// `quot_initialized` is separate from `decls` because Lean's kernel tracks it
/// as a distinct bit: `Quot.lift`'s typing rule depends on the quotients being
/// up, and a declaration that arrives before `init_quot` is rejected rather
/// than silently accepted. Keeping it a flag makes that ordering explicit in
/// one place.
pub struct Environment {
    decls : List ConstantInfo,
    quot_initialized : Bool,
}

pub instance Copy Environment {
    def copy (e : Environment) : Pair Environment Environment := Pair.pair e e
}

// ─── Construction and lookup ─────────────────────────────────────────

pub def Environment.empty : Environment :=
    { decls := List.empty, quot_initialized := false }

/// Add a declaration. Lean's kernel REJECTS a duplicate name (a second
/// declaration with the same name is a "already declared" error, not a
/// replacement), which is what makes the environment's history append-only.
/// This returns `Option`: `none` means the name was already taken.
pub def Environment.add (env : Environment) (d : ConstantInfo) : Option Environment :=
    let nm : Name := ConstantInfo.name_of d in
    match Environment.find env nm {
        Option.some _ => Option.none,
        Option.none => Option.some (Environment.add_unchecked env d),
    }

/// Add a declaration without the duplicate check -- for the one caller that
/// has already done it (`Environment.add`) and for tests that build a fixture
/// environment on purpose.
pub def Environment.add_unchecked (env : Environment) (d : ConstantInfo) : Environment :=
    match env {
        { decls, quot_initialized } =>
            { decls := List.cons d decls, quot_initialized := quot_initialized },
    }

/// Mark the quotients as initialized (Lean's `initQuot`).
pub def Environment.init_quot (env : Environment) : Environment :=
    match env {
        { decls, .. } => { decls := decls, quot_initialized := true },
    }

/// Whether `Quot.lift`/`Quot.ind` may be used.
pub def Environment.quot_initialized (env : Environment) : Bool :=
    match env {
        { quot_initialized, .. } => quot_initialized,
    }

/// Every declaration, MOST RECENT FIRST.
pub def Environment.decls (env : Environment) : List ConstantInfo :=
    match env {
        { decls, .. } => decls,
    }

/// How many declarations the environment holds.
pub def Environment.length (env : Environment) : I64 :=
    List.length (Environment.decls env)

/// Look up a declaration by name. Most-recent-first is the insertion order
/// reversed, and since `add` refuses duplicates, order does not affect the
/// answer -- it only affects how fast a just-added declaration is found.
pub def Environment.find (env : Environment) (nm : Name) : Option ConstantInfo :=
    Environment.find_go (Environment.decls env) nm

#[terminating]
def Environment.find_go (decls : List ConstantInfo) (nm : Name) : Option ConstantInfo :=
    match decls {
        List.empty => Option.none,
        List.cons head rest =>
            match Name.beq (ConstantInfo.name_of head) nm {
                true => Option.some head,
                false => Environment.find_go rest nm,
            },
    }

// ─── ConstantInfo projections ────────────────────────────────────────
//
// Every accessor is a `match` rather than a field read: a struct's fields are
// not reachable by dot notation outside the struct's own module scope, and a
// `ConstantInfo` may be any of the eight shapes, so the match is where the
// shape is decided anyway.

/// The declaration's name, whatever its shape.
pub def ConstantInfo.name_of (c : ConstantInfo) : Name :=
    match c {
        const_axiom nm _ _ => nm,
        const_def nm _ _ _ _ => nm,
        const_thm nm _ _ _ => nm,
        const_opaque nm _ _ _ => nm,
        const_quot nm _ _ _ => nm,
        const_induct v => InductiveVal.name_of v,
        const_ctor v => ConstructorVal.name_of v,
        const_rec v => RecursorVal.name_of v,
    }

/// The declaration's type, whatever its shape. `induct`/`ctor`/`rec` answer
/// their own `ty`, which is what infer's `const` rule needs.
pub def ConstantInfo.type_of (c : ConstantInfo) : Expr :=
    match c {
        const_axiom _ _ ty => ty,
        const_def _ _ ty _ _ => ty,
        const_thm _ _ ty _ => ty,
        const_opaque _ _ ty _ => ty,
        const_quot _ _ ty _ => ty,
        const_induct v => InductiveVal.ty_of v,
        const_ctor v => ConstructorVal.ty_of v,
        const_rec v => RecursorVal.ty_of v,
    }

/// The universe parameters the declaration is quantified over. Universe
/// INSTANTIATION (`const List [u]` against `List : Type -> Type`) substitutes
/// these for the levels carried at the use site; a mismatch in COUNT is a
/// kernel error, because a wrong arity silently means "the wrong universe".
pub def ConstantInfo.level_params (c : ConstantInfo) : List Name :=
    match c {
        const_axiom _ levels _ => levels,
        const_def _ levels _ _ _ => levels,
        const_thm _ levels _ _ => levels,
        const_opaque _ levels _ _ => levels,
        const_quot _ levels _ _ => levels,
        const_induct v => InductiveVal.levels_of v,
        const_ctor v => ConstructorVal.levels_of v,
        const_rec v => RecursorVal.levels_of v,
    }

/// The definition's body, `none` for a declaration with no value (axioms,
/// inductives, constructors and recursors).
///
/// A THEOREM answers `none` even though it carries a value: a proof is never
/// unfolded by δ (its statement is all a later declaration needs, and
/// unfolding it would make conversion walk proof terms). This is Lean's own
/// behaviour -- `thmInfo` is not δ-reducible.
pub def ConstantInfo.value_of (c : ConstantInfo) : Option Expr :=
    match c {
        const_def _ _ _ val _ => Option.some val,
        const_opaque _ _ _ val => Option.some val,
        const_thm _ _ _ _ => Option.none,
        const_axiom _ _ _ => Option.none,
        const_quot _ _ _ _ => Option.none,
        const_induct _ => Option.none,
        const_ctor _ => Option.none,
        const_rec _ => Option.none,
    }

/// The δ-reducibility hints, for the three shapes that have them. Everything
/// else is opaque to δ by construction.
pub def ConstantInfo.hints_of (c : ConstantInfo) : ReducibilityHints :=
    match c {
        const_def _ _ _ _ hints => hints,
        const_opaque _ _ _ _ => hints_opaque,
        const_thm _ _ _ _ => hints_opaque,
        const_axiom _ _ _ => hints_opaque,
        const_quot _ _ _ _ => hints_opaque,
        const_induct _ => hints_opaque,
        const_ctor _ => hints_opaque,
        const_rec _ => hints_opaque,
    }

// ─── Constructors ────────────────────────────────────────────────────
//
// Positional builders for the three record-shaped declarations. A struct
// LITERAL cannot name these fields from outside `env.mo` (the field names are
// not in scope there), so a codec in another module builds them here instead --
// same reason `LocalDecl`'s accessors are `def`s.

pub def InductiveVal.mk (name : Name) (levels : List Name) (ty : Expr) (all : List Name) (ctors : List Name)
    (num_params : I64) (num_indices : I64) (is_rec : Bool) (is_reflexive : Bool) : InductiveVal :=
    let v : InductiveVal :=
        { name := name,
            levels := levels,
            ty := ty,
            all := all,
            ctors := ctors,
            num_params := num_params,
            num_indices := num_indices,
            is_rec := is_rec,
            is_reflexive := is_reflexive } in
    v

pub def ConstructorVal.mk (name : Name) (levels : List Name) (ty : Expr) (induct : Name) (cidx : I64) (num_params : I64)
    (num_fields : I64) : ConstructorVal :=
    let v : ConstructorVal :=
        { name := name,
            levels := levels,
            ty := ty,
            induct := induct,
            cidx := cidx,
            num_params := num_params,
            num_fields := num_fields } in
    v

pub def RecursorVal.mk (name : Name) (levels : List Name) (ty : Expr) (all : List Name) (num_params : I64)
    (num_indices : I64) (num_motives : I64) (num_minors : I64) (rules : List RecursorRule) (is_k : Bool) : RecursorVal
    :=
    let v : RecursorVal :=
        { name := name,
            levels := levels,
            ty := ty,
            all := all,
            num_params := num_params,
            num_indices := num_indices,
            num_motives := num_motives,
            num_minors := num_minors,
            rules := rules,
            is_k := is_k } in
    v

// ─── Struct projections ──────────────────────────────────────────────

pub def InductiveVal.name_of (v : InductiveVal) : Name :=
    match v {
        { name, .. } => name,
    }

pub def InductiveVal.ty_of (v : InductiveVal) : Expr :=
    match v {
        { ty, .. } => ty,
    }

pub def InductiveVal.ctors_of (v : InductiveVal) : List Name :=
    match v {
        { ctors, .. } => ctors,
    }

pub def InductiveVal.num_params_of (v : InductiveVal) : I64 :=
    match v {
        { num_params, .. } => num_params,
    }

pub def InductiveVal.is_k_like (v : InductiveVal) : Bool :=
    match v {
        { is_reflexive, .. } => is_reflexive,
    }

pub def InductiveVal.levels_of (v : InductiveVal) : List Name :=
    match v {
        { levels, .. } => levels,
    }

pub def ConstructorVal.levels_of (v : ConstructorVal) : List Name :=
    match v {
        { levels, .. } => levels,
    }

pub def RecursorVal.levels_of (v : RecursorVal) : List Name :=
    match v {
        { levels, .. } => levels,
    }

pub def InductiveVal.all_of (v : InductiveVal) : List Name :=
    match v {
        { all, .. } => all,
    }

pub def InductiveVal.num_indices_of (v : InductiveVal) : I64 :=
    match v {
        { num_indices, .. } => num_indices,
    }

pub def InductiveVal.is_rec_of (v : InductiveVal) : Bool :=
    match v {
        { is_rec, .. } => is_rec,
    }

pub def InductiveVal.is_reflexive_of (v : InductiveVal) : Bool :=
    match v {
        { is_reflexive, .. } => is_reflexive,
    }

pub def RecursorVal.all_of (v : RecursorVal) : List Name :=
    match v {
        { all, .. } => all,
    }

pub def ConstructorVal.name_of (v : ConstructorVal) : Name :=
    match v {
        { name, .. } => name,
    }

pub def ConstructorVal.ty_of (v : ConstructorVal) : Expr :=
    match v {
        { ty, .. } => ty,
    }

pub def ConstructorVal.induct_of (v : ConstructorVal) : Name :=
    match v {
        { induct, .. } => induct,
    }

pub def ConstructorVal.cidx_of (v : ConstructorVal) : I64 :=
    match v {
        { cidx, .. } => cidx,
    }

pub def ConstructorVal.num_params_of (v : ConstructorVal) : I64 :=
    match v {
        { num_params, .. } => num_params,
    }

pub def ConstructorVal.num_fields_of (v : ConstructorVal) : I64 :=
    match v {
        { num_fields, .. } => num_fields,
    }

pub def RecursorVal.name_of (v : RecursorVal) : Name :=
    match v {
        { name, .. } => name,
    }

pub def RecursorVal.ty_of (v : RecursorVal) : Expr :=
    match v {
        { ty, .. } => ty,
    }

pub def RecursorVal.num_params_of (v : RecursorVal) : I64 :=
    match v {
        { num_params, .. } => num_params,
    }

pub def RecursorVal.num_indices_of (v : RecursorVal) : I64 :=
    match v {
        { num_indices, .. } => num_indices,
    }

pub def RecursorVal.num_motives_of (v : RecursorVal) : I64 :=
    match v {
        { num_motives, .. } => num_motives,
    }

pub def RecursorVal.num_minors_of (v : RecursorVal) : I64 :=
    match v {
        { num_minors, .. } => num_minors,
    }

pub def RecursorVal.rules_of (v : RecursorVal) : List RecursorRule :=
    match v {
        { rules, .. } => rules,
    }

pub def RecursorVal.is_k_of (v : RecursorVal) : Bool :=
    match v {
        { is_k, .. } => is_k,
    }

/// Build a recursor rule. A named constructor rather than a struct literal at
/// the call site: a struct's fields are not reachable by plain names outside
/// its own module, and `wire/parse.mo` builds one per JSON rule object.
pub def RecursorRule.mk (ctor : Name) (nfields : I64) (rhs : Expr) : RecursorRule :=
    { ctor := ctor, nfields := nfields, rhs := rhs }

pub def RecursorRule.ctor_of (r : RecursorRule) : Name :=
    match r {
        { ctor, .. } => ctor,
    }

pub def RecursorRule.nfields_of (r : RecursorRule) : I64 :=
    match r {
        { nfields, .. } => nfields,
    }

pub def RecursorRule.rhs_of (r : RecursorRule) : Expr :=
    match r {
        { rhs, .. } => rhs,
    }

/// The ι rule for a constructor, if this recursor has one.
pub def RecursorVal.rule_for (v : RecursorVal) (ctor : Name) : Option RecursorRule :=
    RecursorVal.rule_for_go (RecursorVal.rules_of v) ctor

#[terminating]
def RecursorVal.rule_for_go (rules : List RecursorRule) (ctor : Name) : Option RecursorRule :=
    match rules {
        List.empty => Option.none,
        List.cons head rest =>
            match Name.beq (RecursorRule.ctor_of head) ctor {
                true => Option.some head,
                false => RecursorVal.rule_for_go rest ctor,
            },
    }
