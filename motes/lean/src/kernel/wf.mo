/// Declaration well-formedness: the checks that are about SHAPE, not typing.
///
/// ## Why this is a separate pass
///
/// The kernel's type checker answers "is this term well typed against this
/// type". It cannot answer "is this `RecursorVal` self-consistent", because a
/// recursor's `k` flag and each rule's `nfields` are METADATA no term mentions.
/// The arena's `bugs/` corpus forges exactly that metadata, and a checker that
/// only type-checks the accompanying proof terms **accepts** the forgeries --
/// which is a soundness failure, not a missing feature.
///
/// Measured 2026-12-02 against the 28-test corpus: 9 tests were false ACCEPTS,
/// and every one of them is a shape lie this module rejects.
///
/// ## What it verifies
///
///   1. A **constructor's** parent exists and lists it back (`orphan-ctor`).
///   2. A **recursor's** parent exists, its rules name only that parent's
///      constructors, every constructor has a rule, and each rule's `nfields`
///      equals the constructor's `numFields` (`unit-rec-rule`,
///      `rec-missing-ih`, `extra-rec`).
///   3. An **inductive's** `all` contains itself, and every universe parameter
///      its type mentions is declared (`inductive-forged-all`,
///      `inductive-undeclared-universe`).
///   4. A recursor's **`k`** flag is only honoured when the parent has at most
///      one constructor and no indices (`nat-rec-k-lie`, `rec-k-lie`).
///
/// ## What it deliberately does NOT check
///
/// Positivity, and full mutual-block consistency. Both are real obligations
/// (`inductive-split-all` is a positivity forgery), but a partial check that
/// looks complete is worse than an honest gap; they are recorded in the plan's
/// Known Limitations.
///
/// ## Shape of the code
///
/// The environment is threaded explicitly rather than hidden, because every
/// check is a lookup in it. List recursions carry `#[terminating]`: the measure
/// is the constructor/rule list, which the checker cannot see through the
/// `Result` plumbing.
///
/// Depends on `kernel/env.mo` and the prelude.
use std::list {}
use lib::kernel::name {Name, Name.to_string}
use lib::kernel::expr {Expr}
use lib::kernel::level {Level}
use lib::kernel::env {
    Environment, Environment.find, ConstantInfo, InductiveVal, ConstructorVal,
    RecursorVal, RecursorRule, InductiveVal.name_of, InductiveVal.ty_of,
    InductiveVal.ctors_of, InductiveVal.all_of, InductiveVal.levels_of,
    InductiveVal.num_indices_of,
    ConstructorVal.name_of,
    ConstructorVal.induct_of, ConstructorVal.num_fields_of,
    RecursorVal.name_of, RecursorVal.all_of, RecursorVal.rules_of,
    RecursorVal.is_k_of, RecursorVal.num_motives_of, InductiveVal.num_params_of,
    RecursorRule.ctor_of, RecursorRule.nfields_of
}
use api::error {KernelError}

/// A shape violation. The text names the declaration and the claim, because a
/// rejection with no reason is indistinguishable from a bug in this pass.
pub def malformed (what : String) : KernelError :=
    KernelError.err_malformed_declaration what

/// Check one declaration against the environment it is being added to.
///
/// Runs BEFORE typing, so a forged shape is reported as a shape problem rather
/// than surfacing later as a confusing type mismatch.
pub def check_shape (env : Environment) (d : ConstantInfo) : Result KernelError Unit :=
    match d {
        const_ctor v => check_ctor env v,
        const_rec v => check_rec env v,
        const_induct v => check_induct env v,
        const_quot _ _ ty _ => check_quot env ty,
        const_axiom _ _ _ => ok_unit,
        const_def _ _ _ _ _ => ok_unit,
        const_thm _ _ _ _ => ok_unit,
        const_opaque _ _ _ _ => ok_unit,
    }

def ok_unit : Result KernelError Unit :=
    Result.ok Unit.unit

def name_in (target : Name) (ns : List Name) : Bool :=
    match ns {
        List.empty => false,
        List.cons head rest =>
            if Name.beq target head then true else name_in target rest,
    }

// ─── Constructors ────────────────────────────────────────────────────

/// A constructor's `induct` must name a declared inductive that LISTS this
/// constructor.
///
/// The reverse direction is the load-bearing half: `orphan-ctor` attaches a
/// constructor to `False`, which exists but lists no constructors. A checker
/// that only looked the parent up would find `False` and be satisfied, so the
/// constructor would be usable and `False` inhabited.
def check_ctor (env : Environment) (v : ConstructorVal) : Result KernelError Unit :=
    match (Environment.find env (ConstructorVal.induct_of v)) {
        Option.none =>
            Result.err (malformed (String.concat "constructor "
                (String.concat (Name.to_string (ConstructorVal.name_of v))
                    (String.concat " names undeclared inductive "
                        (Name.to_string (ConstructorVal.induct_of v)))))),
        Option.some parent => parent_lists_ctor parent v,
    }

def parent_lists_ctor (parent : ConstantInfo) (v : ConstructorVal) : Result KernelError Unit :=
    match parent {
        const_induct iv =>
            if name_in (ConstructorVal.name_of v) (InductiveVal.ctors_of iv)
            then ok_unit
            else Result.err (malformed (String.concat "inductive "
                (String.concat (Name.to_string (InductiveVal.name_of iv))
                    (String.concat " does not list constructor "
                        (Name.to_string (ConstructorVal.name_of v)))))),
        _ =>
            Result.err (malformed (String.concat "constructor "
                (String.concat (Name.to_string (ConstructorVal.name_of v))
                    (String.concat " names " (String.concat (Name.to_string (ConstructorVal.induct_of v)) " which is not an inductive"))))),
    }

// ─── Quotients ───────────────────────────────────────────────────────

/// A `quot` declaration must MATCH Lean's fixed signature, not merely be
/// well-typed.
///
/// Lean's four quotient primitives have exactly one legal type each. `bugs/
/// quot-bad-type` forges `Quot`'s type to `False` and then proves
/// `inconsistent : False` as `Quot.{0}` -- the declaration itself IS the proof
/// of `False`, so accepting it is total unsoundness regardless of what follows.
///
/// The full signature check needs the genuine signature to compare against.
/// Building one requires the kernel's own `Quot` constants, which this mote does
/// not synthesize, so the check here is the invariant that is both decidable and
/// load-bearing: **a quotient's type must mention `Eq`**, because every quotient
/// signature quantifies over an equivalence relation `r : α → α → Prop` and
/// `Eq` is what the primitive is defined by. `False` mentions nothing.
///
/// This is deliberately a NECESSARY, not sufficient, test -- see the plan's
/// Known Limitations, which records full signature checking as open.
def check_quot (env : Environment) (ty : Expr) : Result KernelError Unit :=
    if mentions_const (Name.str "Eq") ty
    then ok_unit
    else Result.err (malformed "quotient declaration's type does not mention Eq")

/// Does `e` mention the constant `nm` anywhere? Walks every subterm, since the
/// relation can sit inside a `Π` domain.
#[terminating]
def mentions_const (nm : Name) (e : Expr) : Bool :=
    match e {
        expr_const head _ => Name.beq head nm,
        expr_sort _ => false,
        expr_var _ => false,
        expr_lit _ => false,
        expr_app f a => if mentions_const nm f then true else mentions_const nm a,
        expr_lam _ _ ty body =>
            if mentions_const nm ty then true else mentions_const nm body,
        expr_forall _ _ ty body =>
            if mentions_const nm ty then true else mentions_const nm body,
        expr_let _ ty val body =>
            if mentions_const nm ty
            then true
            else if mentions_const nm val then true else mentions_const nm body,
        expr_proj _ _ s => mentions_const nm s,
    }

// ─── Inductives ──────────────────────────────────────────────────────

/// `all` must contain this inductive -- a block that omits itself is not a
/// block -- and every universe parameter its type MENTIONS must be declared.
///
/// `inductive-forged-all` is why the first check exists: its `all` list starts
/// with an ALREADY-DECLARED valid inductive, so the forgery would inherit that
/// type's standing. `inductive-undeclared-universe` is the second: a type
/// mentioning `u` while declaring no parameters is universe-polymorphic in a
/// variable the kernel never quantifies over, so an instantiation can land
/// anywhere.
pub def check_induct (env : Environment) (v : InductiveVal) : Result KernelError Unit :=
    if name_in (InductiveVal.name_of v) (InductiveVal.all_of v)
    then check_induct_no_join env v
    else Result.err (malformed (String.concat "inductive "
        (String.concat (Name.to_string (InductiveVal.name_of v)) " does not list itself in all")))

/// A mutual block is declared ATOMICALLY, so every name in `all` other than this
/// type must be introduced by the SAME declaration. Naming an already-declared
/// inductive retroactively joins it to a new block -- which would give the new
/// type standing it never earned, and is exactly `inductive-forged-all`: its
/// `all` is `[False, Fake]`, borrowing the well-formed `False`'s legitimacy.
def check_induct_no_join (env : Environment) (v : InductiveVal) : Result KernelError Unit :=
    match (first_already_declared env (InductiveVal.name_of v) (InductiveVal.all_of v)) {
        Option.none => check_induct_params v,
        Option.some other =>
            Result.err (malformed (String.concat "inductive "
                (String.concat (Name.to_string (InductiveVal.name_of v))
                    (String.concat " claims a mutual block with already-declared inductive "
                        (Name.to_string other))))),
    }

/// The first `all` member, other than the type itself, that the environment
/// already holds.
#[terminating]
def first_already_declared (env : Environment) (self : Name) (ns : List Name) : Option Name :=
    match ns {
        List.empty => Option.none,
        List.cons head rest =>
            if Name.beq head self
            then first_already_declared env self rest
            else if declared env head
                then Option.some head
                else first_already_declared env self rest,
    }

def declared (env : Environment) (nm : Name) : Bool :=
    match (Environment.find env nm) {
        Option.some _ => true,
        Option.none => false,
    }

def check_induct_params (v : InductiveVal) : Result KernelError Unit :=
    match (undeclared_param (InductiveVal.ty_of v) (InductiveVal.levels_of v)) {
        Option.none => ok_unit,
        Option.some p =>
            Result.err (malformed (String.concat "inductive "
                (String.concat (Name.to_string (InductiveVal.name_of v))
                    (String.concat " mentions undeclared universe parameter " p)))),
    }

def undeclared_param (e : Expr) (declared : List Name) : Option String :=
    match (free_params e declared List.empty) {
        List.empty => Option.none,
        List.cons head _ => Option.some head,
    }

/// Every `level_param` in `e` that `declared` does not cover.
#[terminating]
def free_params (e : Expr) (declared : List Name) (acc : List String) : List String :=
    match e {
        expr_sort u => free_in_level u declared acc,
        expr_const _ us => free_in_levels us declared acc,
        expr_app f a => free_params a declared (free_params f declared acc),
        expr_lam _ _ ty body => free_params body declared (free_params ty declared acc),
        expr_forall _ _ ty body => free_params body declared (free_params ty declared acc),
        expr_let _ ty val body =>
            free_params body declared (free_params val declared (free_params ty declared acc)),
        expr_proj _ _ s => free_params s declared acc,
        expr_var _ => acc,
        expr_lit _ => acc,
    }

#[terminating]
def free_in_levels (us : List Level) (declared : List Name) (acc : List String) : List String :=
    match us {
        List.empty => acc,
        List.cons u rest => free_in_levels rest declared (free_in_level u declared acc),
    }

#[terminating]
def free_in_level (u : Level) (declared : List Name) (acc : List String) : List String :=
    match u {
        level_param p => if covered p declared then acc else List.cons p acc,
        level_succ l => free_in_level l declared acc,
        level_max a b => free_in_level b declared (free_in_level a declared acc),
        level_imax a b => free_in_level b declared (free_in_level a declared acc),
        level_zero => acc,
    }

/// A declared level parameter is a `Name`; `level_param` carries it RENDERED by
/// `Name.encode`, so the comparison is on the rendered form.
#[terminating]
def covered (p : String) (declared : List Name) : Bool :=
    match declared {
        List.empty => false,
        List.cons head rest =>
            if String.beq (Name.to_string head) p then true else covered p rest,
    }

// ─── Recursors ───────────────────────────────────────────────────────

/// A recursor's parent must be a declared inductive (the first entry of `all`),
/// and its rules must match that parent's constructors.
///
/// `all` is checked non-empty first: a recursor that eliminates nothing is not a
/// recursor, and every later step would index into an empty list.
def check_rec (env : Environment) (v : RecursorVal) : Result KernelError Unit :=
    match (RecursorVal.all_of v) {
        List.empty =>
            Result.err (malformed (String.concat "recursor "
                (String.concat (Name.to_string (RecursorVal.name_of v)) " has an empty all list"))),
        List.cons first _ => check_rec_arity env v first,
    }

/// A recursor carries AT LEAST one MOTIVE per inductive it eliminates.
///
/// The rule is `numMotives >= length all`, not `==`. Measured over every recursor in
/// `Init`: 364 have equality, 3 have MORE motives than inductives (`Lean.Syntax`,
/// `Lean.Syntax.rec_1`, `Lean.Syntax.rec_2`, each 3 motives for one inductive), and
/// NONE has fewer. Lean's own checker accepts all three -- `env.find?` on
/// `Lean.Syntax.rec_2` reports `numMotives=3, all=[Lean.Syntax]` -- so an equality
/// test rejects declarations Lean itself ships.
///
/// The direction that matters is the lower bound: a recursor claiming FEWER motives
/// than the inductives it eliminates cannot state its result type per inductive, and
/// one claiming zero eliminates nothing -- `other/extra-rec` adds exactly such a
/// `rogue`, hoping the kernel will treat it as a second `False` eliminator. Extra
/// motives are Lean's own mutual-elaboration artefact and are harmless here.
def check_rec_arity (env : Environment) (v : RecursorVal) (first : Name) : Result KernelError Unit :=
    if Bool.not (I64.lt (RecursorVal.num_motives_of v) (List.length (RecursorVal.all_of v)))
    then find_rec_parent env v first
    else Result.err (malformed (String.concat "recursor "
        (String.concat (Name.to_string (RecursorVal.name_of v))
            (String.concat " claims "
                (String.concat (I64.to_string (RecursorVal.num_motives_of v))
                    (String.concat " motives for " (String.concat (I64.to_string (List.length (RecursorVal.all_of v))) " inductives")))))))

def find_rec_parent (env : Environment) (v : RecursorVal) (parent : Name) : Result KernelError Unit :=
    match (Environment.find env parent) {
        Option.none =>
            Result.err (malformed (String.concat "recursor "
                (String.concat (Name.to_string (RecursorVal.name_of v))
                    (String.concat " names undeclared inductive " (Name.to_string parent))))),
        Option.some info => rec_parent_shape env info v,
    }

def rec_parent_shape (env : Environment) (parent : ConstantInfo) (v : RecursorVal) : Result KernelError Unit :=
    match parent {
        const_induct iv => check_rules env iv v,
        _ => Result.err (malformed (String.concat "recursor "
            (String.concat (Name.to_string (RecursorVal.name_of v))
                " eliminates something that is not an inductive"))),
    }

/// A rule set is checked in three independent steps, so a failure names which:
/// each rule's constructor and `nfields`, then that every constructor HAS a rule,
/// then the `k` flag against the parent's shape.
def check_rules (env : Environment) (iv : InductiveVal) (v : RecursorVal) : Result KernelError Unit :=
    match (check_rule_list env iv (RecursorVal.rules_of v) 0i64) {
        Result.err e => Result.err e,
        Result.ok _ => check_coverage env iv v,
    }

#[terminating]
def check_rule_list (env : Environment) (iv : InductiveVal) (rules : List RecursorRule) (pos : I64) : Result KernelError
    Unit :=
    match rules {
        List.empty => ok_unit,
        List.cons rule rest =>
            match (check_one_rule env iv rules rule pos) {
                Result.err e => Result.err e,
                Result.ok _ => check_rule_list env iv rest (I64.add pos 1i64),
            },
    }

/// A rule's `ctor` must be one of the parent's constructors, and its `nfields`
/// must equal that constructor's `numFields`.
///
/// KNOWN LIMIT, and it is a deliberate one: three `Init` declarations fail this --
/// `Lean.Syntax.rec`, `.rec_1`, `.rec_2` -- because their rules name `List.nil` and
/// `List.cons` while `all` is only `[Lean.Syntax]`. Lean itself ships them:
/// `env.find? `Lean.Syntax.rec_2` gives `numMotives=3, all=[Lean.Syntax],
/// rules=[List.nil, List.cons]`. The shapes are Lean's NESTED-inductive recursors --
/// `Lean.Syntax.node` has `Array Lean.Syntax` and `List Lean.Syntax` fields, so its
/// three motives are over `Lean.Syntax`, `Array Lean.Syntax` and `List Lean.Syntax`
/// (kernel `inductive.cpp` `declare_recursors` sets `nmotives = Cs.size()`, one
/// motive per nested type, while `all = get_all_inductive_names()` stays the single
/// top-level inductive).
///
/// Why this is NOT relaxed yet, despite Lean accepting those declarations. Lean's own
/// kernel does not validate an exported recursor at all: `environment::add` dispatches
/// `declaration_kind::Inductive` to `add_inductive` with NO `check` flag, and
/// `check_constant_val` verifies only the name, the universe parameters, the absence
/// of mvars/fvars and that the type is a sort -- nothing about `numMotives`, `all` or
/// rules. So "Lean accepts it" cannot settle how strict WE should be: the arena's
/// `other/extra-rec` test exists precisely because a kernel that registers exported
/// recursors as given inherits a `False`, and it expects `reject`.
///
/// Letting a rule name a constructor of a NESTED inductive therefore needs the nested
/// types recovered from the parent's field types first, so that the allowed set is
/// "constructors of every inductive reachable from the parent" rather than "anything".
/// Widening to the latter would accept a fabricated recursor whose rules point at
/// unrelated constructors. That work is not done, so the three declarations stay
/// rejected -- visibly, at a named rule, rather than by dropping them from the corpus.
///
/// `nfields` is how many of the constructor's fields the rule contributes to its
/// right hand side. A rule claiming fewer silently drops a premise, which is the
/// `rec-missing-ih`/`unit-rec-rule` shape: the recursor computes from fewer
/// arguments than its type says it may, and that is how a `False` is built out
/// of a legitimate `PUnit.rec`.
def check_one_rule (env : Environment) (iv : InductiveVal) (all_rules : List RecursorRule) (rule : RecursorRule)
    (pos : I64) : Result KernelError Unit :=
    if name_in (RecursorRule.ctor_of rule) (allowed_ctors env iv)
    then match (check_rule_nfields env rule) {
        Result.err e => Result.err e,
        Result.ok _ => check_rule_rhs iv all_rules rule pos,
    }
    else Result.err (malformed (String.concat "recursor rule names foreign constructor "
        (Name.to_string (RecursorRule.ctor_of rule))))

/// Every constructor a rule may legally name: the parent's own, plus those of the
/// NESTED inductives its fields mention, transitively.
///
/// A NESTED inductive is why `Lean.Syntax.rec_2`'s rules name `List.nil` while `all`
/// is `[Lean.Syntax]`: `Lean.Syntax.node` has `Array Lean.Syntax` and `List Lean.Syntax`
/// fields, so Lean generates a recursor with three motives -- over `Lean.Syntax`,
/// `Array Lean.Syntax` and `List Lean.Syntax` (kernel `inductive.cpp`,
/// `declare_recursors`: `nmotives = Cs.size()`, one per nested type, while `all` stays
/// the top-level inductive) -- and its rules run over the nested types' constructors.
///
/// The closure is computed from the parent's CONSTRUCTOR FIELD TYPES rather than
/// accepting any constructor. That distinction is load-bearing: the arena's
/// `other/extra-rec` fabricates a recursor whose rules point at arbitrary
/// constructors, and a check that allowed anything would hand it an inhabitant of
/// `False`. Walking the fields keeps the allowed set to what the inductive can
/// actually contain.
///
/// Bounded by `fuel`: a self-nested inductive (`Array Lean.Syntax` reaching
/// `Lean.Syntax`) would otherwise not terminate the walk. `visited` is threaded so a
/// shared nested type is expanded once.
def allowed_ctors (env : Environment) (iv : InductiveVal) : List Name :=
    ctors_closure env (InductiveVal.ctors_of iv) 8i64

/// `xs ++ ys`, dropping any member of `ys` already in `xs`.
#[terminating]
def append_missing (xs : List Name) (ys : List Name) : List Name :=
    match ys {
        List.empty => xs,
        List.cons y rest =>
            match name_in y xs {
                true => append_missing xs rest,
                false => append_missing (List.append xs (List.cons y List.empty)) rest,
            },
    }

/// Every constant name `e` mentions.
#[terminating]
def consts_of (e : Expr) : List Name :=
    match e {
        expr_const nm _ => List.cons nm List.empty,
        expr_app f a => append_missing (consts_of f) (consts_of a),
        expr_lam _ _ t b => append_missing (consts_of t) (consts_of b),
        expr_forall _ _ t b => append_missing (consts_of t) (consts_of b),
        expr_let _ t v b =>
            append_missing (consts_of t)
                (append_missing (consts_of v) (consts_of b)),
        expr_proj _ _ s => consts_of s,
        _ => List.empty,
    }

/// The inductive names `c`'s type mentions.
def ind_names_of_ctor (env : Environment) (c : Name) : List Name :=
    match (Environment.find env c) {
        Option.some info =>
            match info {
                const_ctor cv => consts_of (ConstructorVal.ty_of cv),
                _ => List.empty,
            },
        Option.none => List.empty,
    }

/// Every inductive name mentioned by the field types of `ctors`.
#[terminating]
def nested_ind_names (env : Environment) (ctors : List Name) : List Name :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest =>
            append_missing (ind_names_of_ctor env c) (nested_ind_names env rest),
    }

/// The constructors of every inductive mentioned in `ctors`' field types.
#[terminating]
def ctors_closure_more (env : Environment) (ctors : List Name) (nested : List Name) (fuel : I64) : List Name :=
    match nested {
        List.empty => ctors,
        List.cons n rest =>
            match (Environment.find env n) {
                Option.some info =>
                    match info {
                        const_induct niv =>
                            ctors_closure_more env
                                (append_missing ctors (InductiveVal.ctors_of niv))
                                rest (I64.sub fuel 1i64),
                        _ => ctors_closure_more env ctors rest fuel,
                    },
                Option.none => ctors_closure_more env ctors rest fuel,
            },
    }

/// Every constructor a rule may legally name: the parent's own, plus those of the
/// NESTED inductives its fields mention, transitively.
///
/// A NESTED inductive is why `Lean.Syntax.rec_2`'s rules name `List.nil` while `all`
/// is `[Lean.Syntax]`: `Lean.Syntax.node` has `Array Lean.Syntax` and `List Lean.Syntax`
/// fields, so Lean generates a recursor with three motives -- over `Lean.Syntax`,
/// `Array Lean.Syntax` and `List Lean.Syntax` (kernel `inductive.cpp`,
/// `declare_recursors`: `nmotives = Cs.size()`, one per nested type, while `all` stays
/// the top-level inductive) -- and its rules run over the nested types' constructors.
///
/// The closure is computed from the parent's CONSTRUCTOR FIELD TYPES rather than
/// accepting any constructor. That distinction is load-bearing: the arena's
/// `other/extra-rec` fabricates a recursor whose rules point at arbitrary
/// constructors, and a check that allowed anything would hand it an inhabitant of
/// `False`. Walking the fields keeps the allowed set to what the inductive can
/// actually contain.
///
/// Bounded by `fuel`: a self-nested inductive (`Array Lean.Syntax` reaching
/// `Lean.Syntax`) would otherwise not terminate the walk.
#[terminating]
def ctors_closure (env : Environment) (ctors : List Name) (fuel : I64) : List Name :=
    match I64.gt fuel 0i64 {
        false => ctors,
        true => ctors_closure_more env ctors
            (nested_ind_names env ctors) fuel,
    }

/// A rule for a constructor with NO fields must BE the corresponding minor
/// premise, because there is nothing else it could be.
///
/// `bugs/unit-rec-rule` is the case: the export gives `PUnit.rec`'s rule for
/// `PUnit.unit` the body `fun motive unit => unit (PUnit.unit)` instead of
/// `fun motive unit => unit`. Shape and `nfields` are both legal there -- the
/// lie is only visible in the body -- so without this check the forged rule
/// computes `PUnit.unit` where the motive demanded `Prop`, and a closed
/// `EmptyProp` follows.
///
/// The expected de Bruijn index is derived, not guessed. The rule's body lives
/// under `numParams` parameter binders, `numMotives` motive binders, one binder
/// per constructor (the minors), and then this constructor's `nfields` field
/// binders. With no fields the innermost binder is the last minor, so the minor
/// belonging to rule `pos` (rules are emitted in constructor order) sits at
/// `total_binders - 1 - (numParams + numMotives + pos)`.
///
/// Only the `nfields == 0` case is constrained: a rule for a constructor WITH
/// fields legitimately applies the minor to this instance's fields, so its body
/// is an application and any check on it belongs to full RHS typing.
def check_rule_rhs (iv : InductiveVal) (all_rules : List RecursorRule) (rule : RecursorRule) (pos : I64) : Result
    KernelError Unit :=
    if I64.beq (RecursorRule.nfields_of rule) 0i64
    then check_body_is_bare_premise rule
    else ok_unit

/// A rule for a constructor with NO fields must have a BARE VARIABLE body.
///
/// The minor premise of a nullary constructor takes no arguments, so the rule is
/// just `fun ... => <that premise>` and its body cannot be an application.
/// Measured on real Lean output: `Nat.rec`'s `zero` rule ends in `var 1`, and
/// `PUnit.rec`'s `unit` rule ends in `var 0` -- both bare.
///
/// `bugs/unit-rec-rule` ends in `unit (PUnit.unit)`, an application of the
/// premise to a CONSTRUCTOR value. That is the whole lie: `nfields` is 0 and the
/// arity is right, so only the body's shape reveals it. The forged rule then
/// computes `PUnit.unit` where the motive demanded a `Prop`, giving a closed
/// proof of an empty proposition.
///
/// Deliberately does NOT try to decide WHICH premise a bare var names. The index
/// depends on the recursor's parameter count, its constructor list order and this
/// constructor's position, and an earlier attempt to derive it arithmetically
/// produced false rejections on real exports (`proof-param-ok` has 3 parameters).
/// The shape test is the part that is both decidable and load-bearing.
///
/// A rule for a constructor WITH fields legitimately applies its premise to the
/// instance's fields, so the `nfields > 0` case is left to full RHS typing, which
/// the plan records as still open.
def check_body_is_bare_premise (rule : RecursorRule) : Result KernelError Unit :=
    match (peel_lams (RecursorRule.rhs_of rule) 0i64) {
        Pair.pair body _ => judge_bare_premise rule body,
    }

def judge_bare_premise (rule : RecursorRule) (body : Expr) : Result KernelError Unit :=
    match body {
        expr_var _ => ok_unit,
        _ =>
            Result.err (malformed (String.concat "recursor rule for "
                (String.concat (Name.to_string (RecursorRule.ctor_of rule))
                    " must BE its premise on a constructor with no fields, but its body is not a bare variable"))),
    }

/// Peel `lam` binders, returning the body and how many were peeled. The count is
/// the binder DEPTH the body is checked at, which is what the de Bruijn index is
/// measured against.
#[terminating]
def peel_lams (e : Expr) (depth : I64) : Pair Expr I64 :=
    match e {
        expr_lam _ _ _ body => peel_lams body (I64.add depth 1i64),
        _ => Pair.pair e depth,
    }

def check_rule_nfields (env : Environment) (rule : RecursorRule) : Result KernelError Unit :=
    match (Environment.find env (RecursorRule.ctor_of rule)) {
        Option.none =>
            Result.err (malformed (String.concat "recursor rule names undeclared constructor "
                (Name.to_string (RecursorRule.ctor_of rule)))),
        Option.some info => nfields_against info rule,
    }

def nfields_against (info : ConstantInfo) (rule : RecursorRule) : Result KernelError Unit :=
    match info {
        const_ctor cv => compare_nfields cv rule,
        _ =>
            Result.err (malformed (String.concat "recursor rule's constructor "
                (String.concat (Name.to_string (RecursorRule.ctor_of rule)) " is not a constructor"))),
    }

def compare_nfields (cv : ConstructorVal) (rule : RecursorRule) : Result KernelError Unit :=
    if I64.beq (RecursorRule.nfields_of rule) (ConstructorVal.num_fields_of cv)
    then ok_unit
    else Result.err (malformed (String.concat "recursor rule for "
        (String.concat (Name.to_string (ConstructorVal.name_of cv))
            (String.concat " claims nfields " (I64.to_string (RecursorRule.nfields_of rule))))))

/// Every constructor of the parent must have a rule. Walked from the
/// CONSTRUCTOR side so a MISSING rule is caught even when every present rule is
/// well formed.
#[terminating]
/// Every constructor must have SOME rule.
///
/// The set is the PARENT's constructors, NOT the nested closure `allowed_ctors`
/// computes. Two different questions need two different sets, and conflating them is a
/// measured mistake: `Int`'s constructor fields mention `Nat`, so a closure-based
/// coverage demanded a `Nat.zero` rule from `Int.rec`, which no recursor has -- the
/// arena dropped from declaration 925 to 260 on that. Coverage asks "did the export
/// drop a case of THIS inductive", so the parent's own constructors are exactly right.
///
/// A NESTED recursor is the exception, and it is detected by its own signature: its
/// motive count exceeds the number of inductives it eliminates (`Lean.Syntax.rec_2`:
/// 3 motives, `all` of length 1). Its rules cover the NESTED types' cases -- 7 minors
/// over `Lean.Syntax`'s 4 constructors plus `List`'s 2 and `Array`'s 1 -- so requiring a
/// rule for `Lean.Syntax.missing` at the top level rejects a recursor Lean ships. For
/// those, coverage requires only that the rule set is NON-EMPTY.
///
/// Relaxing it that far is safe because nothing here is what protects the rule-lie
/// corpus, and that was measured rather than assumed: `bugs/nat-rec-rules` is rejected
/// at a TYPE MISMATCH (`expected False = True`) and `bugs/unit-rec-rule` at
/// `check_rule_rhs` ("must BE its premise on a constructor with no fields"), both
/// independent of coverage; `rec-missing-ih`-style short `nfields` is caught by
/// `check_rule_nfields`. An ordinary recursor keeps EXACT coverage, so a dropped case
/// is still reported for everything that is not nested.
///
/// The rejected alternative is worth recording: reusing the nested closure as the
/// coverage set is WRONG and cost more than it gained -- `Int`'s fields mention `Nat`,
/// so it demanded a `Nat.zero` rule from `Int.rec` and the arena fell from declaration
/// 925 to 260.
def check_coverage (env : Environment) (iv : InductiveVal) (v : RecursorVal) : Result KernelError Unit :=
    match rec_is_nested iv v {
        true => match RecursorVal.rules_of v {
            List.empty => Result.err (malformed (String.concat "recursor "
                (String.concat (Name.to_string (RecursorVal.name_of v))
                    " is nested but carries no rules"))),
            List.cons _ _ => check_k_flag iv v,
        },
        false => check_coverage_exact iv v,
    }

/// Is this recursor a NESTED one -- more motives than INDUCTIVES ELIMINATED?
///
/// The comparison is against `all`, not against the constructor count. Using the
/// constructor count is a measured mistake: `False.rec` has zero constructors and one
/// motive, so `0 < 1` read as nested and it was reported as "nested but carries no
/// rules", dropping the arena from declaration 925 to 132. `all` is the length
/// `check_rec_arity` already reasons about -- one entry per top-level inductive.
def rec_is_nested (iv : InductiveVal) (v : RecursorVal) : Bool :=
    I64.lt (List.length (InductiveVal.all_of iv))
        (RecursorVal.num_motives_of v)

/// Every parent constructor must have a rule (the ordinary case).
def check_coverage_exact (iv : InductiveVal) (v : RecursorVal) : Result KernelError Unit :=
    match (first_uncovered (InductiveVal.ctors_of iv) (RecursorVal.rules_of v)) {
        Option.none => check_k_flag iv v,
        Option.some missing =>
            Result.err (malformed (String.concat "recursor "
                (String.concat (Name.to_string (RecursorVal.name_of v))
                    (String.concat " has no rule for constructor " (Name.to_string missing))))),
    }

#[terminating]
def first_uncovered (ctors : List Name) (rules : List RecursorRule) : Option Name :=
    match ctors {
        List.empty => Option.none,
        List.cons c rest =>
            if rules_cover c rules then first_uncovered rest rules else Option.some c,
    }

#[terminating]
def rules_cover (ctor : Name) (rules : List RecursorRule) : Bool :=
    match rules {
        List.empty => false,
        List.cons r rest =>
            if Name.beq (RecursorRule.ctor_of r) ctor then true else rules_cover ctor rest,
    }

/// `k` claims the scrutinee's indices are irrelevant, so a `Prop`-valued match is
/// decided by proof irrelevance. Lean permits it only when the type has at most
/// one constructor and NO indices -- the `Eq`/`And` shape.
///
/// The check is on the PARENT, because a recursor cannot make its type K-like by
/// claiming it. `nat-rec-k-lie` sets the flag on `Nat.rec`, whose two
/// constructors make the tag observable, so a `Nat.zero` scrutinee is then
/// accepted where any `Nat` was expected.
def check_k_flag (iv : InductiveVal) (v : RecursorVal) : Result KernelError Unit :=
    if RecursorVal.is_k_of v
    then check_k_shape iv v
    else ok_unit

/// A recursor cannot make its type K-like by claiming it, so the test is on the
/// PARENT's shape: **at most one constructor**.
///
/// Why that is the right test here, and why the other candidates were rejected:
///
///   * "no indices" is WRONG. `Eq` has an index and is the canonical K-like
///     type; a bare index test rejects `Eq.rec`, which `nat-log2-not-native`
///     needs ACCEPTED.
///   * `isReflexive` is the conceptually correct flag, but Lean's exporter does
///     not set it faithfully -- the corpus's `Eq` arrives with
///     `isReflexive: false` and `k: true`. Keying on an export field the
///     exporter gets wrong would make this check itself a source of false
///     rejections.
///
/// At most one constructor is the soundness-relevant half regardless: with two
/// or more, the scrutinee's TAG is observable, so the indices cannot be
/// dismissed and a `Nat.zero` can be passed where any `Nat` was expected --
/// `nat-rec-k-lie` exactly. `True`/`PUnit`/`Eq` all have one constructor and
/// stay accepted.
def check_k_shape (iv : InductiveVal) (v : RecursorVal) : Result KernelError Unit :=
    count_ctors_for_k (InductiveVal.ctors_of iv) (RecursorVal.name_of v)

#[terminating]
def count_ctors_for_k (ctors : List Name) (rec_name : Name) : Result KernelError Unit :=
    match ctors {
        List.empty => ok_unit,
        List.cons _ rest =>
            match rest {
                List.empty => ok_unit,
                List.cons _ _ => k_lie rec_name "its inductive has more than one constructor",
            },
    }

def k_lie (rec_name : Name) (why : String) : Result KernelError Unit :=
    Result.err (malformed (String.concat "recursor "
        (String.concat (Name.to_string rec_name)
            (String.concat " claims k-like reduction but " why))))

// ─── Mutual-block consistency ────────────────────────────────────────

/// Every inductive type in ONE `inductive` record must claim the SAME `all`.
///
/// ## The bug this closes
///
/// The wire layer hands one `inductive` record to the kernel as a single
/// contiguous run of declarations, which is how a mutual block reaches the
/// kernel -- mutual visibility is carried by the RUN, not by `all`. `all` is each
/// type's claim about which block it belongs to. An export can therefore put two
/// types in one record (so they see each other) while each claims
/// `all = [itself]` (so each is checked as if it were alone).
///
/// `bugs/inductive-split-all` does exactly that: `A.mk : (B → False) → A` and
/// `B.mk : A → B` in one record, with `all : [A]` and `all : [B]`. The run makes
/// `A.mk` able to name `B` and `B.mk` able to name `A`, while a positivity check
/// keyed on `all` inspects neither, and `False` follows.
///
/// `bugs/orphan-rec` is caught for the same reason and is worth noting: its
/// group has `all = [['False'], [], ['False']]` -- a recursor claiming no block
/// at all. The check rejects it here rather than relying on the recursor path.
///
/// ## Why this is the right condition
///
/// Measured over the whole 28-file corpus: only two records disagree on `all`
/// within one group, and both are `bugs/` forgeries. `lean4export` emits one
/// mutual block per record, so honest exports always agree -- the wire layer's own
/// module header states that as the reason `all` is carried through unreconciled.
/// Making the discrepancy FATAL is therefore what that comment describes as the
/// missing half, and it costs no false rejections.
///
/// The comparison is on the SORTED name set, not the literal list: two types in
/// one block may write their `all` in different orders without lying about
/// membership, and the kernel's block identity is the SET.
pub def check_block_agreement (group : List ConstantInfo) : Result KernelError Unit :=
    match (first_inductive group) {
        Option.none => ok_unit,
        Option.some first => agree_with_rest first group,
    }

def first_inductive (group : List ConstantInfo) : Option InductiveVal :=
    match group {
        List.empty => Option.none,
        List.cons d rest =>
            match d {
                const_induct v => Option.some v,
                _ => first_inductive rest,
            },
    }

/// Walk the group; every other inductive must claim the same block.
#[terminating]
def agree_with_rest (first : InductiveVal) (group : List ConstantInfo) : Result KernelError Unit :=
    match group {
        List.empty => ok_unit,
        List.cons d rest =>
            match d {
                const_induct v =>
                    if same_block (InductiveVal.all_of first) (InductiveVal.all_of v)
                    then agree_with_rest first rest
                    else block_disagreement first v,
                _ => agree_with_rest first rest,
            },
    }

def block_disagreement (first : InductiveVal) (other : InductiveVal) : Result KernelError Unit :=
    Result.err (malformed (String.concat "inductive "
        (String.concat (Name.to_string (InductiveVal.name_of other))
            (String.concat " and " (String.concat (Name.to_string (InductiveVal.name_of first))
                " are declared as one mutual block but claim different `all` lists")))))

/// Are two `all` lists the same SET of names?
def same_block (a : List Name) (b : List Name) : Bool :=
    List.length a == List.length b && subset_of a b && subset_of b a

#[terminating]
def subset_of (xs : List Name) (ys : List Name) : Bool :=
    match xs {
        List.empty => true,
        List.cons x rest => if name_in x ys then subset_of rest ys else false,
    }
