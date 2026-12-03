/// The term language: Lean's `Expr`, plus the local context that gives de
/// Bruijn indices their types.
///
/// ## The representation is Lean's, deliberately
///
/// `Expr.var idx` is a de Bruijn INDEX (0 is the innermost binder), which is
/// what makes substitution total and α-invariant: two terms that differ only
/// in binder names are the same tree, so conversion has no α-renaming case to
/// get wrong.
///
/// The context (`LocalContext`) maps index -> (binder name, type, value), and
/// index `i` in `Expr.var i` is the `i`-th entry of the context as seen at that
/// point, innermost first. `LocalContext.get` walks that list. The reverse
/// direction -- turning the context into a telescope so two binders can be
/// compared under a shared fresh variable -- is `LocalContext.telescope` in
/// `kernel/conv.mo`'s module (`Context.build`), because it is a conversion
/// concern, not a representation one.
///
/// ## What is NOT here
///
///   * No `mvar`: the kernel is invoked AFTER elaboration, which has solved
///     every metavariable. A term with an `mvar` reaching the kernel is an
///     exporter bug, and the codec rejects it (`codec/decl.mo`).
///   * No `fvar`: `fvar`s are the ELABORATOR's free variables. Everything that
///     reaches the kernel is de Bruijn, by construction.
///   * No `mdata`: metadata (source spans, `deprecated` hints) is elaboration
///     output with no bearing on typing. The codec's reader SKIPS it, which is
///     the "ignore, do not reject" rule the plan records -- rejecting it would
///     fail on every real `.olean`.
///
/// ## Literals
///
/// `literal_nat` carries a decimal STRING, not a number. Lean's `Nat` literals
/// are arbitrary precision and `Init` contains numerals well past 2^64; a
/// `U64` field would silently truncate them, and a truncated literal is a
/// WRONG TERM, not a slow one. The kernel's `Nat` literal comparison is
/// canonicalized (no leading zeros) so `007` and `7` compare equal the way
/// Lean's do.
///
/// Depends on `kernel::level`, `kernel::name` and the prelude.
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use std::list {}

/// How a binder is displayed and whether it is implicit. The kernel never
/// branches on this -- it is carried so a diagnostic can render a `Π` the way
/// the user wrote it -- except in ONE place: `BinderInfo.is_inst_implicit`
/// marks a class-argument binder, and Lean's exporter leaves those in the term
/// as ordinary binders. Nothing in typing depends on it.
pub type BinderInfo {
    /// `(x : A)`: an explicit binder.
    binder_default,
    /// `{x : A}`: an implicit binder.
    binder_implicit,
    /// `⦃x : A⦄`: a strict-implicit binder (only solved by unification).
    binder_strict_implicit,
    /// `[x : A]`: an instance-implicit binder (type-class argument).
    binder_inst_implicit,
}

pub instance Copy BinderInfo {
    def copy (b : BinderInfo) : Pair BinderInfo BinderInfo := Pair.pair b b
}

/// `BinderInfo`'s codec atom: `default`, `implicit`, `strictImplicit`,
/// `instImplicit` -- exactly Lean's `BinderInfo` constructor names, so the
/// exporter can print `repr` output and the reader agrees.
pub def BinderInfo.to_string (b : BinderInfo) : String :=
    match b {
        binder_default => "default",
        binder_implicit => "implicit",
        binder_strict_implicit => "strictImplicit",
        binder_inst_implicit => "instImplicit",
    }

/// Read back `BinderInfo.to_string`. An unrecognised atom is an error at the
/// codec layer, so this returns `Option`.
pub def BinderInfo.of_string (s : String) : Option BinderInfo :=
    if String.beq s "default" then Option.some binder_default
    else if String.beq s "implicit" then Option.some binder_implicit
    else if String.beq s "strictImplicit" then Option.some binder_strict_implicit
    else if String.beq s "instImplicit" then Option.some binder_inst_implicit
    else Option.none

/// A primitive literal. Lean's `Literal` is `natNum`/`strVal`; the kernel adds
/// nothing, because every other literal (`Float`, `Char`, `UInt8`, ...) is
/// elaborated to a `Nat` literal plus a constructor application.
pub type Literal {
    /// A `Nat` literal, as its decimal digits with no leading zeros. A string
    /// rather than a number because Lean's `Nat` is arbitrary precision and a
    /// truncated literal is a WRONG TERM rather than a slow one.
    literal_nat (digits : String),
    /// A `String` literal.
    literal_str (text : String),
}

pub instance Copy Literal {
    def copy (l : Literal) : Pair Literal Literal := Pair.pair l l
}

/// Canonicalize a `Nat` literal's digits: drop leading zeros, and represent
/// zero as `"0"`. Without this, two spellings of the same numeral would
/// compare unequal in `is_def_eq`.
pub def Literal.normalize_nat (digits : String) : String :=
    Literal.strip_zeros digits 0i64

#[terminating]
def Literal.strip_zeros (s : String) (i : I64) : String :=
    match String.get s i {
        Option.none => "0",
        Option.some b =>
            if U8.beq b 48u8
            then Literal.strip_zeros s (I64.add i 1i64)
            else String.drop i s,
    }

pub def Literal.nat (digits : String) : Literal := literal_nat (Literal.normalize_nat digits)

/// Structural equality, on canonicalized numerals.
pub def Literal.beq (a b : Literal) : Bool :=
    match a {
        literal_nat da =>
            match b {
                literal_nat db => String.beq (Literal.normalize_nat da) (Literal.normalize_nat db),
                literal_str _ => false,
            },
        literal_str ta =>
            match b {
                literal_str tb => String.beq ta tb,
                literal_nat _ => false,
            },
    }

/// A fully elaborated Lean term.
///
/// The constructors are Lean's, plus `expr_let`'s missing `nondep` flag: Lean
/// carries it, but it is an elaboration hint that no typing rule reads, so it
/// is dropped and the codec ignores it (see `codec/decl.mo`).
pub type Expr {
    /// A de Bruijn index. `0` is the innermost binder.
    expr_var (idx : I64),
    /// `Sort u`: a universe. `Sort 0` is `Prop`.
    expr_sort (u : Level),
    /// A constant reference: `List.map` at universe levels `[u, v]`.
    expr_const (nm : Name) (levels : List Level),
    /// Application, binary. An n-ary application is a left-nested `app`
    /// spine, which is what makes `Expr.get_app_fn`/`get_app_args` total.
    expr_app (f : Expr) (arg : Expr),
    /// `λ (x : A), b`. Binder name is presentational only.
    expr_lam (nm : Name) (info : BinderInfo) (ty : Expr) (body : Expr),
    /// `Π (x : A), B`. In Lean this is also `forallE`: a `Π` whose body is a
    /// `Prop` IS a universal quantifier, so there is no separate constructor.
    expr_forall (nm : Name) (info : BinderInfo) (ty : Expr) (body : Expr),
    /// `let x : A := v; b`.
    expr_let (nm : Name) (ty : Expr) (val : Expr) (body : Expr),
    /// A primitive literal.
    expr_lit (l : Literal),
    /// `s.i` on structure `s_name`. `idx` is 0-based.
    expr_proj (struct_name : Name) (idx : I64) (s : Expr),
}

/// Terms are immutable trees over `String`/`Level`/`Name` leaves, so a
/// duplicate is the same tree. Hand-written rather than `#[derive Copy]` for
/// the reason `init/src/meta.mo`'s `Copy Expr` gives: the derive cannot handle
/// the recursive fields or the `List` field.
pub instance Copy Expr {
    def copy (e : Expr) : Pair Expr Expr := Pair.pair e e
}

/// Structural equality: same shape, same leaves. NO normalization.
///
/// This is "are these the same term", not "are these convertible" -- the difference
/// is why it can be a single linear pass. `conv` uses it as a fast path because
/// syntactically identical terms are definitionally equal by reflexivity, and the
/// general conversion path is superlinear: measured, `is_def_eq a a` on a term of
/// 800 applications took 21 seconds, since every enclosing application re-traverses
/// its whole spine.
///
/// Levels compare with `Level.is_equiv` rather than `Level.beq`, because two
/// references to one constant at `max u v` and `max v u` are the same term for
/// every purpose conversion cares about.
#[partial]
pub def Expr.struct_eq (a : Expr) (b : Expr) : Bool :=
    match a {
        expr_var ia =>
            match b {
                expr_var ib => I64.beq ia ib,
                _ => false,
            },
        expr_sort ua =>
            match b {
                expr_sort ub => Level.is_equiv ua ub,
                _ => false,
            },
        expr_const na la =>
            match b {
                expr_const nb lb => Expr.const_eq na la nb lb,
                _ => false,
            },
        expr_app fa aa =>
            match b {
                expr_app fb ab => Expr.struct_eq_both fa aa fb ab,
                _ => false,
            },
        expr_lam _ _ ta ba =>
            match b {
                expr_lam _ _ tb bb => Expr.struct_eq_both ta ba tb bb,
                _ => false,
            },
        expr_forall _ _ ta ba =>
            match b {
                expr_forall _ _ tb bb => Expr.struct_eq_both ta ba tb bb,
                _ => false,
            },
        expr_let _ ta va ba =>
            match b {
                expr_let _ tb vb bb => Expr.struct_eq_three ta va ba tb vb bb,
                _ => false,
            },
        expr_lit la =>
            match b {
                expr_lit lb => Literal.beq la lb,
                _ => false,
            },
        expr_proj sa ia xa =>
            match b {
                expr_proj sb ib xb => Expr.proj_eq sa ia xa sb ib xb,
                _ => false,
            },
    }

/// Both children agree (application, lambda and forall have the same shape).
#[partial]
def Expr.struct_eq_both (fa : Expr) (aa : Expr) (fb : Expr) (ab : Expr) : Bool :=
    match Expr.struct_eq fa fb {
        true => Expr.struct_eq aa ab,
        false => false,
    }

/// A `let`'s three children all agree.
#[partial]
def Expr.struct_eq_three (ta : Expr) (va : Expr) (ba : Expr)
    (tb : Expr) (vb : Expr) (bb : Expr) : Bool :=
    match Expr.struct_eq_both ta va tb vb {
        true => Expr.struct_eq ba bb,
        false => false,
    }

/// The same constant at equivalent levels.
pub def Expr.const_eq (na : Name) (la : List Level) (nb : Name) (lb : List Level) : Bool :=
    match Name.beq na nb {
        true => Expr.levels_equiv la lb,
        false => false,
    }

/// Level lists pairwise equivalent.
#[partial]
pub def Expr.levels_equiv (la : List Level) (lb : List Level) : Bool :=
    match la {
        List.cons x xs =>
            match lb {
                List.cons y ys =>
                    match Level.is_equiv x y {
                        true => Expr.levels_equiv xs ys,
                        false => false,
                    },
                List.empty => false,
            },
        List.empty =>
            match lb {
                List.empty => true,
                List.cons _ _ => false,
            },
    }

/// The same projection on equal scrutinees.
#[partial]
def Expr.proj_eq (sa : Name) (ia : I64) (xa : Expr) (sb : Name) (ib : I64) (xb : Expr) : Bool :=
    match Name.beq sa sb {
        true =>
            match I64.beq ia ib {
                true => Expr.struct_eq xa xb,
                false => false,
            },
        false => false,
    }

// ─── Application spines ──────────────────────────────────────────────

/// The head of an application spine: `h a b` yields `h`.
#[terminating]
pub def Expr.get_app_fn (e : Expr) : Expr :=
    match e {
        expr_app f _ => Expr.get_app_fn f,
        _ => e,
    }

/// The arguments of an application spine, OUTERMOST FIRST. `f a b` yields
/// `[a, b]`.
///
/// No reversal: the accumulator below is already in that order, because the walk
/// descends from the OUTSIDE in and PREPENDS. Reversing it as well (which an
/// earlier version did) yields innermost-first, and every consumer wants
/// outermost-first -- the projection takes the head's arguments, iota takes the
/// major premise's position, `instantiate_rev` maps index 0 to the LAST element.
/// A reversed spine silently picks the argument that mirrors the right one.
pub def Expr.get_app_args (e : Expr) : List Expr :=
    Expr.get_app_args_rev e List.empty

#[terminating]
def Expr.get_app_args_rev (e : Expr) (acc : List Expr) : List Expr :=
    match e {
        expr_app f arg => Expr.get_app_args_rev f (List.cons arg acc),
        _ => acc,
    }

/// How many binders a term's leading lambda/forall chain has.
///
/// An unfolding consumes this many arguments. See `WhnfResult.take_args` for why
/// the body's count and not the declaration's arity: a body may be a partial
/// application that leaves some of its type's binders for a LATER reduction.
#[terminating]
pub def Expr.count_binders (e : Expr) : I64 :=
    match e {
        expr_lam _ _ _ body => I64.add 1i64 (Expr.count_binders body),
        expr_forall _ _ _ body => I64.add 1i64 (Expr.count_binders body),
        _ => 0i64,
    }

/// The `n`-th argument of an application spine, 0-based from the OUTERMOST
/// argument. A primitive so a caller can fetch two positions without holding the
/// whole argument list twice (`List` has no `Copy`, so naming it twice is an
/// affine diagnostic).
pub def Expr.get_app_args_nth (e : Expr) (n : I64) : Option Expr :=
    List.get n (Expr.get_app_args e)

/// The universe levels at the HEAD of an application spine: `const c ls` applied
/// to anything yields `ls`, and a non-constant head yields none.
///
/// A projection needs this. `Proj s i e`'s field type is written over the
/// STRUCTURE's universe parameters, and the only place the use site's levels
/// appear is the scrutinee's type head -- `Membership.mem`'s body projects out
/// of `(Membership.{u, v} α γ)`, so `{u, v}` has to come from there.
#[terminating]
pub def Expr.head_levels (e : Expr) : List Level :=
    match e {
        expr_const _ ls => ls,
        expr_app f _ => Expr.head_levels f,
        _ => List.empty,
    }

/// How many arguments an application spine carries.
#[terminating]
pub def Expr.get_app_num_args (e : Expr) : I64 :=
    match e {
        expr_app f _ => I64.add 1i64 (Expr.get_app_num_args f),
        _ => 0i64,
    }

/// Apply the head to every argument in `args`, outermost last:
/// `mk_apps h [a, b]` is `h a b`.
#[terminating]
pub def Expr.mk_apps (f : Expr) (args : List Expr) : Expr :=
    match args {
        List.empty => f,
        List.cons arg rest => Expr.mk_apps (expr_app f arg) rest,
    }

/// Is this term a `Π`? Conversion's η and β need the test often enough to
/// deserve a name.
pub def Expr.is_forall (e : Expr) : Bool :=
    match e {
        expr_forall _ _ _ _ => true,
        _ => false,
    }

pub def Expr.is_sort (e : Expr) : Bool :=
    match e {
        expr_sort _ => true,
        _ => false,
    }

pub def Expr.is_const (e : Expr) : Bool :=
    match e {
        expr_const _ _ => true,
        _ => false,
    }

// ─── Universe instantiation ──────────────────────────────────────────

/// Substitute universe levels for a declaration's level PARAMETERS.
///
/// `params` is the declaration's `level_params` (e.g. `[u, v]` for
/// `List.map`), and `levels` is what the use site supplied. The body is a term
/// over the parameters, so this must run before the body means anything --
/// which is why `whnf`'s delta rule calls it and nothing else does.
///
/// A COUNT MISMATCH is not silently tolerated: it means the exporter and the
/// declaration disagree about how many universes the constant takes, so the
/// extra levels are ignored and the missing ones stay as parameters. The
/// codec's declaration check reports the mismatch; the kernel must not invent
/// a level.
#[partial]
pub def Expr.instantiate_levels (params : List Name) (levels : List Level) (e : Expr) : Expr :=
    match e {
        expr_var i => expr_var i,
        expr_sort u => expr_sort (Level.subst_params params levels u),
        expr_const nm us => expr_const nm (List.map (Level.subst_params params levels) us),
        expr_app f a =>
            expr_app (Expr.instantiate_levels params levels f) (Expr.instantiate_levels params levels a),
        expr_lam nm info ty body =>
            expr_lam nm info
                (Expr.instantiate_levels params levels ty)
                (Expr.instantiate_levels params levels body),
        expr_forall nm info ty body =>
            expr_forall nm info
                (Expr.instantiate_levels params levels ty)
                (Expr.instantiate_levels params levels body),
        expr_let nm ty val body =>
            expr_let nm
                (Expr.instantiate_levels params levels ty)
                (Expr.instantiate_levels params levels val)
                (Expr.instantiate_levels params levels body),
        expr_lit l => expr_lit l,
        expr_proj struct_name idx sc =>
            expr_proj struct_name idx (Expr.instantiate_levels params levels sc),
    }

// ─── Head inspection ─────────────────────────────────────────────────

/// Whether the HEAD of `e` might still reduce, so `whnf`'s driver knows to try
/// again after a step reported `whnf_done`.
///
/// Deliberately an over-approximation on the SAFE side: it answers `true` for
/// every shape a rule could fire on (`var` for ζ, `app` for β/δ/ι/quot,
/// `let` for ζ, `proj` for projection), and `false` only for the heads no rule
/// touches. `whnf`'s loop then relies on "a step that cannot fire leaves the
/// term unchanged", which is why every stuck rule returns the term it was
/// given.
pub def Expr.reducible_head (e : Expr) : Bool :=
    match e {
        expr_var _ => true,
        expr_app _ _ => true,
        expr_let _ _ _ _ => true,
        expr_proj _ _ _ => true,
        _ => false,
    }

// ─── Shifting ────────────────────────────────────────────────────────

/// Add `d` to every de Bruijn index `>= cutoff` in `e`, in one pass.
///
/// `d` is an `I64` because it is used as a signed delta (`d = -1` is what
/// instantiation applies), and a `U64` would make the decrement case need a
/// second function.
///
/// Lifting a stored term to a later context and substituting under binders both
/// need this, and both are `expr.mo`'s business, so it lives here rather than
/// with the reducer.
#[partial]
pub def Expr.shift (d : I64) (cutoff : I64) (e : Expr) : Expr :=
    match e {
        expr_var i =>
            if Bool.not (I64.lt i cutoff)
            then expr_var (I64.add i d)
            else e,
        expr_sort _ => e,
        expr_const _ _ => e,
        expr_lit _ => e,
        expr_app f a =>
            expr_app (Expr.shift d cutoff f) (Expr.shift d cutoff a),
        expr_lam nm info ty body =>
            expr_lam nm info (Expr.shift d cutoff ty) (Expr.shift d (I64.add cutoff 1i64) body),
        expr_forall nm info ty body =>
            expr_forall nm info (Expr.shift d cutoff ty) (Expr.shift d (I64.add cutoff 1i64) body),
        expr_let nm ty val body =>
            expr_let nm
                (Expr.shift d cutoff ty)
                (Expr.shift d cutoff val)
                (Expr.shift d (I64.add cutoff 1i64) body),
        expr_proj struct_name idx s =>
            expr_proj struct_name idx (Expr.shift d cutoff s),
    }

// ─── Local context ───────────────────────────────────────────────────

/// One entry of a local context. `value` is `some v` for a LET-bound entry
/// (`let x := v`), whose type is `ty` -- so `Expr.var i` naming a let-bound
/// entry reduces (ζ) to the value `v` rather than blocking.
pub struct LocalDecl {
    name : Name,
    ty : Expr,
    value : Option Expr,
}

pub instance Copy LocalDecl {
    def copy (d : LocalDecl) : Pair LocalDecl LocalDecl := Pair.pair d d
}

/// The binder's name. A FIELD PATTERN (`{ name, .. }`) rather than dot
/// notation: a struct field is reachable as `d.name` only inside the
/// struct's own module scope, and `d` here is the kernel's own value.
pub def LocalDecl.name_of (d : LocalDecl) : Name :=
    match d {
        { name, .. } => name,
    }

pub def LocalDecl.ty_of (d : LocalDecl) : Expr :=
    match d {
        { ty, .. } => ty,
    }

pub def LocalDecl.value_of (d : LocalDecl) : Option Expr :=
    match d {
        { value, .. } => value,
    }

/// The context a term is checked in: the binders in scope, INNERMOST FIRST.
/// `Expr.var 0` is a `LocalDecl` at index 0.
///
/// A `struct` rather than a one-constructor `type`: it has exactly one field
/// and no other shape, which is what the repo's style ratchet asks for
/// (`single_ctor_type_convertible` is a counter that must not rise).
///
/// Represented as a `List` because the kernel prioritizes auditability over
/// lookup speed (the plan's "Performance vs Verifiability"), which means
/// de Bruijn indices are positions in this list.
pub struct LocalContext {
    decls : List LocalDecl,
}

pub instance Copy LocalContext {
    def copy (c : LocalContext) : Pair LocalContext LocalContext := Pair.pair c c
}

pub def LocalContext.empty : LocalContext :=
    { decls := List.empty }

/// The context with one more binder at index 0.
pub def LocalContext.extend (ctx : LocalContext) (nm : Name) (ty : Expr) (value : Option Expr) : LocalContext :=
    let d : LocalDecl := { name := nm, ty := ty, value := value } in
    let more : List LocalDecl := List.cons d (LocalContext.decls ctx) in
    { decls := more }

/// The declaration at a de Bruijn index, `none` when out of range.
pub def LocalContext.get (ctx : LocalContext) (idx : I64) : Option LocalDecl :=
    LocalContext.get_go (LocalContext.decls ctx) idx

def LocalContext.get_go (decls : List LocalDecl) (idx : I64) : Option LocalDecl :=
    match decls {
        List.empty => Option.none,
        List.cons head rest =>
            if I64.lt idx 0i64
            then Option.none
            else if I64.beq idx 0i64
            then Option.some head
            else LocalContext.get_go rest (I64.sub idx 1i64),
    }

/// The type of the binder at a de Bruijn index, LIFTED to the current context.
///
/// The stored type was written when the binder was pushed, over the binders in
/// scope BEFORE it -- so it mentions neither itself nor anything pushed later.
/// Getting back to the current context therefore lifts it by `idx + 1`: one step
/// for every binder pushed afterwards (`idx` of them), plus one for the binder
/// itself, which the stored term has never been under.
///
/// Both halves matter and a wrong constant is invisible until a term actually
/// names an outer binder. `Eq.refl`'s type is
/// `Π {α : Sort u} (a : α), Eq α a a`, so its second domain is `var 0` (the `α`
/// just bound); read at index 0 under the `a` binder it is `var 1`. Lifting by
/// `idx` alone left it at `var 0` and the argument was rejected with
/// `expected var 1, got var 0`; not lifting at all did the same.
///
/// Lean does not need this because its context stores `fvar`s, which are unique
/// and context-independent; de Bruijn indices do need it, and this is the one
/// place the translation costs something.
///
/// Destructures the `LocalDecl` rather than calling a field accessor: a
/// `struct`'s fields are reachable as `d.ty` only where the struct's own module
/// is opened, and a match states the same thing without depending on scope.
#[terminating]
pub def LocalContext.get_type (ctx : LocalContext) (idx : I64) : Option Expr :=
    match LocalContext.get ctx idx {
        Option.some d =>
            match d {
                { ty, .. } => Option.some (Expr.shift (I64.add idx 1i64) 0i64 ty),
            },
        Option.none => Option.none,
    }

/// The value of a let-bound entry at a de Bruijn index (zeta-reduction's
/// lookup), lifted like its type. `none` for a plain binder, which is what tells
/// `whnf` it cannot reduce that variable.
#[terminating]
pub def LocalContext.get_value (ctx : LocalContext) (idx : I64) : Option Expr :=
    match LocalContext.get ctx idx {
        Option.some d =>
            match d {
                { value, .. } =>
                    match value {
                        Option.some v => Option.some (Expr.shift (I64.add idx 1i64) 0i64 v),
                        Option.none => Option.none,
                    },
            },
        Option.none => Option.none,
    }

/// How many binders are in scope.
pub def LocalContext.length (ctx : LocalContext) : I64 :=
    List.length (LocalContext.decls ctx)

/// The innermost binder's name, or `anonymous` for an empty context. Used by
/// the codec's diagnostics ("unknown de Bruijn index 3 in ⟨a, b⟩").
pub def LocalContext.innermost_name (ctx : LocalContext) : Name :=
    match LocalContext.decls ctx {
        List.empty => Name.anonymous,
        List.cons head _ => LocalDecl.name_of head,
    }

/// The declarations, innermost first.
pub def LocalContext.decls (ctx : LocalContext) : List LocalDecl :=
    match ctx {
        { decls, .. } => decls,
    }
