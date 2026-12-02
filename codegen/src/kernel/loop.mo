/// The counted index walk: the ONE loop shape the kernel subset permits.
///
/// `#[terminating]` proves a recursion halts; `scf.for` needs a closed-form
/// trip count, and those are different properties (plan Decision 5). This
/// module is the recogniser for the one shape where both are readable from
/// the term, plus the shared name vocabulary `detect.mo`, `mono.mo` and
/// `scalar.mo` all need. It is a LEAF: it imports no other `kernel/` module
/// (`mono` imports `detect`, so `detect` cannot import `mono`; a leaf is the
/// only acyclic place for a helper all three use).
///
/// ## The measured shapes
///
/// Measured 2026-11-29 through `monad kernels -v` on a draft `saxpy` in
/// `motes/kernel_example` (the real `compile_input_of_modules` path):
///
/// * A do-block desugars to `IO.mk (RawIO.bind <action> (fn x => <rest>))`,
///   and `IO.pure` to `IO.mk (RawIO.pure Unit.unit)`. The heads are
///   `Term.var` references spelled `init.io::RawIO.bind`, so every name test
///   here compares the UNQUALIFIED spelling.
/// * `Buf.set_f32 b i v` inlines to the bare native `buf_set_f32_raw` over
///   `Shared.get b`; it is NOT wrapped in an `IO.mk` of its own inside the
///   outer one.
/// * `Shared.get (Shared.of dst)` does NOT iota-reduce (the `Shared.of` head
///   is a constructor application the reducer leaves), so both `Shared.of`
///   and `Shared.get` must be kernel primitives the emitter erases.
/// * `Shared.of` IS a `Term.con` at detect time -- rule 5 counted three of
///   them for `saxpy` -- so the allocation rule needs an exemption.
/// * Float arithmetic is spelled `init.number::F32.add` / `F32.mul`.
/// * An `if` reaches the pipeline as a `Term.elim` over `Bool`; hand-built
///   fixtures may carry `Literal.if_`. `bool_if_parts` accepts both.
///
/// ## Why the recogniser is name-based
///
/// Kernel rules are name tests (no `Scope` is available here, and a kernel
/// body is a small first-order term). Names are also what survive
/// `def_param_chain_body`: a parsed body's parameters are free `Term.var`s
/// carrying their source names, and the emitter resolves them by name too.
use lang::types {
    Con, DebugName, Decl, Def, Elim, Identifier, Literal, MatchCase, Minor, Native, Param,
    StructLitField, Term, binder_is_explicit, show_name_path, term_peel,
}
use lang::name_text {string_matches_bare, unqualify_def_name}
use lib::decls {def_param_chain_body_of, extract_defs}
use lang::checked {CheckedDecl, checked_decls_of_decls, checked_defs_to_defs}
use lib::free_names {collect_referenced_names}
use std::list {List.any}

// ─── the recogniser's result ──────────────────────────────────────────

/// Why a recursion is not a counted index walk. The rendered text follows the
/// rule's own message (`... write a counted index walk: <reason>`), because
/// "recursion is not a trip count" is the rule and this is the specific gap.
pub struct WalkError {
    reason : String,
}

pub def WalkError.of (reason : String) : WalkError := WalkError.mk reason

/// A recognised `#[terminating]` index walk: the loop shape `scalar.mo`
/// lowers to `scf.for`.
pub struct CountedWalk {
    /// The def's bare symbol (`saxpy_loop`), which is what `head_name` reports
    /// for a call to it.
    helper : String,
    /// The def's explicit parameter names, in source order.
    params : List String,
    /// Which parameter is the induction variable.
    index_pos : I64,
    index_name : String,
    /// The upper bound, as written (a parameter reference or an expression
    /// the emitter can name).
    bound : Term,
    /// The positive literal step the recursive call adds.
    step : I64,
    /// The def's body with the parameter lambda chain stripped.
    body : Term,
}

// ─── the value-position walk ──────────────────────────────────────────
//
// Lifted out of detect.mo so `detect`, `mono` and `scalar` share ONE place to
// grow when `Term` gains a variant. This is a LISTING walk (it does not
// rebuild), and `Term.ctx` is transparent, so it recurses through a wrapper
// rather than stopping at it.

/// The value positions of `t`, in source order.
#[partial]
pub def value_children (t : Term) : List Term := match t {
    Term.ctx _loc inner => value_children inner,
    Term.var _i _d => List.empty,
    Term.var_macro _i _d => List.empty,
    Term.lam _b _typ body => List.cons body List.empty,
    Term.pi _b _arg _ret => List.empty,
    Term.app f a => List.cons f (List.cons a List.empty),
    Term.lit l => literal_children l,
    Term.ntv _n => List.empty,
    Term.con _c => List.empty,
    Term.hole => List.empty,
    Term.quote_ inner => List.cons inner List.empty,
    Term.sort _lvl => List.empty,
    Term.cubical c => match c { { prim := _, args := args } => args },
    Term.elim e => elim_value_children e,
}

def literal_children (l : Literal) : List Term := match l {
    Literal.if_ one two three => List.cons one (List.cons two (List.cons three List.empty)),
    Literal.match_ value cases => List.cons value (match_case_terms cases),
    Literal.struct_lit fields _tn => struct_field_terms fields,
    Literal.struct_update base fields =>
        List.cons base (struct_field_terms fields),
    _ => List.empty,
}

#[partial]
def match_case_terms (cases : List MatchCase) : List Term := match cases {
    List.empty => List.empty,
    List.cons c rest =>
        match c { { body, .. } => List.cons body (match_case_terms rest) },
}

#[partial]
def struct_field_terms (fields : List StructLitField) : List Term := match fields {
    List.empty => List.empty,
    List.cons f rest =>
        match f { { value, .. } => List.cons value (struct_field_terms rest) },
}

/// An `elim`'s VALUE positions: the scrutinee and the case minors. Its
/// `params`/`indices`/`motive` are types, so they are skipped.
def elim_value_children (e : Elim) : List Term :=
    match e { { scrutinee, minors, .. } => List.cons scrutinee (minor_bodies minors) }

/// The `case` minors' bodies, in order; `impossible` ones are skipped.
#[partial]
def minor_bodies (ms : List Minor) : List Term := match ms {
    List.empty => List.empty,
    List.cons m rest => match m {
        Minor.case body => List.cons body (minor_bodies rest),
        Minor.impossible => minor_bodies rest,
    },
}

// ─── names over terms ─────────────────────────────────────────────────

def id_text (id : Identifier) : String := match id { Identifier.id s => s }

def debug_name_text (d : DebugName) : String := match d {
    DebugName.named id => id_text id,
    DebugName.unnamed => "",
}

/// The UNQUALIFIED name of a call spine's head: the def/native/constructor
/// name, or `""` when the head is not a name (a lambda redex, a bound
/// variable, a hole).
///
/// A `Term.con` is owner-qualified from `typ_name`, because an elaborated
/// application carries the BARE constructor in `name` (`of`, `mk`) and its
/// type in `typ_name` (`Shared`, `IO`) -- a name-only read never spells
/// `Shared.of` or `IO.mk`, so every erasure test would miss. A hand-built
/// fixture whose `name` is already dotted is left alone.
#[partial]
pub def head_name (t : Term) : String := match term_peel t {
    Term.app f _a => head_name f,
    Term.var idx dbg => if I64.lt idx 0 then unqualify_def_name (debug_name_text dbg) else "",
    Term.ntv n => match n { Native.mk name _num _args => unqualify_def_name (id_text name) },
    Term.con c => match c {
        Con.mk name typ_name _num _args =>
            let bare : String := unqualify_def_name (id_text name) in
            if String.contains bare "." then bare
            else
                let owner : String := unqualify_def_name (show_name_path typ_name) in
                if String.is_empty owner then bare
                else String.concat owner (String.concat "." bare),
    },
    _ => "",
}

/// The head term of an application spine, with `ctx` peeled.
#[partial]
pub def spine_head (t : Term) : Term := match term_peel t {
    Term.app f _a => spine_head f,
    _ => term_peel t,
}

/// Every operand of a call spine, in written order. A `Term.con`/`Term.ntv`
/// carries its own applied arguments; the app spine's are applied on top.
pub def operands_of (t : Term) : List Term := operands_go t List.empty

#[partial]
def operands_go (t : Term) (acc : List Term) : List Term := match term_peel t {
    Term.app f a => operands_go f (List.cons a acc),
    Term.con c => match c { Con.mk _name _typ _num args => List.append (present_args args) acc },
    Term.ntv n => match n { Native.mk _name _num args => List.append (present_args args) acc },
    _ => acc,
}

#[partial]
def present_args (args : List (Option Term)) : List Term := match args {
    List.empty => List.empty,
    List.cons h rest => match h {
        Option.some a => List.cons a (present_args rest),
        Option.none => present_args rest,
    },
}

/// A reference's NAME, bound or free.
///
/// Identity is the DEBUG NAME, not the de Bruijn index, because a real kernel
/// body's parameter references arrive as BOUND variables: `def_param_chain_body`
/// peels the parameter lambdas without shifting the body's indices, so `i` is
/// `Term.var 3 (named "i")`, not a free variable. Every kernel-side lookup
/// (`scalar.emit_var`, this recogniser) is by name for exactly that reason; a
/// locally shadowing binder is a binder-blind miss the subset tolerates.
pub def ref_name (t : Term) : Option String := match term_peel t {
    Term.var _idx dbg => match dbg {
        DebugName.named id => Option.some (unqualify_def_name (id_text id)),
        DebugName.unnamed => Option.none,
    },
    _ => Option.none,
}

/// Does `t` mention the free name `name` anywhere? The binder-blind
/// over-approximation, which is right here: a shadowed mention is not worth a
/// miss.
pub def mentions (name : String) (t : Term) : Bool :=
    List.any (fn (n : String) => String.beq n name) (collect_referenced_names t List.empty)

/// The position of `name` in `params`.
pub def index_in_params (params : List String) (name : String) : Option I64 :=
    index_in_params_go params name 0

#[partial]
def index_in_params_go (params : List String) (name : String) (i : I64) : Option I64 := match params {
    List.empty => Option.none,
    List.cons p rest => if String.beq p name then Option.some i else index_in_params_go rest name (i + 1),
}

/// The parameter name at `pos`, or `""`.
def param_at (params : List String) (pos : I64) : String := match List.get pos params {
    Option.some n => n,
    Option.none => "",
}

// ─── literal walk arguments (the GPU grid's trip count) ──────────────
//
// A walk's bound is a NAME (`n`) in the helper's body, and the call argument
// that binds it is usually the kernel's dim parameter -- itself a name, not
// a literal, because `shape.mo` binds dims as constants from
// `KernelShape.dim_values`. So a trip count is read by resolving the
// argument through that table; anything else is `none` and the GPU emitter
// reports rather than guessing.

/// A literal value for an argument: a literal in place, or a variable naming
/// a folded dimension.
pub def literal_arg_value (t : Term) (dims : List (Pair String I64)) : Option I64 :=
    match int_literal t {
        Option.some v => Option.some v,
        Option.none => match ref_name t {
            Option.none => Option.none,
            Option.some name => dim_literal dims name,
        },
    }

#[partial]
def dim_literal (dims : List (Pair String I64)) (name : String) : Option I64 := match dims {
    List.empty => Option.none,
    List.cons d rest => match d {
        Pair.pair n v => if String.beq n name then Option.some v else dim_literal rest name,
    },
}

/// The call's literal start value: the argument at the walk's index
/// position.
pub def walk_start_literal (w : CountedWalk) (args : List Term) (dims : List (Pair String I64)) : Option I64 :=
    match List.get w.index_pos args {
        Option.none => Option.none,
        Option.some t => literal_arg_value t dims,
    }

/// The call's literal bound: the walk body's bound NAME is resolved to its
/// parameter position, and that argument is read as a literal-or-dim.
pub def walk_bound_literal (w : CountedWalk) (args : List Term) (dims : List (Pair String I64)) : Option I64 :=
    match int_literal w.bound {
        Option.some v => Option.some v,
        Option.none => match ref_name w.bound {
            Option.none => Option.none,
            Option.some name => match index_in_params w.params name {
                Option.none => Option.none,
                Option.some pos => match List.get pos args {
                    Option.none => Option.none,
                    Option.some t => literal_arg_value t dims,
                },
            },
        },
    }

// ─── the vocabulary ──────────────────────────────────────────────────

/// The do-block's sequencing head. The measured spelling is `RawIO.bind`
/// (the instance method), but `Monad`'s class method and the promoted forms
/// are accepted too, so a future elaborator spelling does not silently stop
/// the emitter.
pub def is_bind_name (name : String) : Bool :=
    String.beq name "RawIO.bind" || String.beq name "IO.bind"
        || String.beq name "Monad.bind" || String.beq name "Monad_IO_bind"
        || String.beq name "Monad_RawIO_bind"

pub def is_pure_name (name : String) : Bool :=
    String.beq name "RawIO.pure" || String.beq name "IO.pure"
        || String.beq name "Monad.pure" || String.beq name "Monad_IO_pure"
        || String.beq name "Monad_RawIO_pure"

/// The two views the kernel emitter erases: a `Shared` handle has no MLIR
/// representation, and its payload is the memref parameter itself.
pub def is_shared_view_name (name : String) : Bool :=
    String.beq name "Shared.of" || String.beq name "Shared.get"

/// A store native, spelled as `std/buf.mo` passes it to the backend
/// (`buf_set_f32`, not `monad_buf_set_f32`).
pub def is_store_native (name : String) : Bool := String.starts_with "buf_set_" name

pub def is_load_native (name : String) : Bool := String.starts_with "buf_get_" name

/// Every add spelling the front end can hand a kernel. `String.ends_with
/// "_add"` covers BOTH `i64_add` and the DICTIONARY BRIDGE
/// (`HAdd_A_A_A_add __Dict_Add_I64 i 1i64`, which is what `i + 1` elaborates to
/// through `infix (+) := HAdd.add`); the named spellings cover the class-method
/// reference and the per-type def.
pub def is_add_name (name : String) : Bool :=
    String.ends_with name "_add"
        || String.beq name "HAdd.add" || String.beq name "Add.add"
        || String.beq name "I64.add" || String.beq name "F32.add" || String.beq name "F64.add"

pub def is_lt_name (name : String) : Bool :=
    String.beq name "I64.lt" || String.beq name "i64_lt"

/// A constructor whose application the kernel emitter ERASES rather than
/// allocates: the `Shared` handle and `Unit`. Rule 5 must not report these,
/// or every write loop's `Shared.of` and `IO.pure unit` would be refused.
pub def is_erased_ctor (name : String) : Bool :=
    String.beq name "Shared.of" || String.beq name "Unit.unit" || String.beq name "unit"

/// A `Term.con` whose application the emitter erases (rule 5's exemption).
///
/// The check is on the OWNER-QUALIFIED spelling: an elaborated constructor
/// application carries the BARE constructor in `name` (`of`) and its type in
/// `typ_name` (`init.shared::Shared`), so `name` alone never reads
/// `Shared.of`. `Unit.unit` matches through either tier.
pub def is_erased_constructor (c : Con) : Bool := match c {
    Con.mk name typ_name _num _args =>
        let bare : String := unqualify_def_name (id_text name) in
        let owner : String := unqualify_def_name (show_name_path typ_name) in
        is_erased_ctor bare
            || is_erased_ctor (String.concat owner (String.concat "." bare)),
}

/// A constructor head the emitter ERASES: a `Shared` handle (`of`) or the IO
/// box (`IO.mk`). `Unit.unit` is erased too but carries no operand, so it is
/// cleared rather than rerouted.
pub def is_erasure_head (name : String) : Bool :=
    is_shared_view_name name || String.beq name "IO.mk" || is_erased_ctor name

/// A def the kernel pipeline must NOT inline: the bind/pure sequencing and
/// `Shared.get`'s projection. `Shared.of` is a constructor, so it never
/// appears in a def table.
pub def is_primitive_name (name : String) : Bool :=
    is_bind_name name || is_pure_name name || is_shared_view_name name

pub def is_primitive_def (d : Def) : Bool :=
    is_primitive_name (unqualify_def_name (show_name_path (d.name)))

// ─── the if, in both spellings ────────────────────────────────────────

/// `(cond, then, else)` for a two-arm `Bool` `if`, from either the compile
/// path's `Term.elim` or a hand-built fixture's `Literal.if_`.
pub def bool_if_parts (t : Term) : Option (Pair Term (Pair Term Term)) := match term_peel t {
    Term.lit l => match l {
        Literal.if_ c a b => Option.some (Pair.pair c (Pair.pair a b)),
        _ => Option.none,
    },
    Term.elim e => bool_elim_parts e,
    _ => Option.none,
}

def bool_elim_parts (e : Elim) : Option (Pair Term (Pair Term Term)) :=
    if Bool.not (string_matches_bare (show_name_path e.inductive) "Bool")
    then Option.none
    else match two_case_bodies e.minors {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair a b => Option.some (Pair.pair e.scrutinee (Pair.pair a b)),
        },
    }

/// Exactly two `case` minors, in order.
def two_case_bodies (ms : List Minor) : Option (Pair Term Term) := match ms {
    List.cons first more => match two_case_tail more {
        Option.none => Option.none,
        Option.some second => match first {
            Minor.case a => Option.some (Pair.pair a second),
            Minor.impossible => Option.none,
        },
    },
    _ => Option.none,
}

def two_case_tail (more : List Minor) : Option Term := match more {
    List.cons second rest =>
        if Bool.not (List.is_empty rest)
        then Option.none
        else match second {
            Minor.case b => Option.some b,
            Minor.impossible => Option.none,
        },
    _ => Option.none,
}

// ─── literals and pure bases ──────────────────────────────────────────

pub def int_literal (t : Term) : Option I64 := match term_peel t {
    Term.lit l => match l {
        Literal.num v _suffix => Option.some v,
        _ => Option.none,
    },
    _ => Option.none,
}

/// Is `t` an effect-free base case? The measured spelling is
/// `IO.mk (RawIO.pure Unit.unit)`; a bare `unit` is accepted for fixtures.
#[partial]
pub def is_pure_expr (t : Term) : Bool :=
    let name : String := head_name t in
    if is_pure_name name then true
    else if String.beq name "IO.mk" then match operands_of t {
        List.cons inner _ => is_pure_expr inner,
        _ => false,
    }
    else if is_erased_ctor name && is_empty_spine t then true
    else false

/// A constructor reference with no applied arguments beyond its own.
def is_empty_spine (t : Term) : Bool := List.is_empty (operands_of t)

// ─── the recogniser ───────────────────────────────────────────────────

/// Recognise `d` as a counted index walk.
pub def counted_walk_of_def (d : Def) : Result WalkError CountedWalk := match d {
    Def.mk { constraints, params, typ, term, name, .. } =>
        if Bool.not (List.is_empty constraints) then Result.err (WalkError.of "the loop helper is polymorphic")
        else if Bool.not (explicit_only_pi typ) then Result.err (WalkError.of "the loop helper is polymorphic")
        else counted_walk_of_body
            (unqualify_def_name (show_name_path name))
            (param_names params)
            (def_param_chain_body_of params term),
}

/// Are all pi binders ordinary arrows (no `forall`/level binder)?
#[partial]
def explicit_only_pi (t : Term) : Bool := match term_peel t {
    Term.pi b _dom ret => binder_is_explicit b && explicit_only_pi ret,
    _ => true,
}

#[partial]
def param_names (params : List Param) : List String := match params {
    List.empty => List.empty,
    List.cons p rest => List.cons (id_text (p.name)) (param_names rest),
}

/// Recognise `body` -- a def's parameter-chain-stripped body -- as a counted
/// walk whose self-references are spelled `helper`.
pub def counted_walk_of_body (helper : String) (params : List String) (body : Term) : Result WalkError CountedWalk :=
    match bool_if_parts body {
        Option.none => Result.err (WalkError.of "the body is not an if"),
        Option.some parts => match parts {
            Pair.pair cond branches => match branches {
                Pair.pair then_branch else_branch =>
                    walk_if helper params body cond then_branch else_branch,
            },
        },
    }

def walk_if (helper : String) (params : List String) (body : Term) (cond : Term)
    (then_branch : Term) (else_branch : Term) : Result WalkError CountedWalk :=
    let calls : I64 := self_call_count helper then_branch in
    if I64.lt calls 1 then Result.err (WalkError.of "the body does not call itself")
    else if I64.gt calls 1 then Result.err (WalkError.of "more than one recursive call")
    else if I64.lt 0 (self_call_count helper else_branch) then Result.err (WalkError.of "the base case recurses")
    else if Bool.not (is_pure_expr else_branch) then Result.err (WalkError.of "the base case is not pure")
    else match condition_parts params cond {
        Result.err e => Result.err e,
        Result.ok shape => match shape {
            Pair.pair index_pos_0 index_and_bound =>
                let index_pos : I64 := index_pos_0 in
                match index_and_bound {
                    Pair.pair index_name_0 bound =>
                        let index_name : String := index_name_0 in
                        match tail_self_call helper then_branch {
                            Option.none => Result.err (WalkError.of "the recursive call is not in tail position"),
                            Option.some call => match step_of_args params index_pos index_name (operands_of call) {
                                Result.err e => Result.err e,
                                Result.ok step =>
                                    let walk : CountedWalk :=
                                        CountedWalk.mk helper params index_pos index_name bound step body in
                                    Result.ok walk,
                            },
                        },
                },
        },
    }

/// The condition's `(index position, (index name, bound))`.
def condition_parts (params : List String) (cond : Term) : Result WalkError (Pair I64 (Pair String Term)) :=
    if Bool.not (is_lt_name (head_name cond)) then Result.err (WalkError.of "the condition is not I64.lt index bound")
    else match operands_of cond {
        List.cons lhs rest => match rest {
            List.cons rhs more =>
                if Bool.not (List.is_empty more)
                then Result.err (WalkError.of "the condition is not I64.lt index bound")
                else match ref_name lhs {
                    Option.none => Result.err (WalkError.of "the condition's left side is not a parameter"),
                    Option.some n0 =>
                        let n : String := n0 in
                        match index_in_params params n {
                            Option.none => Result.err (WalkError.of "the condition's left side is not a parameter"),
                            Option.some pos =>
                                if mentions n rhs
                                then Result.err (WalkError.of "the bound mentions the induction variable")
                                else Result.ok (Pair.pair pos (Pair.pair n rhs)),
                        },
                },
            _ => Result.err (WalkError.of "the condition is not I64.lt index bound"),
        },
        _ => Result.err (WalkError.of "the condition is not I64.lt index bound"),
    }

/// The self-call at the tail of `t`, following a bind's continuation and a
/// head-lambda let. `Option.none` when the tail is something else.
#[partial]
pub def tail_self_call (helper : String) (t : Term) : Option Term := match term_peel t {
    Term.app f a => match term_peel f {
        // `(fn x => rest) arg` -- a let. The tail is inside `rest`.
        Term.lam _b _typ body => tail_self_call helper body,
        _ => tail_app_call helper (Term.app f a),
    },
    _ => Option.none,
}

#[partial]
def tail_app_call (helper : String) (t : Term) : Option Term :=
    let name : String := head_name t in
    if String.beq name helper then Option.some t
    else if is_bind_name name then tail_continuation helper (last_operand (operands_of t))
    else Option.none

#[partial]
def tail_continuation (helper : String) (cont : Option Term) : Option Term := match cont {
    Option.none => Option.none,
    Option.some c => match term_peel c {
        Term.lam _b _typ body => tail_self_call helper body,
        _ => Option.none,
    },
}

/// The last two operands of a spine, as `(second-to-last, last)`. `Option.none`
/// unless the spine has at least two.
///
/// The bind handling uses it rather than `[action, continuation]` so a head
/// that carries a leading dictionary argument (`Monad_IO_bind __dict action
/// cont`, a promoted class method) still finds its action and continuation.
pub def last_two (args : List Term) : Option (Pair Term Term) :=
    last_two_go args Option.none Option.none

#[partial]
def last_two_go (args : List Term) (prev : Option Term) (last : Option Term) : Option (Pair Term Term) := match args {
    List.empty => match prev {
        Option.none => Option.none,
        Option.some a => match last {
            Option.none => Option.none,
            Option.some b => Option.some (Pair.pair a b),
        },
    },
    List.cons x rest => last_two_go rest last (Option.some x),
}

/// The last operand of a spine.
#[partial]
pub def last_operand (args : List Term) : Option Term := match args {
    List.empty => Option.none,
    List.cons a rest =>
        if List.is_empty rest then Option.some a else last_operand rest,
}

/// How many call spines in `t` are headed by `helper`.
///
/// The count STOPS at a matched spine: `((go a) b)` is three application
/// nodes, all headed by `go`, so recursing into the operands would count one
/// call three times -- measured, that made every real walk report "more than
/// one recursive call".
#[partial]
pub def self_call_count (helper : String) (t : Term) : I64 :=
    if String.beq (head_name t) helper then 1
    else self_call_count_children helper (value_children t)

#[partial]
def self_call_count_children (helper : String) (children : List Term) : I64 := match children {
    List.empty => 0,
    List.cons c rest => self_call_count helper c + self_call_count_children helper rest,
}

/// The recursive call's index argument must be `index + <positive literal>`,
/// and every other argument must be that parameter unchanged.
///
/// POSITIVE is part of the recogniser, not a style note: `scf.for` with a zero
/// or negative step runs ZERO times for `lower < upper`, while the source walk
/// (`i < n`, `i + 0`/`i + -1`) diverges. Emitting it would compile a hang into
/// a silent no-op.
def step_of_args (params : List String) (index_pos : I64) (index_name : String)
    (args : List Term) : Result WalkError I64 :=
    if Bool.not (I64.beq (List.length args) (List.length params))
    then Result.err (WalkError.of "the recursive call does not pass the loop's own arguments")
    else step_of_args_go params index_pos index_name args 0 Option.none

#[partial]
def step_of_args_go (params : List String) (index_pos : I64) (index_name : String)
    (args : List Term) (i : I64) (step : Option I64) : Result WalkError I64 := match args {
    List.empty => match step {
        Option.some s => Result.ok s,
        Option.none => Result.err (WalkError.of "the step is not a literal"),
    },
    List.cons a rest =>
        if I64.beq i index_pos
        then match step_of index_name a {
            Option.none => Result.err (WalkError.of "the step is not a literal"),
            Option.some s =>
                if I64.lt 0 s
                then step_of_args_go params index_pos index_name rest (i + 1) (Option.some s)
                else Result.err (WalkError.of "the step is not a positive literal"),
        }
        else match ref_name a {
            Option.none => Result.err (WalkError.of "an argument changes at the recursive call"),
            Option.some n =>
                if String.beq n (param_at params i)
                then step_of_args_go params index_pos index_name rest (i + 1) step
                else Result.err (WalkError.of "an argument changes at the recursive call"),
        },
}

/// `<index> + <literal>` (either order), returning the literal. The operands
/// are the LAST TWO, so a dictionary bridge's leading `__Dict_*` argument does
/// not hide them.
pub def step_of (index_name : String) (t : Term) : Option I64 :=
    if Bool.not (is_add_name (head_name t)) then Option.none
    else match last_two (operands_of t) {
        Option.none => Option.none,
        Option.some p => match p {
            Pair.pair a b =>
                match ref_name a {
                    Option.some n => if String.beq n index_name then int_literal b else Option.none,
                    Option.none => match ref_name b {
                        Option.some n => if String.beq n index_name then int_literal a else Option.none,
                        Option.none => Option.none,
                    },
                },
        },
    }

// ─── over a whole decl list ───────────────────────────────────────────

/// Every counted walk in `decl_list`, in declaration order.
pub def counted_walk_defs (decl_list : List Decl) : List CountedWalk :=
    // Transitional (A3): see `detect.extract_kernels`.
    let cds : List CheckedDecl := checked_decls_of_decls decl_list in
    walks_of_defs (checked_defs_to_defs (extract_defs cds))

#[partial]
def walks_of_defs (defs : List Def) : List CountedWalk := match defs {
    List.empty => List.empty,
    List.cons d rest => match counted_walk_of_def d {
        Result.ok w => List.cons w (walks_of_defs rest),
        Result.err _ => walks_of_defs rest,
    },
}

pub def is_counted_walk_def (d : Def) : Bool := match counted_walk_of_def d {
    Result.ok _ => true,
    Result.err _ => false,
}

/// The walk whose helper is the bare `name`.
#[partial]
pub def find_walk (walks : List CountedWalk) (name : String) : Option CountedWalk := match walks {
    List.empty => Option.none,
    List.cons w rest => if String.beq w.helper name then Option.some w else find_walk rest name,
}
