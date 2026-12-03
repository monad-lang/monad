/// `codegen::kernel::loop` -- the counted-index-walk recogniser, positively
/// and negatively.
///
/// Each negative fixture differs from `valid_body` in exactly one construct,
/// so a rule that stops firing has one test to fail. The fixtures are
/// hand-built terms; the REAL spellings the recogniser must accept were
/// measured through `monad kernels -v` and are recorded in `loop.mo`'s header
/// (`IO.mk (RawIO.bind ...)`, `Shared.get`, `F32.add`, `Term.elim` over Bool).
use lang::types {
    Attribute, Con, DebugName, Elim, Identifier, Literal, Minor, NamePath, NumSuffix,
    Term, TypeConstraint, Visibility, binder_named, param_many, sentinel,
}
use lang::checked {Checked.Decl, Checked.Def, Checked.Param, Checked.param_many}
use lib::kernel::loop {
    CountedWalk, bool_if_parts, counted_walk_defs, counted_walk_of_body,
    counted_walk_of_def, find_walk, head_name, index_in_params, is_add_name, is_bind_name,
    is_erased_ctor, is_load_native, is_lt_name, is_primitive_def,
    is_pure_expr, is_pure_name, is_shared_view_name, is_store_native, operands_of, ref_name,
    self_call_count, step_of, tail_self_call,
}

// ─── fixtures ────────────────────────────────────────────────────────

def bare (s : String) : NamePath := NamePath.mk (List.cons (Identifier.id s) List.empty)

def no_attrs : List Attribute := List.empty

def ref (n : String) : Term := Term.var sentinel (DebugName.named (Identifier.id n))

def app (f : Term) (a : Term) : Term := Term.app f a

def app2 (f : Term) (a : Term) (b : Term) : Term := app (app f a) b

def app3 (f : Term) (a : Term) (b : Term) (c : Term) : Term := app (app2 f a b) c

/// An elaborated constructor application carries the BARE ctor and its owner
/// separately (`of` + `Shared`), so the head name must be owner-qualified --
/// otherwise `Shared.of`/`IO.mk` erasure can never fire.
#[test]
def test_a_bare_constructor_head_is_owner_qualified : Bool :=
    let c : Con :=
        Con.mk (Identifier.id "of") (bare "Shared") 1
            (List.cons (Option.some (ref "dst")) List.empty) in
    String.beq (head_name (Term.con c)) "Shared.of"

def int_lit (v : I64) : Term := Term.lit (Literal.num v NumSuffix.i64)

def lam (x : String) (body : Term) : Term :=
    Term.lam (binder_named (Identifier.id x)) Term.hole body

def p (x : String) : Checked.Param := Checked.param_many (Identifier.id x) Term.hole

/// The loop's parameters, in source order.
def walk_params : List String := ["dst", "i", "n"]

/// `I64.lt i n`.
def walk_cond (i : Term) (n : Term) : Term := app2 (ref "I64.lt") i n

/// `go dst (i + 1) n`.
def self_call : Term :=
    app3 (ref "go") (ref "dst") (app2 (ref "I64.add") (ref "i") (int_lit 1)) (ref "n")

/// `go dst (i + <step>) n`, for the step-positivity tests.
def self_call_stepped (step : Term) : Term :=
    app3 (ref "go") (ref "dst") (app2 (ref "I64.add") (ref "i") step) (ref "n")

/// `RawIO.bind <store> (fn x => go dst (i + 1) n)` -- the measured do-block
/// spine (`loop.mo`'s header).
def bind_then (action : Term) (continuation : Term) : Term :=
    app2 (ref "RawIO.bind") action (lam "x" continuation)

/// The pure base the emitter accepts: `IO.mk (RawIO.pure Unit.unit)`.
def pure_base : Term := app (ref "IO.mk") (app (ref "RawIO.pure") (ref "Unit.unit"))

/// A store action the recogniser does not inspect.
def store_action : Term := app2 (ref "buf_set_f32_raw") (ref "dst") (int_lit 0)

/// The valid walk: `if I64.lt i n then do { store; go dst (i+1) n } else pure`.
def valid_body : Term :=
    Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then store_action self_call) pure_base)

/// `Term.elim` over `Bool` with two case minors, true first.
def bool_elim (c : Term) (a : Term) (b : Term) : Term :=
    Term.elim (Elim.mk (bare "Bool") List.empty List.empty List.empty Term.hole
        [Minor.case a, Minor.case b] c)

// ─── the positive shape ──────────────────────────────────────────────

#[test]
def test_a_counted_walk_is_recognised : Bool :=
    match counted_walk_of_body "go" walk_params valid_body {
        Result.err _ => false,
        Result.ok w => match w {
            { helper, params, index_pos, index_name, bound, step, .. } =>
                String.beq helper "go" && I64.beq (List.length params) 3
                    && I64.beq index_pos 1 && String.beq index_name "i"
                    && I64.beq step 1
                    && (match ref_name bound {
                        Option.some n => String.beq n "n",
                        Option.none => false,
                    }),
        },
    }

#[test]
def test_a_literal_if_is_recognised_too : Bool :=
    match bool_if_parts valid_body {
        Option.none => false,
        Option.some p => match p {
            Pair.pair _cond arms => match arms {
                Pair.pair then_branch _else => String.beq (head_name then_branch) "RawIO.bind",
            },
        },
    }

#[test]
def test_a_bool_elim_is_recognised_as_an_if : Bool :=
    match bool_if_parts (bool_elim (ref "c") (ref "a") (ref "b")) {
        Option.none => false,
        Option.some p => match p {
            Pair.pair cond arms => match arms {
                Pair.pair a b => String.beq (head_name cond) "c"
                    && String.beq (head_name a) "a" && String.beq (head_name b) "b",
            },
        },
    }

#[test]
def test_the_self_call_is_found_through_a_bind : Bool :=
    match tail_self_call "go" (bind_then store_action self_call) {
        Option.none => false,
        Option.some call => String.beq (head_name call) "go",
    }

#[test]
def test_a_def_shaped_fixture_is_recognised : Bool :=
    let d : Checked.Def := Checked.Def.mk (bare "go") Term.hole
        (lam "dst" (lam "i" (lam "n" valid_body))) List.empty List.empty
        Visibility.package_private [p "dst", p "i", p "n"] in
    match counted_walk_of_def d {
        Result.err _ => false,
        Result.ok w => String.beq w.helper "go",
    }

// ─── one negative per rule ───────────────────────────────────────────

#[test]
def test_a_body_that_is_not_an_if_is_refused : Bool :=
    match counted_walk_of_body "go" walk_params (ref "x") {
        Result.ok _ => false,
        Result.err e => String.beq e.reason "the body is not an if",
    }

#[test]
def test_a_condition_that_is_not_I64_lt_is_refused : Bool :=
    let body : Term := Term.lit (Literal.if_ (app2 (ref "I64.beq") (ref "i") (ref "n"))
        (bind_then store_action self_call) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "I64.lt",
    }

#[test]
def test_a_bound_mentioning_the_index_is_refused : Bool :=
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (app2 (ref "I64.add") (ref "i") (int_lit 1)))
        (bind_then store_action self_call) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "mentions the induction variable",
    }

#[test]
def test_a_non_literal_step_is_refused : Bool :=
    let call : Term := app3 (ref "go") (ref "dst") (ref "i") (ref "n") in
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then store_action call) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "step is not a literal",
    }

/// `i + 0` diverges in the source but a zero-step `scf.for` runs no
/// iterations, so the recogniser must refuse it rather than emit a no-op.
#[test]
def test_a_zero_step_is_refused : Bool :=
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then store_action (self_call_stepped (int_lit 0))) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "positive",
    }

/// Same divergence with `i + -1`: `scf.for` with a negative step runs zero
/// iterations for `lower < upper`.
#[test]
def test_a_negative_step_is_refused : Bool :=
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then store_action (self_call_stepped (int_lit (0 - 1)))) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "positive",
    }

#[test]
def test_a_changed_argument_is_refused : Bool :=
    let call : Term := app3 (ref "go") (ref "other") (app2 (ref "I64.add") (ref "i") (int_lit 1)) (ref "n") in
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then store_action call) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "argument changes",
    }

#[test]
def test_a_body_without_a_self_call_is_refused : Bool :=
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then store_action pure_base) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "does not call itself",
    }

#[test]
def test_two_self_calls_are_refused : Bool :=
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then self_call self_call) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "more than one recursive call",
    }

#[test]
def test_a_recursive_action_is_not_a_tail_call : Bool :=
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then self_call pure_base) pure_base) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "not in tail position",
    }

#[test]
def test_a_recursive_base_is_refused : Bool :=
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then store_action self_call) self_call) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "base case recurses",
    }

#[test]
def test_an_impure_base_is_refused : Bool :=
    let body : Term := Term.lit (Literal.if_ (walk_cond (ref "i") (ref "n"))
        (bind_then store_action self_call) (ref "effect")) in
    match counted_walk_of_body "go" walk_params body {
        Result.ok _ => false,
        Result.err e => String.contains e.reason "base case is not pure",
    }

// ─── the vocabulary ─────────────────────────────────────────────────

/// A real kernel body's parameter references are BOUND de Bruijn variables
/// carrying their source names (`def_param_chain_body` peels the lambdas
/// without shifting), so identity must be the name, not a free index.
#[test]
def test_a_bound_parameter_reference_is_named : Bool :=
    match ref_name (Term.var 2 (DebugName.named (Identifier.id "i"))) {
        Option.some n => String.beq n "i",
        Option.none => false,
    }

#[test]
def test_the_measured_names_are_recognised : Bool :=
    is_bind_name "RawIO.bind" && is_bind_name "Monad_IO_bind"
        && is_pure_name "RawIO.pure" && is_shared_view_name "Shared.get"
        && is_shared_view_name "Shared.of"
        && is_store_native "buf_set_f32" && is_load_native "buf_get_f32"
        && is_add_name "I64.add" && is_lt_name "I64.lt"
        && is_erased_ctor "Unit.unit" && is_erased_ctor "Shared.of"

#[test]
def test_a_plain_name_is_not_a_primitive : Bool :=
    Bool.not (is_primitive_def (Checked.Def.mk (bare "foo") Term.hole Term.hole List.empty no_attrs
        Visibility.package_private List.empty))

#[test]
def test_a_sequencing_def_is_a_primitive : Bool :=
    is_primitive_def (Checked.Def.mk (bare "RawIO.bind") Term.hole Term.hole List.empty no_attrs
        Visibility.package_private List.empty)

#[test]
def test_step_of_reads_both_operand_orders : Bool :=
    match step_of "i" (app2 (ref "I64.add") (ref "i") (int_lit 3)) {
        Option.some s => I64.beq s 3,
        Option.none => false,
    }
        && (match step_of "i" (app2 (ref "I64.add") (int_lit 4) (ref "i")) {
            Option.some s => I64.beq s 4,
            Option.none => false,
        })

/// `i + 1` elaborates through `infix (+) := HAdd.add` to the dictionary
/// bridge `HAdd_A_A_A_add __Dict_Add_I64 i 1i64` -- three operands, the real
/// pair last.
#[test]
def test_step_of_reads_a_dictionary_bridge : Bool :=
    let bridge : Term :=
        app3 (ref "HAdd_A_A_A_add") (ref "__Dict_Add_I64") (ref "i") (int_lit 1) in
    match step_of "i" bridge {
        Option.some s => I64.beq s 1,
        Option.none => false,
    }

#[test]
def test_index_in_params_reports_the_position : Bool :=
    match index_in_params walk_params "i" {
        Option.some p => I64.beq p 1,
        Option.none => false,
    } && (match index_in_params walk_params "nope" {
        Option.some _ => false,
        Option.none => true,
    })

#[test]
def test_pure_expr_accepts_the_measured_base : Bool := is_pure_expr pure_base

#[test]
def test_pure_expr_rejects_an_effectful_base : Bool := Bool.not (is_pure_expr (ref "effect"))

#[test]
def test_operands_of_flattens_a_spine : Bool :=
    I64.beq (List.length (operands_of (app2 (ref "f") (ref "a") (ref "b")))) 2

#[test]
def test_self_call_count_counts_tail_and_non_tail_alike : Bool :=
    I64.beq (self_call_count "go" (bind_then self_call self_call)) 2

// ─── over a decl list ────────────────────────────────────────────────

def walk_decl : Checked.Decl :=
    Checked.Decl.def_cd (Checked.Def.mk (bare "go") Term.hole
        (lam "dst" (lam "i" (lam "n" valid_body))) List.empty List.empty
        Visibility.package_private [p "dst", p "i", p "n"])

#[test]
def test_counted_walk_defs_collects_the_walk : Bool :=
    I64.beq (List.length (counted_walk_defs [walk_decl])) 1

#[test]
def test_find_walk_matches_the_bare_helper : Bool :=
    match find_walk (counted_walk_defs [walk_decl]) "go" {
        Option.some w => String.beq w.helper "go",
        Option.none => false,
    }

#[test]
def test_find_walk_misses_an_unknown_name : Bool :=
    match find_walk (counted_walk_defs [walk_decl]) "nope" {
        Option.some _ => false,
        Option.none => true,
    }
