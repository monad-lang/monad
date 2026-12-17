/// Nat literals: the canonical unary chain a small `Nat` literal denotes,
/// and the two directions the checker needs.
///
/// A literal used at a `Nat` position is rewritten by `infer.mo`'s
/// `apply_nat_rewrite` to `Nat.of_i64 <lit>` (`n <= 64`) or to a unary
/// `Nat.succ` chain (`n > 64`). `Nat.of_i64`'s body calls the native
/// `I64.lt`, so it cannot reduce by delta alone; `whnf.mo` therefore uses
/// `nat_of_i64_unary_app` to reduce a literal-indexed application to the
/// same chain. That is what lets `Nat.sub`/`Nat.add` on literal indices
/// reduce, which is what `Slice`'s `split` types depend on.
///
/// This module is separate from `ctor_refine.mo` and `whnf.mo` on purpose:
/// `whnf` must not import `ctor_refine` (which uses the reduction), and
/// `nat_value_of` must not import `whnf` (the obligation check reduces
/// first, then asks for the value).
use lib::types {
    Con, DebugName, Identifier, Literal, Term, sentinel, show_identifier, show_name_path, term_peel,
}

/// The largest `Nat` literal unfolded to a constructor chain (`whnf`'s
/// bound; `infer.mo`'s rewrite uses the same number).
pub def nat_literal_bound : I64 := 64

/// A small `Nat` literal as its canonical unary constructor chain. `Vec 3`
/// must compare with `Vec (succ (succ (succ zero)))`; the chain's heads are
/// sentinel variables named `Nat.zero`/`Nat.succ`, which `whnf_con_head`
/// recognises by simple name, so iota fires on them like on a `Term.con`.
#[partial]
pub def nat_literal_term (n : I64) : Term :=
    if I64.beq n 0 then
        Term.var sentinel (DebugName.named (Identifier.id "Nat.zero"))
    else
        Term.app (Term.var sentinel (DebugName.named (Identifier.id "Nat.succ")))
            (nat_literal_term (I64.sub n 1))

/// `t` as a constructor chain when it is a small non-negative integer literal
/// or `Nat.of_i64` of one; otherwise `t` unchanged.
pub def nat_literal_unary (t : Term) : Term :=
    match small_nat_literal t {
        Option.some n => nat_literal_term n,
        Option.none => t,
    }

/// `nat_literal_unary` through a constructor chain: `succ 0` is `succ zero`.
#[terminating]
pub def nat_literal_deep (t : Term) : Term :=
    match small_nat_literal t {
        Option.some n => nat_literal_term n,
        Option.none =>
            match term_peel t {
                Term.app f a => Term.app f (nat_literal_deep a),
                _ => t,
            },
    }

/// `t` as an `I64` when it is a small integer literal, `Nat.of_i64` of one,
/// or a `Nat` constructor chain.
#[terminating]
pub def small_nat_literal (t : Term) : Option I64 :=
    match term_peel t {
        Term.lit l =>
            match l {
                Literal.num n _ =>
                    if I64.lt n 0 || I64.lt nat_literal_bound n
                    then Option.none
                    else Option.some n,
                _ => Option.none,
            },
        _ =>
            match of_i64_app t {
                Option.some arg => small_nat_literal arg,
                Option.none => Option.none,
            },
    }

/// `Nat.of_i64 <arg>` -- the builder application `apply_nat_rewrite` emits
/// for a literal at a `Nat` position -- peeled of `ctx`. The name may be
/// the bare spelling the rewrite falls back to or a resolved path whose
/// tail is `Nat.of_i64`.
def of_i64_app (t : Term) : Option Term :=
    match term_peel t {
        Term.app f a =>
            match term_peel f {
                Term.var idx dbg =>
                    if I64.beq idx sentinel then
                        match dbg {
                            DebugName.named id =>
                                if is_nat_of_i64_name (show_identifier id)
                                then Option.some a
                                else Option.none,
                            DebugName.unnamed => Option.none,
                        }
                    else Option.none,
                _ => Option.none,
            },
        _ => Option.none,
    }

def is_nat_of_i64_name (s : String) : Bool :=
    String.beq s "Nat.of_i64"
        || String.ends_with s "::Nat.of_i64"
        || String.ends_with s ".Nat.of_i64"

/// The unary chain a literal-indexed `Nat.of_i64` application denotes,
/// when its argument is a small literal. This is `whnf.mo`'s reduction
/// step for the builder.
pub def nat_of_i64_unary_app (t : Term) : Option Term :=
    match of_i64_app t {
        Option.some arg =>
            match small_nat_literal arg {
                Option.some n => Option.some (nat_literal_term n),
                Option.none => Option.none,
            },
        Option.none => Option.none,
    }

/// A `Nat` term as an `I64`: a literal, `Nat.of_i64 <lit>`, a
/// `zero`/`succ` chain (the shapes `nat_literal_term` builds and `whnf`
/// produces), or the RESOLVED constructor form (`Term.con`) an elaborated
/// term carries -- an index argument that has been type-checked against
/// `Nat` is a `Term.con` chain, not a var-headed one. The CALLER reduces
/// first (this module must not import `whnf`); the chain is all this
/// needs to count.
#[terminating]
pub def nat_value_of (t : Term) : Option I64 :=
    match term_peel t {
        Term.lit l =>
            match l {
                Literal.num n _ => Option.some n,
                _ => Option.none,
            },
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id =>
                    if is_nat_ctor_name (show_identifier id) "zero"
                    then Option.some 0
                    else Option.none,
                DebugName.unnamed => Option.none,
            },
        Term.con c =>
            match c {
                Con.mk cname typ_name _num_args args =>
                    nat_con_value (show_identifier cname) (show_name_path typ_name) args,
            },
        Term.app f a =>
            match of_i64_app t {
                Option.some arg => nat_value_of arg,
                Option.none =>
                    match chain_head_name f {
                        Option.some id =>
                            if is_nat_ctor_name id "succ"
                            then
                                match nat_value_of a {
                                    Option.some n => Option.some (I64.add n 1),
                                    Option.none => Option.none,
                                }
                            else Option.none,
                        Option.none => Option.none,
                    },
            },
        _ => Option.none,
    }

/// The `Term.con` half of `nat_value_of`: a resolved `Nat.zero` is 0 and a
/// resolved `Nat.succ n` is `n + 1`.
///
/// The check is TYPE-directed, not name-directed: scope registers a
/// constructor under its BARE name (`whnf_con_head`'s note), so a resolved
/// chain's heads read `succ`/`zero`, and a bare `succ` alone could be any
/// type's. `Con.typ_name` says which inductive the constructor belongs to,
/// and only `Nat`'s count. `Con.args` holds an `Option Term` per field
/// (`None` for an erased/phantom one), so a `Nat` constructor's field must
/// be present.
#[terminating]
def nat_con_value (cname : String) (typ_name : String) (args : List (Option Term)) : Option I64 :=
    if is_nat_type_name typ_name then
        if is_ctor_name cname "zero" then
            match args {
                List.empty => Option.some 0,
                List.cons _ _ => Option.none,
            }
        else if is_ctor_name cname "succ" then
            match args {
                List.cons hd rest =>
                    match rest {
                        List.empty =>
                            match hd {
                                Option.some a =>
                                    match nat_value_of a {
                                        Option.some n => Option.some (I64.add n 1),
                                        Option.none => Option.none,
                                    },
                                Option.none => Option.none,
                            },
                        List.cons _ _ => Option.none,
                    },
                List.empty => Option.none,
            }
        else Option.none
    else Option.none

/// Is `name` (`Nat`, `prelude::Nat`, ...) the `Nat` type? Shared with
/// `lang/typecheck/proof.mo`, which has the same question about a proof
/// domain's index/bound head.
pub def is_nat_type_name (name : String) : Bool :=
    String.beq name "Nat"
        || String.ends_with name "::Nat"
        || String.ends_with name ".Nat"

/// Is `name` this `Nat` constructor -- bare (`succ`, how scope registers
/// it) or dotted? A type check keeps a same-named constructor of another
/// type out; `nat_value_of`'s VAR arm already keys on the dotted spelling
/// the rewrite writes, so both shapes are accepted here.
def is_ctor_name (name : String) (ctor : String) : Bool :=
    String.beq name ctor
        || String.ends_with name (String.concat "." ctor)
        || String.ends_with name (String.concat "::" ctor)

/// The simple name a constructor-application head spells, peeled of `ctx`.
def chain_head_name (t : Term) : Option String :=
    match term_peel t {
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => Option.some (show_identifier id),
                DebugName.unnamed => Option.none,
            },
        _ => Option.none,
    }

/// `name` is `Nat`'s constructor `ctor` (`zero` / `succ`), bare, dotted, or
/// module-qualified -- never another type's same-named constructor.
def is_nat_ctor_name (name : String) (ctor : String) : Bool :=
    let qualified : String := String.concat "Nat." ctor in
    String.beq name qualified
        || String.ends_with name (String.concat "." qualified)
        || String.ends_with name (String.concat "::" qualified)

/// Reduce a LITERAL `Nat` arithmetic application in ONE step, independent of
/// which body the def has.
///
/// `whnf` otherwise reaches `Nat.sub 4 2` by delta-unfolding `Nat.sub` and
/// walking its Peano body through the `match`/iota machinery. That works
/// only while the body IS the Peano recursion, and it costs O(n) fuel per
/// limb of every literal involved (`whnf_fuel` is 64, so a bound past ~20
/// stops reducing mid-way -- which is why a large `Slice` index used to be
/// unprovable).
///
/// A body that DELEGATES to another representation would not reduce at all --
/// and that is what `Nat.add` was from 2026-12-11 to 2026-12-16 (`nat_of_big
/// (BigNat.add …)`, made the default in `e9824fea`), which took `monad check
/// proofs` red (ISSUE-19 in `plans/type-system/type-system-program.md`). `Nat`'s
/// Peano bodies are the definition unconditionally again, so this step is a FAST
/// PATH over a definition that already reduces rather than the only thing keeping
/// literal `Nat` arithmetic decidable. It stays because the fuel argument above
/// is independent of which body is written: this step is what makes a bound past
/// ~20 provable in one whnf rather than 64 steps.
///
/// This is the Lean `NatLit` step: a literal operation on literals is
/// computed here, in one shot, whatever `Nat.sub` happens to be defined as.
/// The recogniser is by NAME and arity: `Nat.add`/`Nat.sub`/`Nat.mul`
/// applied to two small literals. It fires only where the result is a
/// concrete number; anything else (a variable bound, a symbolic index)
/// falls through to the ordinary delta path. `Nat.min` is deliberately not
/// here -- it is not a `NatBinOp`, and adding one would mean a fourth arm
/// in `nat_binop_literal` for a case nothing in the corpus needs yet.
///
/// Returns `Option.none` when the application is not such a call, and
/// `Option.some` with the literal chain when it is -- including `0`, which
/// is `Nat.zero`.
pub def nat_literal_reduce_app (t : Term) : Option Term :=
    match term_peel t {
        Term.app f b =>
            match small_nat_literal b {
                Option.none => Option.none,
                Option.some nb =>
                    match term_peel f {
                        Term.app head a =>
                            match small_nat_literal a {
                                Option.none => Option.none,
                                Option.some na =>
                                    match nat_binop_name head {
                                        Option.some op => nat_binop_literal op na nb,
                                        Option.none => Option.none,
                                    },
                            },
                        _ => Option.none,
                    },
            },
        _ => Option.none,
    }

/// The binary `Nat` operations this step computes. Compared by simple name
/// (`add`, `Nat.add`, `prelude::Nat.add`).
pub type NatBinOp {
    nat_add,
    nat_sub,
    nat_mul,
}

def nat_binop_name (head : Term) : Option NatBinOp :=
    match term_peel head {
        Term.var idx dbg =>
            if I64.beq idx sentinel then
                match dbg {
                    DebugName.named nid => nat_binop_of_string (show_identifier nid),
                    DebugName.unnamed => Option.none,
                }
            else Option.none,
        _ => Option.none,
    }

def nat_binop_of_string (name : String) : Option NatBinOp :=
    if nat_name_matches name "add" then Option.some NatBinOp.nat_add
    else if nat_name_matches name "sub" then Option.some NatBinOp.nat_sub
    else if nat_name_matches name "mul" then Option.some NatBinOp.nat_mul
    else Option.none

/// `name` is `Nat`'s operation `op`, bare or qualified.
def nat_name_matches (name : String) (op : String) : Bool :=
    let qualified : String := String.concat "Nat." op in
    String.beq name qualified
        || String.ends_with name (String.concat "." qualified)
        || String.ends_with name (String.concat "::" qualified)

/// Compute the literal result. `sub` saturates at zero, matching the Peano
/// body's own behaviour, so the two agree wherever both can run.
def nat_binop_literal (op : NatBinOp) (a : I64) (b : I64) : Option Term :=
    match op {
        NatBinOp.nat_add => Option.some (nat_literal_term (I64.add a b)),
        NatBinOp.nat_sub =>
            if I64.lt a b then Option.some (nat_literal_term 0)
            else Option.some (nat_literal_term (I64.sub a b)),
        NatBinOp.nat_mul => Option.some (nat_literal_term (I64.mul a b)),
    }

/// The single literal-`Nat` rewrite `whnf` applies before its main match:
/// `Nat.of_i64 n` to its unary chain, or a literal `Nat.add`/`sub`/`mul` to
/// its result.
///
/// One entry point rather than two chained `match`es at the call site: the
/// caller is `whnf_go`, whose body is already deeply nested, and a second
/// `match` there pushed its arms past 120 columns the moment the formatter
/// re-indented them (the style ratchet's `lines_over_120` caught exactly
/// that). Keeping the nesting here costs nothing and keeps the call site a
/// single `match` -- the same shape it had before.
///
/// Order matters in one direction only: the arithmetic case is checked
/// first because `Nat.of_i64 n` is not itself a literal *application*, so
/// the two cannot both match.
pub def nat_literal_whnf_step (t : Term) : Option Term :=
    match nat_literal_reduce_app t {
        Option.some reduced => Option.some reduced,
        Option.none => nat_of_i64_unary_app t,
    }
