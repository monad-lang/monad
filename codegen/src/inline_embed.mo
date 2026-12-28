/// Guarded body embedding for `#[inline]` defs -- allocation-free primitives
/// plan, M3 (plans/implementations/2026-12-26-inline-primitives-and-static-dispatch.md,
/// option A2), behind the MONAD_INLINE flag (default off: byte-identical IR
/// when unset).
///
/// At a call site whose spine head is a statically-known global ref to an
/// `#[inline]` def, applied to exactly the def's leading-lam arity, the call
/// is replaced by the def's body interleaved with the args as a let-chain:
/// `f a b` becomes `app (lam p1 (app (lam p2 B) b)) a`. The emitter compiles
/// every immediately-applied lambda as a plain local binding in the current
/// function (`try_compile_let_beta_db`, codegen/src/emit.mo), so the body runs
/// inline: no call, no closure, each argument evaluated exactly once, in
/// order. The let-chain shape (not a plain head swap) is required because the
/// let-beta case fires only when an app's `fun` is directly a `Term.lam`; a
/// head-swapped spine flattens to a lam-headed spine, which the emitter lifts
/// to a closure -- the opposite of the goal.
///
/// Guards -- each skips the site, keeping the original term exactly:
/// * Full application only (supplied args == leading-lam count).
///   Under-application keeps the partial-apply closure; over-application
///   embeds at the exact-arity prefix and applies the rest to the result.
/// * Name collision: the emitter resolves locals BY NAME and a let-binding
///   stays in the returned context, so an embedded binder colliding with any
///   binder of the enclosing def would shadow that local for later siblings
///   (measured pre-existing miscompile: `I64.add (let x := 1 in x) x` prints
///   2, not 11). A site is skipped when any binder name in the callee's body
///   collides with any binder name in the caller's body. Global refs are
///   module-qualified while locals are bare, so globals cannot collide.
/// * Non-recursive: a def whose body references its own name is excluded
///   (embedded copies are never re-walked, so embedding cannot loop, but the
///   plan restricts A2 to non-recursive defs and unrolling recursive sites
///   would grow code and interact with TCO).
/// * Size cap (INLINE_MAX_NODES), no body (native/extern), no constraints.
/// * One level only: the table holds original bodies and embedded copies are
///   not re-walked, so transitive embedding cannot multiply code.
use lang::checked {Checked.Decl, Checked.Def}
use lang::types {
    Attribute, Binder, DebugName, Elim, FieldPattern, FieldPatternEntry, Identifier, Literal,
    Location, MatchCase, Minor, StructLitField, Term, TypeConstraint, binder_name,
}
use lang::typecheck::traverse {term_map_children}
use lib::attrs {find_attr_args}
use lib::decls {def_name_str, extract_defs}
use lib::free_names {collect_referenced_names}
use lib::kernel::mono {has_no_body, id_text, spine_args_of, spine_head_of}
use lib::symbols {ref_symbol_name}
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use std::list {List.any}
use std::map {HashMap}
open IO {get_env}

/// Bodies over this many term nodes are not embedded (the plan's "below a
/// size threshold"). Tunable; measured impact belongs in the plan file.
def INLINE_MAX_NODES : I64 := 256

/// One leading-lam level of an inline def's body, with the source-position
/// wrappers that preceded it (preserved so embedded code keeps the callee's
/// line attribution in debug builds).
struct LamLevel {
    ctxs : List Location,
    binder : Binder,
    typ : Term,
}

/// An embeddable def: its peeled leading-lam chain (outermost first), the
/// innermost rest, and every binder name in its original body (the
/// name-collision guard's callee side).
struct InlineEntry {
    levels : List LamLevel,
    rest : Term,
    binders : List String,
}

/// Binder names plus node count from one walk -- the size cap and the
/// collision guard share the traversal so the child coverage cannot drift.
struct TermInfo {
    binders : List String,
    nodes : I64,
}

def term_info_zero : TermInfo := TermInfo.mk List.empty 0

def rev {A : Type} (xs : List A) : List A := rev_go xs List.empty

#[partial]
def rev_go {A : Type} (xs : List A) (acc : List A) : List A := match xs {
    List.empty => acc,
    List.cons h rest => rev_go rest (List.cons h acc),
}

/// Fold source-position wrappers back around a term. `ctxs` is in the
/// cons-order `peel_go` accumulated (innermost last), which is exactly the
/// order a left fold needs to rebuild the original nesting.
def rewrap (ctxs : List Location) (t : Term) : Term := match ctxs {
    List.empty => t,
    List.cons loc rest => rewrap rest (Term.ctx loc t),
}

/// Peel a body's leading-lam chain (through `Term.ctx` wrappers) into levels
/// (innermost first) plus the innermost rest, rewrapping any wrappers that
/// preceded a non-lam rest.
#[partial]
def peel_go (t : Term) (ctxs : List Location) (acc : List LamLevel) : Pair (List LamLevel) Term := match t {
    Term.ctx loc inner => peel_go inner (List.cons loc ctxs) acc,
    Term.lam b typ body => peel_go body List.empty (List.cons (LamLevel.mk ctxs b typ) acc),
    _ => Pair.pair acc (rewrap ctxs t),
}

/// Levels outermost first, plus the innermost rest.
def peel_chain (t : Term) : Pair (List LamLevel) Term := match peel_go t List.empty List.empty {
    Pair.pair levels rest => Pair.pair (rev levels) rest,
}

def cons_binder_info (b : Binder) (acc : TermInfo) : TermInfo := match binder_name b {
    DebugName.named id => TermInfo.mk (List.cons (id_text id) acc.binders) acc.nodes,
    DebugName.unnamed => acc,
}

#[partial]
def cons_identifiers (ids : List Identifier) (acc : TermInfo) : TermInfo := match ids {
    List.empty => acc,
    List.cons id rest => cons_identifiers rest (TermInfo.mk (List.cons (id_text id) acc.binders) acc.nodes),
}

#[partial]
def cons_field_entries (entries : List FieldPatternEntry) (acc : TermInfo) : TermInfo := match entries {
    List.empty => acc,
    List.cons e rest => cons_field_entries rest (TermInfo.mk (List.cons (id_text e.binder) acc.binders) acc.nodes),
}

def cons_field_pattern (fp : FieldPattern) (acc : TermInfo) : TermInfo := cons_field_entries fp.fields acc

#[partial]
def term_info_opt (acc : TermInfo) (t : Option Term) : TermInfo := match t {
    Option.none => acc,
    Option.some inner => term_info inner acc,
}

#[partial]
def term_info_opt_args (args : List (Option Term)) (acc : TermInfo) : TermInfo := match args {
    List.empty => acc,
    List.cons h rest => term_info_opt_args rest (term_info_opt acc h),
}

#[partial]
def term_info_terms (ts : List Term) (acc : TermInfo) : TermInfo := match ts {
    List.empty => acc,
    List.cons h rest => term_info_terms rest (term_info h acc),
}

#[partial]
def term_info_fields (fields : List StructLitField) (acc : TermInfo) : TermInfo := match fields {
    List.empty => acc,
    List.cons fld rest => term_info_fields rest (term_info fld.value acc),
}

#[partial]
def term_info_case (c : MatchCase) (acc : TermInfo) : TermInfo :=
    let acc1 := cons_identifiers c.args acc in
    let acc2 := match c.field_pattern {
        Option.none => acc1,
        Option.some fp => cons_field_pattern fp acc1,
    } in
    term_info c.body acc2

#[partial]
def term_info_cases (cases : List MatchCase) (acc : TermInfo) : TermInfo := match cases {
    List.empty => acc,
    List.cons c rest => term_info_cases rest (term_info_case c acc),
}

#[partial]
def term_info_minors (ms : List Minor) (acc : TermInfo) : TermInfo := match ms {
    List.empty => acc,
    List.cons m rest => match m {
        Minor.case body => term_info_minors rest (term_info body acc),
        Minor.impossible => term_info_minors rest acc,
    },
}

#[partial]
def term_info_elim (e : Elim) (acc : TermInfo) : TermInfo :=
    let acc1 := term_info_terms e.params acc in
    let acc2 := term_info_terms e.indices acc1 in
    let acc3 := term_info e.motive acc2 in
    let acc4 := term_info_minors e.minors acc3 in
    term_info e.scrutinee acc4

#[partial]
def term_info_lit (l : Literal) (acc : TermInfo) : TermInfo := match l {
    Literal.str _v => acc,
    Literal.char _v => acc,
    Literal.num _n _s => acc,
    Literal.flt _t _s => acc,
    Literal.if_ a b c => term_info c (term_info b (term_info a acc)),
    Literal.match_ scrut cases => term_info_cases cases (term_info scrut acc),
    Literal.struct_lit fields type_name => term_info_opt (term_info_fields fields acc) type_name,
    Literal.struct_update base fields => term_info_fields fields (term_info base acc),
}

/// Every binder name plus the node count, in one walk. Mirroring
/// `term_map_children`'s child coverage (types included) so no binder shape
/// the emitter could resolve by name is missed.
#[partial]
def term_info (t : Term) (acc : TermInfo) : TermInfo :=
    let acc1 := TermInfo.mk acc.binders (acc.nodes + 1) in
    match t {
        Term.var _i _d => acc1,
        Term.var_macro _i _d => acc1,
        Term.lam b typ body => term_info body (term_info typ (cons_binder_info b acc1)),
        Term.pi b arg ret => term_info ret (term_info arg (cons_binder_info b acc1)),
        Term.app f a => term_info a (term_info f acc1),
        Term.lit l => term_info_lit l acc1,
        Term.ntv n => term_info_opt_args n.args acc1,
        Term.con c => term_info_opt_args c.args acc1,
        Term.hole => acc1,
        Term.quote_ inner => term_info inner acc1,
        Term.ctx _loc inner => term_info inner acc1,
        Term.sort _l => acc1,
        Term.cubical c => term_info_terms c.args acc1,
        Term.elim e => term_info_elim e acc1,
        Term.proj _c _i target => term_info target acc1,
    }

def list_member (xs : List String) (x : String) : Bool := match xs {
    List.empty => false,
    List.cons h rest => if String.beq h x then true else list_member rest x,
}

def names_intersect (xs : List String) (ys : List String) : Bool := match xs {
    List.empty => false,
    List.cons h rest => if list_member ys h then true else names_intersect rest ys,
}

def has_inline_attr (attrs : List Attribute) : Bool := match find_attr_args "inline" attrs {
    Option.some _args => true,
    Option.none => false,
}

def eligible_constraints (cs : List TypeConstraint) : Bool := match cs {
    List.empty => true,
    List.cons _c _rest => false,
}

def self_references (name : String) (body : Term) : Bool :=
    List.any (fn n => String.beq n name) (collect_referenced_names body List.empty)

def eligible_entry (d : Checked.Def) : Option (Pair String InlineEntry) := match d {
    Checked.Def.mk { term, constraints, attrs, .. } =>
        if has_inline_attr attrs && eligible_constraints constraints && Bool.not (has_no_body d) && Bool.not (self_references (def_name_str d) term)
        then
            let info := term_info term term_info_zero in
            if I64.gt info.nodes INLINE_MAX_NODES
            then Option.none
            else match peel_chain term {
                Pair.pair levels rest =>
                    if I64.lt (List.length levels) 1
                    then Option.none
                    else Option.some (Pair.pair (def_name_str d) (InlineEntry.mk levels rest info.binders)),
            }
        else Option.none,
}

#[partial]
def eligible_entries (defs : List Checked.Def) (acc : List (Pair String InlineEntry)) : List (Pair String InlineEntry) := match defs {
    List.empty => acc,
    List.cons d rest => match eligible_entry d {
        Option.some e => eligible_entries rest (List.cons e acc),
        Option.none => eligible_entries rest acc,
    },
}

#[partial]
def insert_entries (entries : List (Pair String InlineEntry)) (acc : HashMap String InlineEntry) : HashMap String InlineEntry := match entries {
    List.empty => acc,
    List.cons e rest => match e {
        Pair.pair name entry => insert_entries rest (str_map_insert name entry acc),
    },
}

/// Rebuild the call as a let-chain: fold the peeled levels and the args
/// together from the inside out, so every app's `fun` is directly a
/// `Term.lam` and the emitter's let-beta case fires at each level.
#[partial]
def build_go (levels : List LamLevel) (args : List Term) (acc : Term) : Term := match levels {
    List.empty => acc,
    List.cons lv rest_levels => match args {
        List.empty => acc,
        List.cons a rest_args =>
            let node := Term.app (Term.lam lv.binder lv.typ acc) a in
            build_go rest_levels rest_args (rewrap lv.ctxs node),
    },
}

def build_embed (levels : List LamLevel) (args : List Term) (rest : Term) : Term :=
    build_go (rev levels) (rev args) rest

def try_embed_named (table : HashMap String InlineEntry) (own : List String) (t : Term) (name : String) : Term :=
    match str_map_lookup name table {
        Option.none => t,
        Option.some e =>
            let args := spine_args_of t in
            if I64.beq (List.length args) (List.length e.levels)
            then if names_intersect e.binders own
                then t
                else build_embed e.levels args e.rest
            else t,
    }

/// One candidate node, after its children have been walked. The head must be
/// a global ref (negative sentinel index, module-qualified name -- locals are
/// bare, so a qualified name cannot be a local) naming an eligible def.
def try_embed (table : HashMap String InlineEntry) (own : List String) (t : Term) : Term := match t {
    Term.ctx loc inner => Term.ctx loc (try_embed table own inner),
    Term.app _f _a =>
        match spine_head_of t {
            Term.var idx dbg =>
                if I64.lt idx 0
                then match dbg {
                    DebugName.named id =>
                        let name := ref_symbol_name id in
                        if String.contains name "::"
                        then try_embed_named table own t name
                        else t,
                    DebugName.unnamed => t,
                }
                else t,
            _ => t,
        },
    _ => t,
}

/// Post-order: children embed first, then the node itself. Embedded copies
/// come from the table's ORIGINAL bodies and are never re-walked, which is
/// what bounds the rewrite to one level.
#[partial]
def embed_walk (table : HashMap String InlineEntry) (own : List String) (t : Term) : Term :=
    try_embed table own (term_map_children (embed_walk table own) t)

def embed_decl (table : HashMap String InlineEntry) (d : Checked.Decl) : Checked.Decl := match d {
    Checked.Decl.def_cd def_ => match def_ {
        Checked.Def.mk { name, typ, term, constraints, attrs, vis, params } =>
            let info := term_info term term_info_zero in
            Checked.Decl.def_cd (Checked.Def.mk name typ (embed_walk table info.binders term) constraints attrs vis params),
    },
    _ => d,
}

def embed_decls (decl_list : List Checked.Decl) : List Checked.Decl :=
    let entries := eligible_entries (extract_defs decl_list) List.empty in
    match entries {
        List.empty => decl_list,
        List.cons _h _t => List.map (embed_decl (insert_entries entries str_map_empty)) decl_list,
    }

/// The flag entry point wired into the build and test drivers. Unset means
/// the decl list goes through untouched.
pub def maybe_embed_inline (decl_list : List Checked.Decl) : IO (List Checked.Decl) := do {
    let v <- get_env "MONAD_INLINE";
    match v {
        Option.none => return decl_list,
        Option.some _ => return embed_decls decl_list,
    }
}
