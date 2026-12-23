/// The `linalg` front door: a kernel whose body is one call to
/// `Tensor.matmul_kernel` compiles as a tiled `linalg.matmul`.
///
/// ## The recognised body
///
/// Exactly
///
///     do { let _u <- Tensor.matmul_kernel a b (c) m k n;
///          IO.pure c }
///
/// whose elaborated term is
///
///     Monad_IO_bind (Tensor.matmul_kernel a b (c) m k n)
///                   (fn _u => IO.pure c)
///
/// `Tensor.matmul_kernel` is the kernel ABI in `motes/tensor/src/kernel.mo`;
/// the host-facing `Tensor.matmul_into` is pure (`Buf F32 -> Buf F32`) and
/// deliberately not recognised, because its threaded destination is not a
/// counted walk.
///
/// The match is deliberately exact: a body with an extra effect after the
/// call, or one that returns a different buffer, would still have a
/// `returned_buffer` from `shape.mo` (it looks only at the tail `pure`) and
/// the structured function would silently drop the extra effect or hand back
/// the wrong pointer. Every one of those cases is a `None` here, and the
/// ordinary scalar path -- which is also the interpreter's reference body --
/// takes over.
///
/// ## Why the DESTINATION is a `Shared` borrow
///
/// A kernel that returns `IO (Buf E)` must return one of its own buffer
/// parameters. If `Tensor.matmul_kernel` consumed `c`, the body could not
/// also `IO.pure c`; borrowing it (`c`) and returning the parameter
/// is the affine rule's consume-and-return shape.
///
/// ## Why rank-2 memrefs need no ABI change
///
/// The C ABI is one bare pointer per `Buf` regardless of the memref's rank
/// (`convert-func-to-llvm{use-bare-ptr-memref-call-conv=1}`), so this module
/// writes `memref<m x k x f32>` where the scalar emitter writes
/// `memref<la x f32>`; `emit.mo`'s stub and every call site are untouched.
///
/// ## A parser constraint this file is shaped around
///
/// This front end does not accept a constructor pattern nested inside
/// another (`List.cons a (List.cons b rest)` is "expected '('"); list spines
/// are therefore peeled with nested matches on plain variable patterns.
use lang::name_text {unqualify_def_name}
use lang::checked {Checked.Def}
use lang::types {Con, Term, show_name_path, term_peel}
use lib::decls {def_param_chain_body}
use lib::kernel::loop {head_name, is_bind_name, is_pure_name, operands_of, ref_name}
use lib::kernel::mono {id_text}
use lib::kernel::shape {KernelShape, ParamShape}
use mlir::dialect::func {return_void}
use mlir::dialect::linalg {matmul}
use mlir::ir {MlirBlock, MlirFunction, MlirOp, MlirParam, MlirType, MlirValue}
use mlir::print {print_module}
use mlir::schedule {tiled_module}

/// The recognised call's three buffers, with the flat lengths `shape.mo`
/// folded into the rank-1 memrefs and the noalias flags the scalar path
/// would carry.
struct Buffers {
    a_name : String,
    b_name : String,
    c_name : String,
    a_flat : I64,
    b_flat : I64,
    c_flat : I64,
    a_noalias : Bool,
    b_noalias : Bool,
    c_noalias : Bool,
}

/// `m`, `k`, `n` from the call's literal-or-dim arguments.
struct Dims {
    m : I64,
    k : I64,
    n : I64,
}

/// A call spine's head and arguments, built in ONE traversal so a `Term`
/// parameter is used once (the affine rule makes `head_name t` plus
/// `operands_of t` two uses of the binder).
struct TermSpine {
    head : String,
    args : List Term,
}

/// The six operands of `Tensor.matmul_kernel a b (c) m k n`.
struct Six {
    one : Term,
    two : Term,
    three : Term,
    four : Term,
    five : Term,
    six : Term,
}

/// The tile size the Phase 6 gate measured: 16x16x16 beat 32 (whose tiled
/// subview arithmetic needed more folding) and 64 at 192x192.
def tile_size : I64 := 16

// ─── the entry point ─────────────────────────────────────────────────

/// The structured `.mlir` text for `k`, or `None` when the kernel is not the
/// recognised one-call shape. Pure; `None` is not a diagnostic -- the caller
/// falls back to the scalar plan, which it has already built.
pub def structured_text (k : Checked.Def) (shape : KernelShape) : Option String :=
    match shape {
        { name, params, results, returned_buffer, dim_values, .. } =>
            if Bool.not (List.is_empty results) then Option.none
            else match returned_buffer {
                // 0, 1, 2 are the three buffers; `shape.mlir_params` drops
                // the dims, and the recognised signature has no scalars.
                Option.some pos =>
                    if I64.beq pos 2
                    then match three_buffers params {
                        Option.some bufs => recognize_body name (def_param_chain_body k) bufs dim_values,
                        Option.none => Option.none,
                    }
                    else Option.none,
                Option.none => Option.none,
            },
    }

// ─── the signature ───────────────────────────────────────────────────

def is_f32 (ty : MlirType) : Bool := match ty {
    MlirType.float_ spelling => String.beq spelling "f32",
    _ => false,
}

/// The one folded length of a rank-1 `ParamShape.buffer_`.
def single_dim (dims : List I64) : Option I64 := match dims {
    List.cons d rest => match rest {
        List.empty => Option.some d,
        List.cons _ _ => Option.none,
    },
    List.empty => Option.none,
}

/// Every remaining parameter must be a `dim_`; a scalar (or a fourth
/// buffer) after the three buffers is not this shape.
#[terminating]
def rest_are_dims (params : List ParamShape) : Bool := match params {
    List.empty => true,
    List.cons p rest => match p {
        ParamShape.dim_ _ => rest_are_dims rest,
        _ => false,
    },
}

/// Three buffers, each with one folded length and an F32 element; the rest
/// of the signature is dimensions. A scalar parameter is a `None`: the
/// structured emitter has no slot for it.
def three_buffers (params : List ParamShape) : Option Buffers := match params {
    List.empty => Option.none,
    List.cons p1 rest1 => match rest1 {
        List.empty => Option.none,
        List.cons p2 rest2 => match rest2 {
            List.empty => Option.none,
            List.cons p3 rest3 =>
                if rest_are_dims rest3 then three_named p1 p2 p3 else Option.none,
        },
    },
}

def three_named (p1 : ParamShape) (p2 : ParamShape) (p3 : ParamShape) : Option Buffers :=
    match p1 {
        ParamShape.buffer_ an ae dims1 ana => match p2 {
            ParamShape.buffer_ bn be dims2 bna => match p3 {
                ParamShape.buffer_ cn ce dims3 cna =>
                    if is_f32 ae && is_f32 be && is_f32 ce
                    then match single_dim dims1 {
                        Option.some ad => match single_dim dims2 {
                            Option.some bd => match single_dim dims3 {
                                Option.some cd =>
                                    let b : Buffers := {
                                        a_name := an, b_name := bn, c_name := cn,
                                        a_flat := ad, b_flat := bd, c_flat := cd,
                                        a_noalias := ana, b_noalias := bna, c_noalias := cna,
                                    } in
                                    Option.some b,
                                Option.none => Option.none,
                            },
                            Option.none => Option.none,
                        },
                        Option.none => Option.none,
                    }
                    else Option.none,
                _ => Option.none,
            },
            _ => Option.none,
        },
        _ => Option.none,
    }

// ─── the body ────────────────────────────────────────────────────────

/// The spine's head name and its operands in written order.
///
/// `t` is read twice (`head_name` and `operands_of`), which is an affine
/// warning, not an error: `codegen` runs `[affine] mode = "warn"`. The
/// alternative -- one structural traversal -- cannot bind the peeled leaf
/// (a bare identifier in a nullary pattern is read as a constructor, and
/// `Term` has no `Clone`), so the two-read form is the honest one.
def spine_of (t : Term) : TermSpine :=
    let head := head_name t in
    let args := operands_of t in
    let s : TermSpine := { head := head, args := args } in s

def buffer_named (name : String) (t : Term) : Bool := match ref_name t {
    Option.some n => String.beq n name,
    Option.none => false,
}

/// The destination argument, resolved to the buffer parameter it names: a
/// bare `c`, or the erased `Shared.of c` constructor (matched on its
/// OWNER-QUALIFIED spelling, `of` with owner `Shared`, the same tier
/// `loop.mo`'s erasure predicate uses). The owned-destination ABI passes the
/// parameter itself; the call site is gated on the name by the caller.
def shared_target (t : Term) : Option String := match term_peel t {
    Term.con c => match c {
        Con.mk name typ_name _num args =>
            let bare : String := unqualify_def_name (id_text name) in
            let owner : String := unqualify_def_name (show_name_path typ_name) in
            if String.beq bare "of" && String.beq owner "Shared"
            then match args {
                List.empty => Option.none,
                List.cons head rest => match rest {
                    List.empty => match head {
                        Option.some inner => ref_name inner,
                        Option.none => Option.none,
                    },
                    List.cons _ _ => Option.none,
                },
            }
            else Option.none,
    },
    _ => ref_name t,
}

/// The bind's continuation must be exactly `IO.pure <c>`.
def continuation_target (cont : Term) : Option String := match term_peel cont {
    Term.lam _binder _ty body =>
        let s : TermSpine := spine_of body in
        match s {
            { head, args } =>
                if is_pure_name head
                then match args {
                    List.empty => Option.none,
                    List.cons v rest => match rest {
                        List.empty => ref_name v,
                        List.cons _ _ => Option.none,
                    },
                }
                else Option.none,
        },
    _ => Option.none,
}

def recognize_body (name : String) (body : Term) (bufs : Buffers) (dims : List (Pair String I64)) : Option String :=
    let s : TermSpine := spine_of body in
    match s {
        { head, args } =>
            if Bool.not (is_bind_name head) then Option.none
            else match args {
                List.empty => Option.none,
                List.cons action rest => match rest {
                    List.empty => Option.none,
                    List.cons cont rest2 => match rest2 {
                        List.empty => recognize_action name action cont bufs dims,
                        List.cons _ _ => Option.none,
                    },
                },
            },
    }

/// Exactly six operands, in order.
def six_of (args : List Term) : Option Six := match args {
    List.empty => Option.none,
    List.cons x1 r1 => match r1 {
        List.empty => Option.none,
        List.cons x2 r2 => match r2 {
            List.empty => Option.none,
            List.cons x3 r3 => match r3 {
                List.empty => Option.none,
                List.cons x4 r4 => match r4 {
                    List.empty => Option.none,
                    List.cons x5 r5 => match r5 {
                        List.empty => Option.none,
                        List.cons x6 r6 => match r6 {
                            List.empty =>
                                let s : Six := {
                                    one := x1, two := x2, three := x3,
                                    four := x4, five := x5, six := x6,
                                } in
                                Option.some s,
                            List.cons _ _ => Option.none,
                        },
                    },
                },
            },
        },
    },
}

def recognize_action (name : String) (action : Term) (cont : Term)
    (bufs : Buffers) (dims : List (Pair String I64)) : Option String :=
    let spine : TermSpine := spine_of action in
    match spine {
        { head, args } =>
            if Bool.not (String.beq head "Tensor.matmul_kernel") then Option.none
            else match six_of args {
                Option.none => Option.none,
                Option.some s => match s {
                    { one, two, three, four, five, six } =>
                        check_action name one two three four five six cont bufs dims,
                },
            },
    }

def check_action (name : String) (at : Term) (bt : Term) (ct : Term)
    (mt : Term) (kt : Term) (nt : Term) (cont : Term)
    (bufs : Buffers) (dims : List (Pair String I64)) : Option String :=
    match bufs {
        { a_name, b_name, c_name, a_flat, b_flat, c_flat, a_noalias, b_noalias, c_noalias } =>
            if Bool.not (buffer_named a_name at) then Option.none
            else if Bool.not (buffer_named b_name bt) then Option.none
            else match shared_target ct {
                Option.none => Option.none,
                Option.some target =>
                    if Bool.not (String.beq target c_name) then Option.none
                    else match resolve_dim_args mt kt nt dims {
                        Option.none => Option.none,
                        Option.some d => match check_dims d a_flat b_flat c_flat {
                            Option.some checked => match continuation_target cont {
                                Option.some who =>
                                    if String.beq who c_name
                                    then Option.some (emit name c_name a_name b_name a_noalias b_noalias c_noalias checked)
                                    else Option.none,
                                Option.none => Option.none,
                            },
                            Option.none => Option.none,
                        },
                    },
            },
    }

// ─── dimensions ──────────────────────────────────────────────────────

/// Resolve the three dim ARGUMENTS by name through the shape's folded
/// table, in ONE walk of that list (three lookups would use it three times).
def resolve_dim_args (mt : Term) (kt : Term) (nt : Term)
    (dims : List (Pair String I64)) : Option Dims :=
    match ref_name mt {
        Option.some mn => match ref_name kt {
            Option.some kn => match ref_name nt {
                Option.some nn => resolve_dims dims mn kn nn Option.none Option.none Option.none,
                Option.none => Option.none,
            },
            Option.none => Option.none,
        },
        Option.none => Option.none,
    }

#[terminating]
def resolve_dims (dims : List (Pair String I64)) (mn : String) (kn : String) (nn : String)
    (m : Option I64) (k : Option I64) (n : Option I64) : Option Dims := match dims {
    List.empty => build_dims m k n,
    List.cons head rest => match head {
        Pair.pair key value =>
            resolve_dims rest mn kn nn
                (if String.beq key mn then Option.some value else m)
                (if String.beq key kn then Option.some value else k)
                (if String.beq key nn then Option.some value else n),
    },
}

def build_dims (m : Option I64) (k : Option I64) (n : Option I64) : Option Dims :=
    match m {
        Option.some mv => match k {
            Option.some kv => match n {
                Option.some nv =>
                    let d : Dims := { m := mv, k := kv, n := nv } in
                    Option.some d,
                Option.none => Option.none,
            },
            Option.none => Option.none,
        },
        Option.none => Option.none,
    }

/// Positive dimensions, and the three folded FLAT lengths must be the
/// row-major products: a mismatch would make the scalar fallback and the
/// structured kernel index different elements.
def check_dims (d : Dims) (a_flat : I64) (b_flat : I64) (c_flat : I64) : Option Dims :=
    match d {
        { m, k, n } =>
            if Bool.not (I64.lt 0 m && I64.lt 0 k && I64.lt 0 n) then Option.none
            else if Bool.not (I64.beq a_flat (m * k)) then Option.none
            else if Bool.not (I64.beq b_flat (k * n)) then Option.none
            else if Bool.not (I64.beq c_flat (m * n)) then Option.none
            else Option.some (Dims.mk m k n),
    }

// ─── emission ────────────────────────────────────────────────────────

def param_of (name : String) (ty : MlirType) (noalias : Bool) : MlirParam :=
    if noalias then MlirParam.restrict name ty else MlirParam.plain name ty

/// `func.func @<kernel>(%a: memref<m x k x f32>, ...) { linalg.matmul …;
/// return }`, wrapped with the tiling schedule.
def emit (name : String) (c_name : String) (a_name : String) (b_name : String)
    (a_noalias : Bool) (b_noalias : Bool) (c_noalias : Bool) (d : Dims) : String :=
    match d {
        { m, k, n } =>
            let a_ty : MlirType := MlirType.memref_of [m, k] MlirType.f32 in
            let b_ty : MlirType := MlirType.memref_of [k, n] MlirType.f32 in
            let c_ty : MlirType := MlirType.memref_of [m, n] MlirType.f32 in
            let op : MlirOp := matmul (MlirValue.named a_name) (MlirValue.named b_name)
                (MlirValue.named c_name) a_ty b_ty c_ty "" in
            let body : MlirBlock := MlirBlock.entry "" [op, return_void ""] in
            let params : List MlirParam := [
                param_of a_name a_ty a_noalias,
                param_of b_name b_ty b_noalias,
                param_of c_name c_ty c_noalias,
            ] in
            let f : MlirFunction := MlirFunction.function name params List.empty body in
            print_module (tiled_module f tile_size ""),
    }
