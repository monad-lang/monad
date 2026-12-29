/// The bytecode VM (plan Phase 4, increment 1).
///
/// Runs a `CbCompiled` script: the top chunk plus the function chunks
/// `cb_op_make_fn` refers to. Compilation is all-or-nothing per script
/// (compile.mo's rule), so every closure this machine meets carries a chunk
/// and no interpreted code ever calls a compiled one -- which is why this
/// module imports interp.mo one-way and never the reverse.
///
/// STACK SAFETY SHAPES THE WHOLE MODULE. The compiler rewrites a SELF-tail
/// call to a jump, but not a mutual one, so a loop that dispatched to
/// handlers which called back into it grew the host stack ~3 frames per
/// instruction and segfaulted at ~100K instructions (MEASURED: fib(30),
/// rc=139). The shape here instead: `cb_vm_loop` is the ONLY recursive def --
/// its single self-tail-call is the machine's entire recursion -- and every
/// handler RETURNS a `CbVmStep` (continue with this machine, or stop)
/// instead of calling back. A handler's frame is gone before the loop's
/// self-call reuses the loop frame, so the stack is constant per
/// instruction. Handlers are separate defs taking what they need as
/// parameters for a second reason too: a match binder may not be read twice
/// even when its type is `Copy`, and most handlers read their inputs more
/// than once.
///
/// Semantics mirror interp.mo def by def: the same lookup, assignment,
/// member, call and coercion helpers, the same error kinds, and the same
/// completion-value fold (`cb_op_keep` is `cb_keep_value`). Known
/// interpreter quirks are reproduced rather than fixed here -- `this_`
/// leaking across a call, a hoist overwriting a parameter binding -- so the
/// VM and the interpreter agree on every script; the divergences from Node
/// are recorded in the plan, not papered over in one engine.
use lib::ast {CbParam, CbPat, CbBinOp}
use lib::op {
    CbChunk, CbChunk.word_at, CbChunk.name_at, CbChunk.string_at,
    cb_op_halt, cb_op_const_undefined, cb_op_const_null, cb_op_const_true,
    cb_op_const_false, cb_op_const_num, cb_op_const_str, cb_op_load_name,
    cb_op_store_name, cb_op_bind, cb_op_hoist_var, cb_op_pop, cb_op_dup,
    cb_op_add, cb_op_sub, cb_op_mul, cb_op_div, cb_op_mod, cb_op_lt, cb_op_gt,
    cb_op_lte, cb_op_gte, cb_op_eq, cb_op_neq, cb_op_neg, cb_op_not,
    cb_op_jump, cb_op_jump_if_false, cb_op_jump_if_true, cb_op_jump_if_not_nullish,
    cb_op_get_prop, cb_op_get_prop_static, cb_op_set_prop, cb_op_set_prop_static,
    cb_op_call, cb_op_call_method, cb_op_make_fn, cb_op_return,
    cb_op_mark, cb_op_unmark, cb_op_unwind_jump,
    cb_op_enter_block, cb_op_leave_block, cb_op_inc, cb_op_dec,
    cb_op_make_array, cb_op_make_object, cb_op_strict_eq, cb_op_strict_ne,
    cb_op_keep,
}
use lib::value {
    CbVal, CbFn, cb_fn_compiled, cb_bool_of, cb_number, cb_object,
    CbVal.fn_chunk, CbVal.native_key, CbVal.is_undefined, CbVal.is_nullish,
}
use lib::error {CbSpan, CbError, CbErrorKind, CbError.render_message, cb_error}
use lib::realm {
    CbRealm, cb_realm_new, CbRealm.obj_proto, CbRealm.arr_proto, cb_array_from,
    cb_set_prop,
}
use lib::heap {CbStore, cb_env_bind, cb_heap_object, cb_heap_put, cb_env_parent}
use lib::coerce {cb_truthy}
use lib::interp {
    CbRun, CbValue, CbExit, CbLookup, cb_run_init, cb_lookup, cb_assign_name_write,
    cb_assign_existing, cb_env_child, cb_env_global, cb_throw_error, cb_call_values,
    cb_call_native, cb_binop, cb_member_read_name, cb_member_read_computed_at,
    cb_set_member, cb_to_number, cb_to_key, cb_this_of, cb_val_as_fn,
    cb_exit_ok, cb_exit_threw, cb_exit_fuel, cb_exit_broke,
    CbRun.store, CbRun.realm, CbRun.step, CbRun.with_store, CbRun.with_var_env,
    CbRun.with_this, CbRun.var_env,
}
use lib::compile {CbCompiled}

// ─── the machine state ───

/// A suspended caller: everything the loop needs to resume after a call
/// returns. `r` is the caller's run at the call, read for the `var` scope
/// the return restores.
pub struct CbFrame {
    chunk : CbChunk,
    pc : I64,
    env : I64,
    stack : List CbVal,
    /// The caller's loop marks, saved so a `return` from inside a callee
    /// loop cannot leave a stale mark for the caller's next break.
    marks : List (Pair I64 I64),
    r : CbRun,
}

pub instance Copy CbFrame {
    def copy (f : CbFrame) : Pair CbFrame CbFrame := Pair.pair f f
}

/// The machine: the current run (realm, store, fuel, `var` scope, `this`),
/// the current environment, chunk and program counter, the value stack, the
/// suspended callers, and the script's function table.
pub struct CbVm {
    r : CbRun,
    env : I64,
    chunk : CbChunk,
    pc : I64,
    stack : List CbVal,
    /// Loop marks: (stack depth, env) pairs a break/continue unwinds to.
    /// Saved in the frame on call and restored on return, so each chunk's
    /// marks are its own.
    marks : List (Pair I64 I64),
    frames : List CbFrame,
    functions : List (Pair I64 CbChunk),
}

pub instance Copy CbVm {
    def copy (v : CbVm) : Pair CbVm CbVm := Pair.pair v v
}

/// How the machine stopped. The four answers line up with the interpreter's
/// `CbExit`, which the entry below builds.
pub type CbVmStop {
    /// `op_halt` at the top level, or a `return` with no caller: the
    /// script's completion value.
    cb_vm_done (value : CbVal) (r : CbRun),
    /// An uncaught throw. No compiled construct catches yet, so a throw
    /// unwinds straight past every frame.
    cb_vm_threw (value : CbVal) (r : CbRun),
    /// The host's fuel budget is gone: not catchable (plan §6.1, law J6).
    cb_vm_fuel (r : CbRun),
    /// An engine-level failure -- a bad operand or a stack underflow, both
    /// compiler bugs the VM reports loudly rather than answering around.
    cb_vm_trapped (msg : String) (r : CbRun),
}

pub instance Copy CbVmStop {
    def copy (s : CbVmStop) : Pair CbVmStop CbVmStop := Pair.pair s s
}

/// One instruction's outcome. Handlers answer this instead of calling back
/// into the loop -- that inversion is what keeps the stack constant (see the
/// module header).
pub type CbVmStep {
    /// Continue with this machine.
    cb_vm_go (vm : CbVm),
    /// Stop with this answer.
    cb_vm_stop (stop : CbVmStop),
}

pub instance Copy CbVmStep {
    def copy (s : CbVmStep) : Pair CbVmStep CbVmStep := Pair.pair s s
}

// ─── stack and operand helpers ───

def cb_vm_push (vm : CbVm) (v : CbVal) : CbVm :=
    { vm with stack := List.cons v vm.stack }

/// Push the same value twice: `op_dup` and the assignment expressions that
/// duplicate before a consuming store.
def cb_vm_push2 (vm : CbVm) (v : CbVal) : CbVm :=
    cb_vm_push (cb_vm_push vm v) v

/// Pop the top, or `none` on underflow (a compiler bug the caller traps).
def cb_vm_pop (vm : CbVm) : Option (Pair CbVal CbVm) :=
    match vm.stack {
        List.empty => Option.none,
        List.cons v rest => Option.some (Pair.pair v { vm with stack := rest }),
    }

/// The word at `pc + off`, or `-1` past the end. `-1` is not an opcode and
/// not a valid table index, so a truncated stream traps loudly downstream.
def cb_vm_operand (vm : CbVm) (off : I64) : I64 :=
    match CbChunk.word_at vm.chunk (vm.pc + off) {
        Option.some w => w,
        Option.none => -1i64,
    }

/// The next instruction's pc: past the opcode and its `n` operand words.
def cb_vm_advance (vm : CbVm) (n : I64) : CbVm :=
    { vm with pc := vm.pc + 1i64 + n }

/// Pop `n` values, answering them in EVALUATION order (the first pushed
/// first): popping takes the top first and consing reverses that back.
#[terminating]
def cb_vm_pop_n (vm : CbVm) (n : I64) (acc : List CbVal) : Option (Pair (List CbVal) CbVm) :=
    if I64.lt n 1i64 then Option.some (Pair.pair acc vm)
    else
        match cb_vm_pop vm {
            Option.none => Option.none,
            Option.some p =>
                match p {
                    Pair.pair v vm1 => cb_vm_pop_n vm1 (n - 1i64) (List.cons v acc),
                },
        }

/// The function table entry `i`, or `none` past the end.
#[terminating]
def cb_vm_function_at (functions : List (Pair I64 CbChunk)) (i : I64) : Option CbChunk :=
    match functions {
        List.empty => Option.none,
        List.cons p rest =>
            match p {
                Pair.pair idx chunk =>
                    if I64.beq idx i then Option.some chunk
                    else cb_vm_function_at rest i,
            },
    }

/// The name an operand index refers to, or a trap message.
def cb_vm_name (vm : CbVm) (off : I64) : Result String String :=
    match CbChunk.name_at vm.chunk (cb_vm_operand vm off) {
        Option.none => Result.err "name index out of range",
        Option.some n => Result.ok n,
    }

/// The `var` scope: `CbRun.var_env` when a body claimed one, else `env` --
/// `cb_var_scope`'s rule.
def cb_vm_var_scope (vm : CbVm) : I64 :=
    if I64.lt (CbRun.var_env vm.r) 0i64 then vm.env else CbRun.var_env vm.r

/// The ReferenceError an ident read throws, as a thrown value plus the run
/// carrying it -- `cb_throw_error` answers a `CbValue`, and the VM wants the
/// pair to stop with.
def cb_vm_ref_error (vm : CbVm) (name : String) : Pair CbVal CbRun :=
    match cb_throw_error vm.r 4i64 "ReferenceError" (String.concat name " is not defined") {
        CbValue.cb_throw v r1 => Pair.pair v r1,
        _ => Pair.pair CbVal.cb_undefined vm.r,
    }

/// A throw unwinds: no compiled construct catches yet, so every frame is
/// discarded and the script answers threw.
def cb_vm_unwind (thrown : Pair CbVal CbRun) : CbVmStep :=
    match thrown {
        Pair.pair v r1 => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_threw v r1),
    }

/// Wrap an engine failure for a handler to return.
def cb_vm_trap (msg : String) (vm : CbVm) : CbVmStep :=
    CbVmStep.cb_vm_stop (CbVmStop.cb_vm_trapped msg vm.r)

// ─── the loop ───

/// One instruction per call. This is the machine's ONLY recursion: the self
/// call below is a self-tail-call, which the compiler rewrites to a jump.
/// Fuel is spent per instruction, which bounds every loop the bytecode can
/// express.
#[terminating]
def cb_vm_loop (vm : CbVm) : CbVmStop :=
    match CbRun.step vm.r {
        Option.none => CbVmStop.cb_vm_fuel vm.r,
        Option.some r1 =>
            match CbChunk.word_at vm.chunk vm.pc {
                Option.none => CbVmStop.cb_vm_trapped "pc past the end of the chunk" r1,
                Option.some w =>
                    match cb_vm_dispatch { vm with r := r1 } w {
                        CbVmStep.cb_vm_go vm2 => cb_vm_loop vm2,
                        CbVmStep.cb_vm_stop s => s,
                    },
            },
    }

#[terminating]
def cb_vm_dispatch (vm : CbVm) (w : I64) : CbVmStep :=
    if I64.beq w cb_op_halt then cb_vm_op_halt vm
    else if I64.beq w cb_op_const_undefined then
        CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm 0i64) CbVal.cb_undefined)
    else if I64.beq w cb_op_const_null then CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm 0i64) CbVal.cb_null)
    else if I64.beq w cb_op_const_true then CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm 0i64) (cb_bool_of true))
    else if I64.beq w cb_op_const_false then CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm 0i64) (cb_bool_of false))
    else if I64.beq w cb_op_const_num then cb_vm_op_const_num vm
    else if I64.beq w cb_op_const_str then cb_vm_op_const_str vm
    else if I64.beq w cb_op_load_name then cb_vm_op_load_name vm
    else if I64.beq w cb_op_store_name then cb_vm_op_store_name vm
    else if I64.beq w cb_op_bind then cb_vm_op_bind vm
    else if I64.beq w cb_op_hoist_var then cb_vm_op_hoist_var vm
    else if I64.beq w cb_op_pop then cb_vm_op_pop vm
    else if I64.beq w cb_op_dup then cb_vm_op_dup vm
    else if I64.beq w cb_op_add then cb_vm_op_binary vm CbBinOp.cb_bin_add
    else if I64.beq w cb_op_sub then cb_vm_op_binary vm CbBinOp.cb_bin_sub
    else if I64.beq w cb_op_mul then cb_vm_op_binary vm CbBinOp.cb_bin_mul
    else if I64.beq w cb_op_div then cb_vm_op_binary vm CbBinOp.cb_bin_div
    else if I64.beq w cb_op_mod then cb_vm_op_binary vm CbBinOp.cb_bin_mod
    else if I64.beq w cb_op_lt then cb_vm_op_binary vm CbBinOp.cb_bin_lt
    else if I64.beq w cb_op_gt then cb_vm_op_binary vm CbBinOp.cb_bin_gt
    else if I64.beq w cb_op_lte then cb_vm_op_binary vm CbBinOp.cb_bin_le
    else if I64.beq w cb_op_gte then cb_vm_op_binary vm CbBinOp.cb_bin_ge
    else if I64.beq w cb_op_eq then cb_vm_op_binary vm CbBinOp.cb_bin_eq
    else if I64.beq w cb_op_neq then cb_vm_op_binary vm CbBinOp.cb_bin_ne
    else if I64.beq w cb_op_strict_eq then cb_vm_op_binary vm CbBinOp.cb_bin_strict_eq
    else if I64.beq w cb_op_strict_ne then cb_vm_op_binary vm CbBinOp.cb_bin_strict_ne
    else if I64.beq w cb_op_neg then cb_vm_op_neg vm
    else if I64.beq w cb_op_not then cb_vm_op_not vm
    else if I64.beq w cb_op_jump then CbVmStep.cb_vm_go { vm with pc := cb_vm_operand vm 1i64 }
    else if I64.beq w cb_op_jump_if_false then cb_vm_op_jump_if vm 0i64
    else if I64.beq w cb_op_jump_if_true then cb_vm_op_jump_if vm 1i64
    else if I64.beq w cb_op_jump_if_not_nullish then cb_vm_op_jump_if vm 2i64
    else if I64.beq w cb_op_get_prop then cb_vm_op_get_prop vm
    else if I64.beq w cb_op_get_prop_static then cb_vm_op_get_prop_static vm
    else if I64.beq w cb_op_set_prop then cb_vm_op_set_prop vm
    else if I64.beq w cb_op_set_prop_static then cb_vm_op_set_prop_static vm
    else if I64.beq w cb_op_call then cb_vm_op_call vm
    else if I64.beq w cb_op_call_method then cb_vm_op_call_method vm
    else if I64.beq w cb_op_make_fn then cb_vm_op_make_fn vm
    else if I64.beq w cb_op_return then cb_vm_op_return vm
    else if I64.beq w cb_op_enter_block then cb_vm_op_enter_block vm
    else if I64.beq w cb_op_leave_block then cb_vm_op_leave_block vm
    else if I64.beq w cb_op_inc then cb_vm_op_update vm true
    else if I64.beq w cb_op_dec then cb_vm_op_update vm false
    else if I64.beq w cb_op_make_array then cb_vm_op_make_array vm
    else if I64.beq w cb_op_make_object then cb_vm_op_make_object vm
    else if I64.beq w cb_op_keep then cb_vm_op_keep vm
    else if I64.beq w cb_op_mark then cb_vm_op_mark vm
    else if I64.beq w cb_op_unmark then cb_vm_op_unmark vm
    else if I64.beq w cb_op_unwind_jump then cb_vm_op_unwind_jump vm
    else cb_vm_trap "unknown opcode" vm

// ─── constants ───

def cb_vm_op_const_num (vm : CbVm) : CbVmStep :=
    let bits : I64 := cb_vm_operand vm 1i64 in
    CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm 1i64) (cb_number (F64.of_bits bits)))

def cb_vm_op_const_str (vm : CbVm) : CbVmStep :=
    let idx : I64 := cb_vm_operand vm 1i64 in
    match CbChunk.string_at vm.chunk idx {
        Option.none => cb_vm_trap "string index out of range" vm,
        Option.some s => CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm 1i64) (CbVal.cb_str s)),
    }

// ─── names ───

def cb_vm_op_load_name (vm : CbVm) : CbVmStep :=
    match cb_vm_name vm 1i64 {
        Result.err msg => cb_vm_trap msg vm,
        Result.ok name => cb_vm_load vm name,
    }

def cb_vm_load (vm : CbVm) (name : String) : CbVmStep :=
    match cb_lookup vm.r vm.env name {
        CbLookup.cb_look_found v =>
            CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm 1i64) v),
        CbLookup.cb_look_tdz => cb_vm_unwind (cb_vm_ref_error vm name),
        CbLookup.cb_look_missing => cb_vm_unwind (cb_vm_ref_error vm name),
    }

def cb_vm_op_store_name (vm : CbVm) : CbVmStep :=
    match cb_vm_name vm 1i64 {
        Result.err msg => cb_vm_trap msg vm,
        Result.ok name =>
            match cb_vm_pop vm {
                Option.none => cb_vm_trap "stack underflow in store_name" vm,
                Option.some p =>
                    match p {
                        Pair.pair v vm1 => cb_vm_store vm1 name v,
                    },
            },
    }

/// The write itself. `op_store_name` CONSUMES the value -- a declaration
/// discards its initializer -- so nothing is pushed back; the assignment
/// expressions that need the value duplicate before the store (compile.mo).
def cb_vm_store (vm : CbVm) (name : String) (v : CbVal) : CbVmStep :=
    match cb_assign_name_write vm.r vm.env name v {
        CbValue.cb_value _ r1 => CbVmStep.cb_vm_go { vm with r := r1, pc := vm.pc + 2i64 },
        CbValue.cb_throw e r1 => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_threw e r1),
        CbValue.cb_halt r1 => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_fuel r1),
        CbValue.cb_broken err r1 =>
            CbVmStep.cb_vm_stop (CbVmStop.cb_vm_trapped (CbError.render_message err) r1),
    }

def cb_vm_op_bind (vm : CbVm) : CbVmStep :=
    match cb_vm_name vm 1i64 {
        Result.err msg => cb_vm_trap msg vm,
        Result.ok name =>
            match cb_vm_pop vm {
                Option.none => cb_vm_trap "stack underflow in bind" vm,
                Option.some p =>
                    match p {
                        Pair.pair v vm1 => cb_vm_bind vm1 name (cb_vm_operand vm 2i64) v,
                    },
            },
    }

/// Bind a popped value. Operand code 0 is a hoisted function or `var` and
/// binds in the `var` scope; 1 (`let`) and 2 (`const`) bind lexically in the
/// current environment -- the same split `cb_target_env` makes.
def cb_vm_bind (vm : CbVm) (name : String) (code : I64) (v : CbVal) : CbVmStep :=
    let target : I64 := if I64.beq code 0i64 then cb_vm_var_scope vm else vm.env in
    let r1 : CbRun := CbRun.with_store vm.r (cb_env_bind (CbRun.store vm.r) target name v) in
    CbVmStep.cb_vm_go { vm with r := r1, pc := vm.pc + 3i64 }

def cb_vm_op_hoist_var (vm : CbVm) : CbVmStep :=
    match cb_vm_name vm 1i64 {
        Result.err msg => cb_vm_trap msg vm,
        Result.ok name =>
            let r1 : CbRun :=
                CbRun.with_store vm.r
                    (cb_env_bind (CbRun.store vm.r) (cb_vm_var_scope vm) name CbVal.cb_undefined) in
            CbVmStep.cb_vm_go { vm with r := r1, pc := vm.pc + 2i64 },
    }

// ─── stack shuffles ───

def cb_vm_op_pop (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in pop" vm,
        Option.some p =>
            match p {
                Pair.pair _ vm1 => CbVmStep.cb_vm_go (cb_vm_advance vm1 0i64),
            },
    }

def cb_vm_op_dup (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in dup" vm,
        Option.some p =>
            match p {
                Pair.pair v vm1 => CbVmStep.cb_vm_go (cb_vm_push2 (cb_vm_advance vm1 0i64) v),
            },
    }

/// The completion fold: pop two and push `cb_keep_value` of them, lower
/// first -- the interpreter's `cb_exec_rest`.
def cb_vm_op_keep (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in keep" vm,
        Option.some p =>
            match p {
                Pair.pair v1 vm1 => cb_vm_keep_lower vm1 v1,
            },
    }

def cb_vm_keep_lower (vm : CbVm) (v1 : CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in keep" vm,
        Option.some p =>
            match p {
                Pair.pair v vm1 =>
                    let kept : CbVal := if CbVal.is_undefined v1 then v else v1 in
                    CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm1 0i64) kept),
            },
    }

// ─── operators ───

def cb_vm_op_binary (vm : CbVm) (bop : CbBinOp) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in binary op" vm,
        Option.some p =>
            match p {
                Pair.pair b vm1 => cb_vm_binary_right vm1 bop b,
            },
    }

def cb_vm_binary_right (vm : CbVm) (bop : CbBinOp) (b : CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in binary op" vm,
        Option.some p =>
            match p {
                Pair.pair a vm1 => cb_vm_binary_values vm1 bop a b,
            },
    }

/// Both operands are parameters here: the binop helper is the interpreter's
/// own, so coercion and error kinds match by construction. The span is
/// dummy -- the word stream carries no positions yet.
def cb_vm_binary_values (vm : CbVm) (bop : CbBinOp) (a : CbVal) (b : CbVal) : CbVmStep :=
    match cb_binop vm.r bop a b (CbSpan.zero 0i64) {
        CbValue.cb_value v r1 =>
            CbVmStep.cb_vm_go (cb_vm_push { vm with r := r1, pc := vm.pc + 1i64 } v),
        CbValue.cb_throw e r1 => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_threw e r1),
        CbValue.cb_halt r1 => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_fuel r1),
        CbValue.cb_broken err r1 =>
            CbVmStep.cb_vm_stop (CbVmStop.cb_vm_trapped (CbError.render_message err) r1),
    }

def cb_vm_op_neg (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in neg" vm,
        Option.some p =>
            match p {
                Pair.pair v vm1 => cb_vm_neg_value vm1 v,
            },
    }

def cb_vm_neg_value (vm : CbVm) (v : CbVal) : CbVmStep :=
    let n : CbVal := cb_number (F64.neg (cb_to_number vm.r v)) in
    CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm 0i64) n)

def cb_vm_op_not (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in not" vm,
        Option.some p =>
            match p {
                Pair.pair v vm1 =>
                    let b : CbVal := cb_bool_of (Bool.not (cb_truthy v)) in
                    CbVmStep.cb_vm_go (cb_vm_push (cb_vm_advance vm1 0i64) b),
            },
    }

// ─── jumps ───

/// The conditional jumps share one handler: `kind` 0 is jump-if-false, 1
/// jump-if-true, 2 jump-if-not-nullish. Each jumps when the KEPT left value
/// is the answer (`a && b` keeps `a` when falsy, `a || b` when truthy,
/// `a ?? b` when not nullish). The condition is POPPED either way --
/// compile.mo's short-circuit emits rely on that.
def cb_vm_op_jump_if (vm : CbVm) (kind : I64) : CbVmStep :=
    let target : I64 := cb_vm_operand vm 1i64 in
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in jump" vm,
        Option.some p =>
            match p {
                Pair.pair c vm1 => cb_vm_jump_test vm1 target kind c,
            },
    }

def cb_vm_jump_test (vm : CbVm) (target : I64) (kind : I64) (c : CbVal) : CbVmStep :=
    if cb_vm_jump_take kind c then CbVmStep.cb_vm_go { vm with pc := target }
    else CbVmStep.cb_vm_go (cb_vm_advance vm 1i64)

def cb_vm_jump_take (kind : I64) (c : CbVal) : Bool :=
    if I64.beq kind 0i64 then Bool.not (cb_truthy c)
    else if I64.beq kind 1i64 then cb_truthy c
    else Bool.not (CbVal.is_nullish c)

// ─── loop marks: break and continue ───

/// Push the loop mark: the stack depth and env a break/continue unwinds to.
def cb_vm_op_mark (vm : CbVm) : CbVmStep :=
    CbVmStep.cb_vm_go
        { vm with marks := List.cons (Pair.pair (List.length vm.stack) vm.env) vm.marks,
            pc := vm.pc + 1i64 }

/// Pop the loop mark at a loop's end label.
def cb_vm_op_unmark (vm : CbVm) : CbVmStep :=
    match vm.marks {
        List.empty => cb_vm_trap "unmark with no mark" vm,
        List.cons _ rest =>
            CbVmStep.cb_vm_go { vm with marks := rest, pc := vm.pc + 1i64 },
    }

/// `break`/`continue`: truncate the stack to the top mark's depth, restore
/// its env (a jump out of a block skips the block's `leave_block`), and
/// jump. The mark stays -- the `unmark` at the loop's end label pops it.
def cb_vm_op_unwind_jump (vm : CbVm) : CbVmStep :=
    let target : I64 := cb_vm_operand vm 1i64 in
    match vm.marks {
        List.empty => cb_vm_trap "unwind with no mark" vm,
        List.cons m _ =>
            match m {
                Pair.pair depth env =>
                    CbVmStep.cb_vm_go
                        { vm with stack := cb_vm_drop vm.stack (List.length vm.stack - depth),
                            env := env, pc := target },
            },
    }

/// Drop `n` values from the top of the stack; `n < 1` answers the stack
/// unchanged, so an over-deep mark is safe rather than a trap.
#[terminating]
def cb_vm_drop (stack : List CbVal) (n : I64) : List CbVal :=
    if I64.lt n 1i64 then stack
    else
        match stack {
            List.empty => List.empty,
            List.cons _ rest => cb_vm_drop rest (n - 1i64),
        }

// ─── members ───

def cb_vm_op_get_prop (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in get_prop" vm,
        Option.some p =>
            match p {
                Pair.pair k vm1 => cb_vm_get_prop_obj vm1 k,
            },
    }

def cb_vm_get_prop_obj (vm : CbVm) (k : CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in get_prop" vm,
        Option.some p =>
            match p {
                Pair.pair o vm1 => cb_vm_get_prop_values vm1 o k,
            },
    }

def cb_vm_get_prop_values (vm : CbVm) (o : CbVal) (k : CbVal) : CbVmStep :=
    cb_vm_member_answer vm (cb_member_read_computed_at vm.r o k) 0i64

def cb_vm_op_get_prop_static (vm : CbVm) : CbVmStep :=
    match cb_vm_name vm 1i64 {
        Result.err msg => cb_vm_trap msg vm,
        Result.ok name =>
            match cb_vm_pop vm {
                Option.none => cb_vm_trap "stack underflow in get_prop_static" vm,
                Option.some p =>
                    match p {
                        Pair.pair o vm1 => cb_vm_get_static_values vm1 o name,
                    },
            },
    }

def cb_vm_get_static_values (vm : CbVm) (o : CbVal) (name : String) : CbVmStep :=
    cb_vm_member_answer vm (cb_member_read_name vm.r o name) 1i64

/// A member read's answer: push the value and advance past the opcode and
/// its `extra` operand words, or stop on a throw.
def cb_vm_member_answer (vm : CbVm) (step : CbValue) (extra : I64) : CbVmStep :=
    match step {
        CbValue.cb_value v r1 =>
            CbVmStep.cb_vm_go (cb_vm_push { vm with r := r1, pc := vm.pc + 1i64 + extra } v),
        CbValue.cb_throw e r1 => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_threw e r1),
        CbValue.cb_halt r1 => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_fuel r1),
        CbValue.cb_broken err r1 =>
            CbVmStep.cb_vm_stop (CbVmStop.cb_vm_trapped (CbError.render_message err) r1),
    }

def cb_vm_op_set_prop (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in set_prop" vm,
        Option.some p =>
            match p {
                Pair.pair v vm1 => cb_vm_set_prop_key vm1 v,
            },
    }

def cb_vm_set_prop_key (vm : CbVm) (v : CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in set_prop" vm,
        Option.some p =>
            match p {
                Pair.pair k vm1 => cb_vm_set_prop_obj vm1 k v,
            },
    }

def cb_vm_set_prop_obj (vm : CbVm) (k : CbVal) (v : CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in set_prop" vm,
        Option.some p =>
            match p {
                Pair.pair o vm1 => cb_vm_set_prop_values vm1 o k v,
            },
    }

def cb_vm_set_prop_values (vm : CbVm) (o : CbVal) (k : CbVal) (v : CbVal) : CbVmStep :=
    let key : String := cb_to_key vm.r k in
    cb_vm_member_answer vm (cb_set_member vm.r o key v) 0i64

def cb_vm_op_set_prop_static (vm : CbVm) : CbVmStep :=
    match cb_vm_name vm 1i64 {
        Result.err msg => cb_vm_trap msg vm,
        Result.ok name =>
            match cb_vm_pop vm {
                Option.none => cb_vm_trap "stack underflow in set_prop_static" vm,
                Option.some p =>
                    match p {
                        Pair.pair v vm1 => cb_vm_set_static_obj vm1 name v,
                    },
            },
    }

def cb_vm_set_static_obj (vm : CbVm) (name : String) (v : CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in set_prop_static" vm,
        Option.some p =>
            match p {
                Pair.pair o vm1 => cb_vm_set_static_values vm1 o name v,
            },
    }

def cb_vm_set_static_values (vm : CbVm) (o : CbVal) (name : String) (v : CbVal) : CbVmStep :=
    cb_vm_member_answer vm (cb_set_member vm.r o name v) 1i64

// ─── calls ───

def cb_vm_op_call (vm : CbVm) : CbVmStep :=
    let count : I64 := cb_vm_operand vm 1i64 in
    match cb_vm_pop_n vm count List.empty {
        Option.none => cb_vm_trap "stack underflow in call args" vm,
        Option.some p =>
            match p {
                Pair.pair args vm1 => cb_vm_call_pop_callee vm1 args CbVal.cb_undefined,
            },
    }

def cb_vm_op_call_method (vm : CbVm) : CbVmStep :=
    let count : I64 := cb_vm_operand vm 1i64 in
    match cb_vm_pop_n vm count List.empty {
        Option.none => cb_vm_trap "stack underflow in call args" vm,
        Option.some p =>
            match p {
                Pair.pair args vm1 => cb_vm_call_method_fn vm1 args,
            },
    }

def cb_vm_call_method_fn (vm : CbVm) (args : List CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in call_method" vm,
        Option.some p =>
            match p {
                Pair.pair fnv vm1 => cb_vm_call_method_this vm1 fnv args,
            },
    }

def cb_vm_call_method_this (vm : CbVm) (fnv : CbVal) (args : List CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in call_method" vm,
        Option.some p =>
            match p {
                Pair.pair this_ vm1 => cb_vm_call vm1 fnv this_ args,
            },
    }

def cb_vm_call_pop_callee (vm : CbVm) (args : List CbVal) (this_ : CbVal) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in call" vm,
        Option.some p =>
            match p {
                Pair.pair fnv vm1 => cb_vm_call vm1 fnv this_ args,
            },
    }

/// The call dispatch, mirroring `cb_call_values`: a native key first, then a
/// compiled chunk, then -- defensively, since all-or-nothing compilation
/// means this cannot happen inside a compiled script -- the interpreter's
/// own call path.
def cb_vm_call (vm : CbVm) (fnv : CbVal) (this_ : CbVal) (args : List CbVal) : CbVmStep :=
    match CbVal.native_key fnv {
        Option.some key => cb_vm_call_native vm key this_ args,
        Option.none =>
            match CbVal.fn_chunk fnv {
                Option.some chunk => cb_vm_call_compiled vm fnv chunk this_ args,
                Option.none => cb_vm_call_fallback vm fnv this_ args,
            },
    }

def cb_vm_call_native (vm : CbVm) (key : String) (this_ : CbVal) (args : List CbVal)
    : CbVmStep :=
    cb_vm_member_answer vm (cb_call_native vm.r key this_ args (CbSpan.zero 0i64)) 1i64

def cb_vm_call_fallback (vm : CbVm) (fnv : CbVal) (this_ : CbVal) (args : List CbVal)
    : CbVmStep :=
    cb_vm_member_answer vm (cb_call_values vm.r fnv this_ args (CbSpan.zero 0i64)) 1i64

def cb_vm_call_compiled (vm : CbVm) (fnv : CbVal) (chunk : CbChunk) (this_ : CbVal)
    (args : List CbVal) : CbVmStep :=
    match cb_val_as_fn fnv {
        Option.none => cb_vm_trap "a chunk on a non-function" vm,
        Option.some clo => cb_vm_enter vm clo chunk this_ args,
    }

/// Enter a compiled body: a fresh environment under the closure's, the
/// parameters bound, the caller suspended. The return address is the pc
/// past the call's opcode and operand word.
def cb_vm_enter (vm : CbVm) (clo : CbFn) (chunk : CbChunk) (this_ : CbVal)
    (args : List CbVal) : CbVmStep :=
    match cb_env_child vm.r clo.env {
        Pair.pair cid r1 => cb_vm_enter_at vm clo chunk this_ args cid r1,
    }

def cb_vm_enter_at (vm : CbVm) (clo : CbFn) (chunk : CbChunk) (this_ : CbVal)
    (args : List CbVal) (cid : I64) (r1 : CbRun) : CbVmStep :=
    let r2 : CbRun := cb_vm_bind_params r1 cid chunk.params args in
    let body_this : CbVal := cb_this_of clo this_ in
    let frame : CbFrame :=
        { chunk := vm.chunk, pc := vm.pc + 2i64, env := vm.env,
            stack := vm.stack, marks := vm.marks, r := vm.r } in
    let r3 : CbRun := CbRun.with_var_env (CbRun.with_this r2 body_this) cid in
    // The callee chunk starts with NO marks: its loops mark their own, and
    // a `return` from inside a callee loop would otherwise leave a stale
    // mark that the caller's next break would unwind to.
    let vm1 : CbVm :=
        { vm with r := r3, env := cid, chunk := chunk, pc := 0i64,
            stack := List.empty, marks := List.empty,
            frames := List.cons frame vm.frames } in
    CbVmStep.cb_vm_go vm1

/// Bind each parameter to its argument; a missing argument is `undefined`,
/// which is what the interpreter's `cb_bind_step` does. The patterns are
/// plain identifiers -- compile.mo refuses anything else.
#[terminating]
def cb_vm_bind_params (r : CbRun) (cid : I64) (params : List CbParam) (args : List CbVal)
    : CbRun :=
    match params {
        List.empty => r,
        List.cons p rest =>
            match p.pat {
                CbPat.cb_pat_ident name => cb_vm_bind_param r cid name rest args,
                _ => cb_vm_bind_params r cid rest args,
            },
    }

#[terminating]
def cb_vm_bind_param (r : CbRun) (cid : I64) (name : String) (rest : List CbParam)
    (args : List CbVal) : CbRun :=
    match args {
        List.empty =>
            cb_vm_bind_params (cb_vm_bind_one r cid name CbVal.cb_undefined) cid rest List.empty,
        List.cons a more =>
            cb_vm_bind_params (cb_vm_bind_one r cid name a) cid rest more,
    }

def cb_vm_bind_one (r : CbRun) (cid : I64) (name : String) (v : CbVal) : CbRun :=
    CbRun.with_store r (cb_env_bind (CbRun.store r) cid name v)

// ─── function values ───

def cb_vm_op_make_fn (vm : CbVm) : CbVmStep :=
    let fidx : I64 := cb_vm_operand vm 1i64 in
    match cb_vm_function_at vm.functions fidx {
        Option.none => cb_vm_trap "make_fn index out of range" vm,
        Option.some chunk => cb_vm_make_fn vm chunk,
    }

/// A closure is born with its `.prototype` object, exactly like the
/// interpreter's `cb_fn_with_proto`: a fresh object under `Object.prototype`
/// whose `constructor` property points back at the function.
def cb_vm_make_fn (vm : CbVm) (chunk : CbChunk) : CbVmStep :=
    match cb_heap_object (CbRun.store vm.r) (CbRealm.obj_proto (CbRun.realm vm.r)) {
        Pair.pair pid s1 => cb_vm_make_fn_at vm chunk pid s1,
    }

def cb_vm_make_fn_at (vm : CbVm) (chunk : CbChunk) (pid : I64) (s1 : CbStore) : CbVmStep :=
    let fnv : CbVal := cb_fn_compiled chunk.name chunk vm.env pid in
    let s2 : CbStore := cb_heap_put s1 pid "constructor" fnv in
    let r1 : CbRun := CbRun.with_store vm.r s2 in
    CbVmStep.cb_vm_go (cb_vm_push { vm with r := r1, pc := vm.pc + 2i64 } fnv)

// ─── return and blocks ───

def cb_vm_op_return (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in return" vm,
        Option.some p =>
            match p {
                Pair.pair v vm1 => cb_vm_return_frame vm1 v,
            },
    }

def cb_vm_return_frame (vm : CbVm) (v : CbVal) : CbVmStep :=
    match vm.frames {
        // A top-level `return` completes the script with the value, which is
        // what `cb_interp_flow` answers.
        List.empty => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_done v vm.r),
        List.cons f rest => cb_vm_return_to vm v f rest,
    }

/// Resume the caller. The callee's store and fuel carry over; the caller's
/// `var` scope is restored -- and `this_` is NOT, which reproduces the
/// interpreter's `cb_value_restore` exactly (its leak across calls is a
/// recorded divergence from Node, not a VM bug).
def cb_vm_return_to (vm : CbVm) (v : CbVal) (f : CbFrame) (rest : List CbFrame)
    : CbVmStep :=
    let r1 : CbRun := CbRun.with_var_env vm.r (CbRun.var_env f.r) in
    let vm1 : CbVm :=
        { vm with r := r1, env := f.env, chunk := f.chunk, pc := f.pc,
            stack := List.cons v f.stack, marks := f.marks, frames := rest } in
    CbVmStep.cb_vm_go vm1

def cb_vm_op_enter_block (vm : CbVm) : CbVmStep :=
    match cb_env_child vm.r vm.env {
        Pair.pair child r1 =>
            CbVmStep.cb_vm_go { vm with r := r1, env := child, pc := vm.pc + 1i64 },
    }

def cb_vm_op_leave_block (vm : CbVm) : CbVmStep :=
    let parent : I64 := cb_env_parent (CbRun.store vm.r) vm.env in
    CbVmStep.cb_vm_go { vm with env := parent, pc := vm.pc + 1i64 }

def cb_vm_op_halt (vm : CbVm) : CbVmStep :=
    match cb_vm_pop vm {
        Option.none => cb_vm_trap "stack underflow in halt" vm,
        Option.some p =>
            match p {
                Pair.pair v vm1 => cb_vm_halt_frame vm1 v,
            },
    }

def cb_vm_halt_frame (vm : CbVm) (v : CbVal) : CbVmStep :=
    match vm.frames {
        List.empty => CbVmStep.cb_vm_stop (CbVmStop.cb_vm_done v vm.r),
        List.cons _ _ => cb_vm_trap "halt inside a call" vm,
    }

// ─── update ───

/// `x++` / `++x` on a name: read, ToNumber, ±1, write through
/// `cb_assign_existing` (no sloppy global fallback -- a missing name already
/// threw), answer the new value for a prefix and the old for a postfix.
/// Mirror of `cb_update_name`.
def cb_vm_op_update (vm : CbVm) (is_inc : Bool) : CbVmStep :=
    match cb_vm_name vm 1i64 {
        Result.err msg => cb_vm_trap msg vm,
        Result.ok name => cb_vm_update_lookup vm name is_inc,
    }

def cb_vm_update_lookup (vm : CbVm) (name : String) (is_inc : Bool) : CbVmStep :=
    match cb_lookup vm.r vm.env name {
        CbLookup.cb_look_found old => cb_vm_update_write vm name is_inc old,
        CbLookup.cb_look_tdz => cb_vm_unwind (cb_vm_ref_error vm name),
        CbLookup.cb_look_missing => cb_vm_unwind (cb_vm_ref_error vm name),
    }

def cb_vm_update_write (vm : CbVm) (name : String) (is_inc : Bool) (old : CbVal)
    : CbVmStep :=
    let oldn : F64 := cb_to_number vm.r old in
    let next : F64 := if is_inc then oldn + 1.0 else oldn - 1.0 in
    let prefix : Bool := I64.beq (cb_vm_operand vm 2i64) 1i64 in
    match cb_assign_existing vm.r vm.env name (cb_number next) {
        Pair.pair _ r1 =>
            let answered : CbVal := cb_number (if prefix then next else oldn) in
            CbVmStep.cb_vm_go (cb_vm_push { vm with r := r1, pc := vm.pc + 3i64 } answered),
    }

// ─── aggregate literals ───

def cb_vm_op_make_array (vm : CbVm) : CbVmStep :=
    let count : I64 := cb_vm_operand vm 1i64 in
    match cb_vm_pop_n vm count List.empty {
        Option.none => cb_vm_trap "stack underflow in make_array" vm,
        Option.some p =>
            match p {
                Pair.pair items vm1 => cb_vm_make_array_items vm1 items,
            },
    }

def cb_vm_make_array_items (vm : CbVm) (items : List CbVal) : CbVmStep :=
    match cb_array_from (CbRun.store vm.r) items (CbRealm.arr_proto (CbRun.realm vm.r)) {
        Pair.pair id s1 => cb_vm_make_array_id vm id s1,
    }

def cb_vm_make_array_id (vm : CbVm) (id : I64) (s1 : CbStore) : CbVmStep :=
    let r1 : CbRun := CbRun.with_store vm.r s1 in
    CbVmStep.cb_vm_go (cb_vm_push { vm with r := r1, pc := vm.pc + 2i64 } (cb_object id 0i64))

def cb_vm_op_make_object (vm : CbVm) : CbVmStep :=
    let count : I64 := cb_vm_operand vm 1i64 in
    match cb_vm_pop_n vm (count * 2i64) List.empty {
        Option.none => cb_vm_trap "stack underflow in make_object" vm,
        Option.some p =>
            match p {
                Pair.pair items vm1 => cb_vm_make_object_items vm1 items,
            },
    }

def cb_vm_make_object_items (vm : CbVm) (items : List CbVal) : CbVmStep :=
    match cb_heap_object (CbRun.store vm.r) (CbRealm.obj_proto (CbRun.realm vm.r)) {
        Pair.pair id s1 => cb_vm_make_object_id vm id s1 items,
    }

def cb_vm_make_object_id (vm : CbVm) (id : I64) (s1 : CbStore) (items : List CbVal)
    : CbVmStep :=
    let r2 : CbRun := cb_vm_write_props (CbRun.with_store vm.r s1) id items in
    CbVmStep.cb_vm_go (cb_vm_push { vm with r := r2, pc := vm.pc + 2i64 } (cb_object id 0i64))

/// Write the popped key/value pairs in evaluation order, so a duplicate key
/// keeps its LAST value -- the order the interpreter's `cb_eval_props`
/// writes in. Keys cross `cb_to_key`, which is what makes `{ a: 1 }` and
/// `{ "a": 1 }` one slot.
#[terminating]
def cb_vm_write_props (r : CbRun) (id : I64) (items : List CbVal) : CbRun :=
    match items {
        List.empty => r,
        List.cons k rest =>
            match rest {
                List.empty => r,
                List.cons v more =>
                    let key : String := cb_to_key r k in
                    let r1 : CbRun :=
                        CbRun.with_store r (cb_set_prop (CbRun.store r) id key v) in
                    cb_vm_write_props r1 id more,
            },
    }

// ─── the entry ───

/// Run a compiled script to a `CbExit`, mirroring `cb_interp_script`: a
/// fresh realm, the global environment as both the entry scope and the
/// `var` scope, and the fuel budget the caller passed.
pub def cb_vm_script (compiled : CbCompiled) (fuel : I64) : CbExit :=
    match compiled {
        { top, functions, .. } =>
            let realm : CbRealm := cb_realm_new in
            let r0 : CbRun := cb_run_init realm fuel in
            let g : I64 := cb_env_global r0 in
            let r1 : CbRun := CbRun.with_var_env r0 g in
            let vm : CbVm :=
                { r := r1, env := g, chunk := top, pc := 0i64, stack := List.empty,
                    marks := List.empty, frames := List.empty, functions := functions } in
            cb_vm_exit (cb_vm_loop vm),
    }

/// The machine's stop as the `CbExit` the pipeline already renders.
def cb_vm_exit (stop : CbVmStop) : CbExit :=
    match stop {
        CbVmStop.cb_vm_done v r => cb_exit_ok v (CbRun.store r),
        CbVmStop.cb_vm_threw v r => cb_exit_threw v (CbRun.store r),
        CbVmStop.cb_vm_fuel r => cb_exit_fuel (CbRun.store r),
        CbVmStop.cb_vm_trapped msg r => cb_exit_broke (cb_vm_error msg) (CbRun.store r),
    }

/// An engine failure as a `CbError`, so the pipeline's existing rendering
/// applies. The kind is the engine-failure kind `cb_broken_at` uses.
def cb_vm_error (msg : String) : CbError :=
    cb_error CbErrorKind.cb_err_throw (CbSpan.zero 0i64) msg
