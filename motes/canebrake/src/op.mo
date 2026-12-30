/// The opcode table and the chunk format (plan §5.2, §6.2).
///
/// A chunk is a flat instruction stream of I64 words -- opcodes with their
/// operands inline -- plus the side tables word operands index into. It is
/// deliberately unboxed: the step loop is one dispatch chain over words, not
/// one allocation per instruction, and the format is STABLE and public --
/// every tier above 0 consumes it (§6.2), so an emitter can be replaced
/// without changing what the engine means. Opcodes are never renumbered: a
/// chunk outlives the binary that wrote it.
///
/// This module sits BELOW `value.mo` in the dependency order on purpose:
/// `CbFn` carries an `Option CbChunk` (a compiled closure carries its
/// bytecode), and `chunk.mo` imports `value.mo` for `CbStop`'s payload, so
/// the chunk format cannot live in `chunk.mo` without a module cycle. The
/// tables a chunk carries are `String`/`CbStr`/AST lists, none of which
/// import back here.
use std::buf {Buf}
use init::shared {Shared, Shared.read_with, Shared.with_view}
use init::view {View, View.read_with}
use lib::string {CbStr}
use lib::ast {CbParam, CbStmt}

// ─── the opcode table ───

/// `halt`: stop the top-level frame with the stack's top as the completion
/// value (or `undefined` on an empty stack). Number 0 forever: Phase 0 pinned
/// it and the pipeline tests read it.
pub def cb_op_halt : I64 := 0i64
pub def cb_op_const_undefined : I64 := 1i64
pub def cb_op_const_null : I64 := 2i64
pub def cb_op_const_true : I64 := 3i64
pub def cb_op_const_false : I64 := 4i64
/// +1 word: the F64's bits (`F64.to_bits`), read back with `F64.of_bits`.
pub def cb_op_const_num : I64 := 5i64
/// +1 word: an index into the chunk's `strings`.
pub def cb_op_const_str : I64 := 6i64
/// +1 word: an index into `names`. Reads through the scope chain; a missing
/// name is a ReferenceError, as the interpreter answers.
pub def cb_op_load_name : I64 := 7i64
/// +1 word: a `names` index. Pops the value, writes it the way plain
/// assignment does (existing binding, else the sloppy global), pushes it
/// back so `x = v` answers `v`.
pub def cb_op_store_name : I64 := 8i64
/// +2 words: a `names` index and a kind (0 `var`, 1 `let`, 2 `const`).
/// Pops the value and binds it: `var` into the run's var environment, the
/// lexical kinds into the current one.
pub def cb_op_bind : I64 := 9i64
/// +1 word: a `names` index. Binds `undefined` into the var environment --
/// the hoisted `var` declaration a compiler emits at a body's start.
pub def cb_op_hoist_var : I64 := 10i64
pub def cb_op_pop : I64 := 11i64
pub def cb_op_dup : I64 := 12i64
pub def cb_op_add : I64 := 13i64
pub def cb_op_sub : I64 := 14i64
pub def cb_op_mul : I64 := 15i64
pub def cb_op_div : I64 := 16i64
pub def cb_op_mod : I64 := 17i64
pub def cb_op_lt : I64 := 18i64
pub def cb_op_gt : I64 := 19i64
pub def cb_op_lte : I64 := 20i64
pub def cb_op_gte : I64 := 21i64
pub def cb_op_eq : I64 := 22i64
pub def cb_op_neq : I64 := 23i64
pub def cb_op_neg : I64 := 24i64
pub def cb_op_not : I64 := 25i64
/// +1 word: the target pc.
pub def cb_op_jump : I64 := 26i64
/// +1 word: the target pc. Pops the test; jumps when it is falsy.
pub def cb_op_jump_if_false : I64 := 27i64
/// +1 word: the target pc. Pops the test; jumps when it is truthy.
pub def cb_op_jump_if_true : I64 := 28i64
/// +1 word: the target pc. Pops the test; jumps when it is null or undefined.
/// Jump (keeping the left value as the result) when it is NOT nullish --
/// the `??` short-circuit: `a ?? b` answers `a` unless `a` is nullish.
/// Named for the condition that keeps the left side, matching
/// `cb_op_jump_if_false`/`cb_op_jump_if_true`.
pub def cb_op_jump_if_not_nullish : I64 := 29i64
/// Pops key, then obj; pushes the property read.
pub def cb_op_get_prop : I64 := 30i64
/// +1 word: a `names` index. Pops obj; pushes the named property read.
pub def cb_op_get_prop_static : I64 := 31i64
/// Pops value, key, obj; writes the property; pushes the value back so a
/// member assignment answers it.
pub def cb_op_set_prop : I64 := 32i64
/// +1 word: a `names` index. Pops value, obj; writes; pushes the value back.
pub def cb_op_set_prop_static : I64 := 33i64
/// +1 word: the argument count. Pops the arguments then the callee; pushes
/// the result. The `this` of a plain call is `undefined`.
pub def cb_op_call : I64 := 34i64
/// +1 word: the argument count. Pops the arguments, then the function, then
/// the receiver; pushes the result. This is `o.m(...)`: the receiver is the
/// `this`.
pub def cb_op_call_method : I64 := 35i64
/// +1 word: an index into the run's function-chunk table. Pushes a closure
/// over the current environment carrying that chunk.
pub def cb_op_make_fn : I64 := 36i64
/// Pops the value and returns it from the current function.
pub def cb_op_return : I64 := 37i64
/// Pushes a child scope for a block.
pub def cb_op_enter_block : I64 := 38i64
/// Restores the enclosing scope on a block's normal fall-through. Exit paths
/// (return, throw) abandon the block's cells instead -- the store never frees,
/// and no observable state lives in an abandoned scope.
pub def cb_op_leave_block : I64 := 39i64
/// +2 words: a `names` index and a prefix flag (1 prefix, 0 postfix).
/// `++x` / `x++` on a name.
pub def cb_op_inc : I64 := 40i64
/// +2 words: a `names` index and a prefix flag. `--x` / `x--` on a name.
pub def cb_op_dec : I64 := 41i64
/// +1 word: the element count. Pops that many values; pushes a fresh array
/// holding them in order.
pub def cb_op_make_array : I64 := 42i64
/// +1 word: the property count. Pops that many key/value pairs (key below
/// value); pushes a fresh object holding them.
pub def cb_op_make_object : I64 := 43i64
/// Pops rhs, lhs; pushes the strict-equality answer.
pub def cb_op_strict_eq : I64 := 44i64
/// Pops rhs, lhs; pushes the strict-inequality answer.
pub def cb_op_strict_ne : I64 := 45i64

/// Pop two values and push `cb_keep_value` of them (lower first): the
/// statement-list completion fold, mirroring the interpreter's `cb_exec_rest`.
pub def cb_op_keep : I64 := 46i64

/// Push the machine's loop mark: the current stack depth and env. A
/// `break`/`continue` unwinds to the top mark -- the statement-list fold
/// leaves intermediate values on the stack, so the depth at a jump site is
/// not knowable at compile time, and a jump out of a block skips its
/// `leave_block`, so the env has to come back too.
pub def cb_op_mark : I64 := 47i64
/// Pop the loop mark. Every loop exit -- test-false or break -- lands on the
/// `unmark` at the loop's end label, so marks stay balanced within a chunk.
pub def cb_op_unmark : I64 := 48i64
/// +1 word: the target pc. Truncate the stack to the top mark's depth,
/// restore the top mark's env, and jump. The mark itself stays: a
/// `continue` jumps back into the loop, and the `unmark` at the end label
/// is what pops it.
pub def cb_op_unwind_jump : I64 := 49i64

// ─── the chunk format ───

/// A compiled function body: the word stream plus the tables its operands
/// index. `params` and `body` are the function's AST shape, carried so a
/// compiled closure still answers `.length` and `.toString` exactly as an
/// interpreted one does -- a closure whose payload went missing would answer
/// those wrong, which is a silent wrong answer rather than a refusal.
pub struct CbChunk {
    /// The instruction stream. `Shared` because a chunk is read, never
    /// mutated, and several frames may be inside one at once (recursion).
    code : Shared (Buf I64),
    /// How many registers a frame for this chunk needs. Unused by the stack
    /// machine of Phase 4 increment 1; kept because the format is public and
    /// a register tier reads it.
    registers : I64,
    /// The function's own name ("" for an anonymous expression or the script),
    /// so a compiled closure answers `.name` as an interpreted one does.
    name : String,
    /// Identifier table: name opcodes carry an index into this list.
    names : List String,
    /// String-constant table: `cb_op_const_str` carries an index into it.
    strings : List CbStr,
    /// The function's parameters (simple identifier patterns only in Phase 4
    /// increment 1; anything else makes the body uncompilable).
    params : List CbParam,
    /// The function's AST body, carried for the reflective surface.
    body : List CbStmt,
}

pub def CbChunk.registers (c : CbChunk) : I64 := c.registers

/// Region-classified, the same argument `ast.mo` makes for `CbExpr`: a chunk
/// holds handle-typed tables (`Shared`, `CbStr`, AST lists), so the duplicate
/// is the right duplicate and the alias is never freed individually. Without
/// the instance every helper that reads a table and passes the chunk on would
/// mention it twice, which the affine rule refuses.
pub instance Copy CbChunk {
    def copy (c : CbChunk) : Pair CbChunk CbChunk := Pair.pair c c
}

/// How many words the stream holds.
pub def CbChunk.length (c : CbChunk) : I64 :=
    match c {
        { code, .. } => Shared.read_with (fn buf => Buf.length buf) code
    }

/// The word at `pc`, or `none` past the end.
pub def CbChunk.word_at (c : CbChunk) (pc : I64) : Option I64 :=
    match c {
        { code, .. } =>
            // The BOUNDS and the READ are two uses of the same buffer, and
            // `Buf I64` is not `Copy`, so both happen inside ONE `View.read_with`
            // whose result is a `Copy` scalar: -1 for "past the end". That is the
            // only route now that the bare-`B` read is gone, and it removes the
            // `Option` allocation from the hot path as a side effect.
            let w : I64 := Shared.with_view code (fn v =>
                View.read_with (fn buf =>
                    if Bool.or (I64.lt pc 0i64) (Bool.not (I64.lt pc (Buf.length buf)))
                    then -1i64
                    else Buf.get_i64 buf pc) v) in
            if I64.lt w 0i64 then Option.none else Option.some w,
    }

/// The name a `names` index refers to, or `none` past the end -- a bad index
/// is a compiler bug the VM reports as a trap, not a silent read.
pub def CbChunk.name_at (c : CbChunk) (i : I64) : Option String :=
    match c {
        { names, .. } => cb_names_at names i
    }

/// The string a `strings` index refers to.
pub def CbChunk.string_at (c : CbChunk) (i : I64) : Option CbStr :=
    match c {
        { strings, .. } => cb_strings_at strings i
    }

/// The `i`-th name, or `none` past the end. Monomorphic on purpose: the
/// mote's step discipline refuses a generic elimination here.
#[terminating]
def cb_names_at (xs : List String) (i : I64) : Option String :=
    if Bool.not (I64.gt i 0i64) then
        match xs {
            List.empty => Option.none,
            List.cons h _ => Option.some h,
        }
    else
        match xs {
            List.empty => Option.none,
            List.cons _ rest => cb_names_at rest (i - 1i64),
        }

/// The `i`-th string constant, or `none` past the end.
#[terminating]
def cb_strings_at (xs : List CbStr) (i : I64) : Option CbStr :=
    if Bool.not (I64.gt i 0i64) then
        match xs {
            List.empty => Option.none,
            List.cons h _ => Option.some h,
        }
    else
        match xs {
            List.empty => Option.none,
            List.cons _ rest => cb_strings_at rest (i - 1i64),
        }

/// Build a chunk from a word list in FINAL order with empty tables: the
/// Phase 0 shape, kept so the pipeline's identity chunk and its tests are
/// unchanged.
pub def cb_chunk_of_words (words : List I64) (registers : I64) : CbChunk :=
    cb_chunk_build words registers "" List.empty List.empty List.empty List.empty

/// The one place a chunk's buffer is written. `words` arrives in final
/// order; the tables arrive in index order (position i is the entry index i
/// was assigned at compile time).
pub def cb_chunk_build (words : List I64) (registers : I64) (name : String)
    (names : List String) (strings : List CbStr) (params : List CbParam)
    (body : List CbStmt) : CbChunk :=
    // `Clone.clone` gives the length read and the fill their own owners --
    // a parameter is affine, and `List.length words ... words` is two uses.
    match Clone.clone words {
        Pair.pair w_len w_fill =>
            let n : I64 := List.length w_len in
            let buf : Buf I64 := Buf.new_i64_own n in
            let filled : Buf I64 := cb_chunk_fill w_fill buf 0i64 in
            let c : CbChunk :=
                { code := Shared.of filled, registers := registers, name := name,
                    names := names, strings := strings, params := params, body := body } in
            c,
    }

/// Write each word and thread the handle on.
#[terminating]
def cb_chunk_fill (words : List I64) (buf : Buf I64) (i : I64) : Buf I64 :=
    match words {
        List.empty => buf,
        List.cons w rest => cb_chunk_fill rest (Buf.set_i64_own buf i w) (i + 1i64),
    }
