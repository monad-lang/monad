/// Native operations: the table of what compiles to an inline LLVM
/// instruction, and the wiring for the ones backed by a C runtime
/// function.
///
/// `native_op_table` is keyed on what the SOURCE wrote (`I64.add`), but
/// every name reaching codegen now carries its module
/// (`init.number::I64.add`), so `lookup_native_any` strips the
/// qualifier first -- exact, not a guess, because `::` cannot appear in
/// either half of a qualified name.
///
/// `runtime_declarations` lives here too: it is the `declare` list for
/// exactly the C functions these tables dispatch to.
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use lang::types {Attribute}
use llvm::ir {LLVMDeclaration, NativeOp}
use llvm::target {TargetKind}
use lib::symbols {
    extract_base_name, replace_dots_with_underscores,
}
use lang::name_text {unqualify_def_name}
use lib::attrs {attr_target}
use lib::util {}
use std::map {HashMap}

#[partial]
def lookup_native (name : String) : Option NativeOp := str_map_lookup name native_op_table

/// `"I64_eq"` (no such identifier exists -- `I64.eq` doesn't typecheck,
/// "unknown variable") is deliberately NOT one of this table's keys: the
/// real, only I64 equality function throughout the whole corpus is
/// `I64.beq` (`init/number.mo`, the `BEq I64` instance's own method),
/// which mangles to `I64_beq`, never matching a hypothetical `"I64_eq"`
/// entry at all. Confirmed as a real, previously undiscovered gap via a
/// direct repro: `I64.beq` compiled to the generic "return Unit" stub
/// both as a bare call AND as an `if`'s own condition
/// (`is_native_bool_op_name`/`ensure_i1_cond` never recognized it as
/// already-i1 either, same root cause) -- every I64 equality check in
/// real code silently miscompiled. THIS key fixed the direct-call half;
/// the stub's other half (a value-position reference, which reads the
/// def rather than inlining) stayed open for the whole family until
/// `native_runtime_fn_name` gained its own `i64_*` group -- see that
/// chain's own comment.
/// `I64.ne`/`"I64_ne"` has the same "no such identifier" shape
/// (`Bool.not (I64.beq a b)` is how real code expresses it, per this
/// session's own `materialize_native_bool_arg` fix) -- its `"I64_ne"` key
/// below is left as dead code, not touched here (nothing reaches it, out
/// of scope for this fix).
///
/// Deliberately NO bare "file_exists"/"is_dir" keys: `std/io.mo`'s Path refactor
/// split each into a bodyless `#[native "X"]` primitive
/// (`IO.X_native`) plus a real-bodied `IO.X` wrapper (unwraps `Path` to
/// `String` first). `try_compile_inline_native_db` matches purely on
/// the CALLEE'S TEXTUAL NAME (`lookup_native_any`'s `extract_base_name`
/// strips the module qualifier, so `IO.X` and `IO.X_native` are
/// indistinguishable from a bare key "X") -- it does not check whether
/// that name actually resolves to the native-tagged def or to an
/// unrelated same-named wrapper. A bare "X" key here would silently
/// hijack every call to the WRAPPER `IO.X` too, skipping its `Path.to_
/// string` unwrap and passing the raw boxed `Path` constructor straight
/// to `monad_X`'s C implementation. Confirmed live: `IO.is_dir (Path.
/// path "/tmp")` read garbage past the `Path` object's header instead
/// of the real string, always false when compiled and run (correct
/// under the tree-walking interpreter, which doesn't go through this
/// codegen path at all -- invisible to `test`/`check`). `IO.file_exists`
/// had the identical wrapper/native name collision (as did `read_file`/
/// `write_file` while they were natives) -- this was silently corrupting
/// the self-compile's own compiled-and-run behavior. `IO.list_dir` was never
/// given a bare key at all and was never affected -- confirms the fix:
/// with no bare key, `IO.X_native`'s own call still dispatches
/// correctly (through a separate, properly-scoped attribute-based
/// mechanism unaffected by this table), while `IO.X`'s wrapper call
/// goes through ordinary compilation instead of being hijacked.
#[partial]
def native_op_table : HashMap String NativeOp :=
    let m := str_map_empty in
    let m := str_map_insert "I64_add" NativeOp.op_add m in
    let m := str_map_insert "I64_sub" NativeOp.op_sub m in
    let m := str_map_insert "I64_mul" NativeOp.op_mul m in
    let m := str_map_insert "I64_div" NativeOp.op_sdiv m in
    let m := str_map_insert "I64_beq" NativeOp.op_eq m in
    let m := str_map_insert "I64_lt" NativeOp.op_lt m in
    let m := str_map_insert "I64_gt" NativeOp.op_gt m in
    let m := str_map_insert "I64_ne" NativeOp.op_ne m in
    let m := str_map_insert "monad_file_exists" NativeOp.op_file_exists m in
    let m := str_map_insert "monad_is_dir" NativeOp.op_is_dir m in
    let m := str_map_insert "monad_string_hash" NativeOp.op_string_hash m in
    let m := str_map_insert "I64_to_string" NativeOp.op_i64_to_string m in
    m

/// `lookup_native` needs its match arms in two different forms depending
/// on caller: dotted arithmetic ops (`I64.add`) are only registered
/// under their fully-qualified, underscore-mangled form ("I64_add", to
/// agree with `compile_db_def_ir`'s own `def_symbol_name`
/// naming for the real global -- not that this global is ever actually
/// called when this fast path fires, but the table's naming convention
/// still has to agree with it), while the IO natives are registered
/// under their bare unqualified form ("println", not "IO_println") since
/// they're called both qualified (`IO.println`) and via an `open`ed bare
/// name. `try_compile_inline_native_db` used to look up ONLY the
/// bare-extracted form (`extract_base_name "I64.add"` => "add"), which
/// can never match "I64_add" -- so this fast path silently never fired
/// for any dotted arithmetic call, falling through to a real call to the
/// named global. That's normally invisible (the global just does the
/// same arithmetic) EXCEPT `I64.add`/`I64.sub`/etc. are native-signature
/// defs with no `:=` body at all (`init/number.mo`) -- their "body" is
/// `Term.hole`. At the time that repro was found,
/// `compile_db_def_ir` compiled that hole as a bogus `Unit` constructor
/// stub, so every dotted arithmetic call silently returned a garbage
/// heap pointer instead of computing anything; the family now has real
/// `native_runtime_fn_name` wrappers, so the named global is correct in
/// both call shapes. Try the underscore-mangled form first (covers
/// arithmetic), then the bare-extracted form (covers IO), so both naming
/// conventions work.
///
/// `native_op_table` is keyed on what the SOURCE wrote (`I64.add`,
/// mangled to `I64_add`), but every name reaching codegen now carries
/// its module (`init.number::I64.add`), so strip the qualifier first --
/// `unqualify_def_name` is exact, not a guess, because `::` cannot
/// appear in either half of a qualified name.
#[partial]
def lookup_native_any (name : String) : Option NativeOp :=
    let src := unqualify_def_name name in
    match lookup_native (replace_dots_with_underscores src) {
        Option.some op => Option.some op,
        Option.none => lookup_native (extract_base_name src),
    }

/// Which shape a native runtime function's raw `i64` result needs
/// wrapped into before it's a legitimate Monad-level value.
/// `passthrough` covers a native whose result IS ALREADY this
/// backend's uniform value representation for its type (a `String` is
/// always a bare `char*`/i64, per `monad_i64_to_string`'s own doc
/// comment -- `monad_string_concat` needs nothing further).
/// `bool_result` covers a native that's semantically `Bool`-returning
/// but implemented as a plain C `int64_t` 0/1 (`monad_string_eq`,
/// matching `NativeOp.op_eq`'s own raw-i1 comparison convention) -- a
/// raw 0/1 is NOT a valid `Bool` value on its own here: this backend's
/// `Bool` is always a tagged `Constructor` (`monad_ctor_Bool_true`/
/// `_false`, tags 1/2 -- see `constructor_tag`), and anything that
/// receives this result as an ordinary `Bool` VALUE rather than an
/// immediate `if`-condition (`ensure_i1_cond`'s own special-cased
/// native-comparison recognition only applies to a `Term` it can see
/// is a direct native-op call, not a value already reduced to a bare
/// local/parameter) will call `monad_get_tag` on it, segfaulting on a
/// small integer address -- confirmed as a real gap via direct repro
/// (`String.beq` passed into an ordinary `Bool`-parameter function).
type NativeWrapKind {
    passthrough (rt_fn_name : String),
    bool_result (rt_fn_name : String),
    // `RawIO A`-returning natives: call, then wrap the raw result ONCE as
    // `RawIO.io raw` -- no outer `IO.mk`. This is the only IO wrap kind;
    // every `.mo` wrapper builds the user-facing `IO` type itself
    // (`IO.mk (proc_stream_fd c 0)`, `IO.mk (stream_read_line s max p)`),
    // the same split `IO.pure`/`RawIO.pure` use, so the C side stays a
    // raw payload producer and the naming/defaults live in Monad source.
    raw_io_passthrough (rt_fn_name : String),
    // `RawIO Bool`-returning natives using the "truthy pointer" C
    // convention (`monad_file_exists`/`monad_is_dir` -- non-null
    // pointer for true, `NULL` for false, NOT already 0/1 like
    // `bool_result`'s `monad_string_eq` assumes): `icmp_ne` against 0
    // first (`materialize_truthy_ptr_as_bool`), then wrap the Bool ONCE
    // as `RawIO.io` -- the `.mo` wrapper adds `IO.mk`.
    raw_io_truthy_ptr_bool_result (rt_fn_name : String),
}

/// A `#[native <name>]`-attributed def has no real body (`Term.hole`,
/// per `is_term_hole`) -- absent a special case, `compile_db_def_ir`
/// falls all the way through to its own `LLVMValue.void_val` arm below,
/// silently compiling EVERY native def to the exact same "return Unit"
/// stub regardless of what it's actually supposed to do (confirmed as a
/// real gap: `String.concat`'s own compiled body was this stub,
/// producing a do-block that printed nothing meaningful). Whitelisted
/// to the natives this backend actually has a real C implementation
/// for (`runtime/src/runtime.c`) -- anything else still falls through
/// to the unchanged stub behavior below, so this can never newly break
/// a native this backend doesn't implement yet.
#[partial]
def native_runtime_fn_name (attrs : List Attribute) : Option NativeWrapKind :=
    match attr_target "native" attrs {
        Option.none => Option.none,
        Option.some target =>
            if String.beq target "string_concat" then Option.some (NativeWrapKind.passthrough "monad_string_concat")
            else if String.beq target "string_concat_list"
                then Option.some (NativeWrapKind.passthrough "monad_string_concat_list")
            else if String.beq target "string_eq" then Option.some (NativeWrapKind.bool_result "monad_string_eq")
            // `String.length` (std/string.mo) had no entry here either --
            // same "confirmed as a real gap" shape as `string_concat`'s
            // own doc comment above: a `#[native string_length]` def with
            // no real body silently compiled to the generic "return Unit"
            // stub, discarding its argument entirely. Found via a direct
            // repro (`println (I64.to_string (String.length "abc"))`
            // printed a garbage heap address instead of `3`).
            else if String.beq target "string_length"
                then Option.some (NativeWrapKind.passthrough "monad_string_length")
            // `String.byte_at`: the O(1), bounds-free byte read the JSON
            // scanner needs. `String.get`'s own bounds check is an O(i)
            // `memchr` on the compiled backend, which made a byte-by-byte
            // scan quadratic (measured: 800,000 reads in 6086 ms, against
            // 10 ms for the same loop reading no bytes at all).
            else if String.beq target "string_byte_at" then
                Option.some (NativeWrapKind.passthrough "monad_string_byte_at")
            // `String.count_newlines`/`String.trailing_chars`
            // (init/string.mo) -- plain `(char*, i64) -> i64` scans, the
            // same passthrough shape as `string_length` just above. Both
            // halves of this file matter for them: without the entry
            // here the call compiles to the generic "return Unit" stub
            // that silently discards its arguments, and without the
            // `mk_decl` in `runtime_declarations` below it fails as
            // `call to undefined symbol(s): monad_...` out of the
            // call-target gate (`gate_result`, `codegen/emit.mo`).
            else if String.beq target "string_count_newlines"
                then Option.some (NativeWrapKind.passthrough "monad_string_count_newlines")
            else if String.beq target "string_trailing_chars"
                then Option.some (NativeWrapKind.passthrough "monad_string_trailing_chars")
            // `std/array.mo`. Plain passthroughs: every value in this
            // backend is one machine word (a `Constructor*`, a `char*`,
            // or an unboxed i64), so an array's elements need no
            // per-type treatment and these return exactly the
            // representation their Monad-level type expects.
            // `array_get` returns a real `Option` Constructor built in
            // `runtime.c`, so it needs no `bool_result`-style
            // materialisation either.
            else if String.beq target "array_new" then Option.some (NativeWrapKind.passthrough "monad_array_new")
            else if String.beq target "array_len" then Option.some (NativeWrapKind.passthrough "monad_array_len")
            else if String.beq target "array_get" then Option.some (NativeWrapKind.passthrough "monad_array_get")
            else if String.beq target "array_get_or" then Option.some (NativeWrapKind.passthrough "monad_array_get_or")
            else if String.beq target "array_with" then Option.some (NativeWrapKind.passthrough "monad_array_with")
            // The two mutating array ops: `raw_io_passthrough` wraps the
            // raw result ONCE as `RawIO.io`; their `.mo` wrappers add
            // `IO.mk`, which is what `Monad.bind`'s `IO` instance
            // destructures.
            else if String.beq target "array_set_in_place"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_array_set_in_place")
            else if String.beq target "array_freeze"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_array_freeze")
            // `std/src/ref.mo`: the two ATOMIC read-modify-writes of a
            // shared slot. `RawIO`-typed (the `.mo` wrappers add `IO.mk`),
            // and `view_update` applies a Monad closure between a load and a
            // compare-and-swap. Never add these to `native_op_table`: a CAS
            // retry loop must not be inlined.
            else if String.beq target "view_update" then Option.some (NativeWrapKind.raw_io_passthrough "monad_view_update")
            else if String.beq target "view_add_i64" then Option.some (NativeWrapKind.raw_io_passthrough "monad_view_add_i64")
            // `init/src/view.mo`: the linear `Cell` handle. These are PURE
            // (`passthrough`): the write is confined to the handle the native
            // consumes and returns, so there is no `RawIO.io` box to build and
            // no `IO.mk` wrapper. `view_free` POISONS rather than freeing (the
            // block is Boehm-owned), so this is not a real free until
            // ownership O3/O4.
            else if String.beq target "view_new" then Option.some (NativeWrapKind.passthrough "monad_view_new")
            else if String.beq target "view_copy" then Option.some (NativeWrapKind.passthrough "monad_view_copy")
            // `Cell.view`/`Cell.view_mut` (M4/M6): a view is the SAME handle,
            // typed. No allocation and no registry entry, so both compile to
            // the identity on the handle -- the Pair is built in C.
            else if String.beq target "view_read_new" then Option.some (NativeWrapKind.passthrough "monad_view_split")
            else if String.beq target "view_mut_new" then Option.some (NativeWrapKind.passthrough "monad_view_split")
            // `View.clone` (the ONE gated escape, `[Copy A]`): reads the
            // payload word out of a view. The fused-`let` path emits the same
            // `monad_view_payload` call directly; this entry is what makes the
            // DEF callable, so a value-position reference gets a real wrapper
            // instead of the "return Unit" stub `validate_no_wired_natives`
            // refuses to leave silent.
            else if String.beq target "view_payload" then Option.some (NativeWrapKind.passthrough "monad_view_payload")
            // `View.call1`/`View.call2` (`init/src/view.mo`): apply a function
            // held in a view. Reading a `View (A -> B)` means CALLING it -- the
            // closure is never extracted, so no `Copy` is involved and the
            // affine rule is untouched.
            else if String.beq target "view_call1" then Option.some (NativeWrapKind.passthrough "monad_view_call1")
            else if String.beq target "view_call2" then Option.some (NativeWrapKind.passthrough "monad_view_call2")
            // `View.call2v`: the same apply with the argument ALSO a view. The
            // extraction happens in C, so a non-`Copy` argument can be tested
            // against every element without being duplicated in source.
            else if String.beq target "view_call2v" then Option.some (NativeWrapKind.passthrough "monad_view_call2v")
            // `View.with` (`init/src/view.mo`): read a `View A` by handing the
            // payload to a continuation. Same runtime function as `view_scope`
            // (`view_scope_impl`), so no new symbol -- only the handle differs
            // (a view is the payload's own word, a `Cell` is the owning one).
            // `passthrough`, not `raw_io_passthrough`: `View.with` returns the
            // continuation's plain result, not an `IO` action.
            else if String.beq target "view_read" then Option.some (NativeWrapKind.passthrough "monad_view_scope")
            // `View.map` (`init/src/view.mo`): apply `f` to the payload and
            // wrap the result in a FRESH cell, returning a `View B`. The
            // payload never escapes the View wrapper as an owner — this is
            // the sound replacement for `View.read`'s elimination shape.
            // See plans/type-system/view-read-map.md.
            else if String.beq target "view_map" then Option.some (NativeWrapKind.passthrough "monad_view_map")
            else if String.beq target "view_set" then Option.some (NativeWrapKind.passthrough "monad_view_set")
            else if String.beq target "view_free" then Option.some (NativeWrapKind.passthrough "monad_view_free")
            // `view_scope` takes a CLOSURE, so it returns `RawIO` and its
            // `.mo` wrapper adds the one `IO.mk` (`View.scope`).
            else if String.beq target "view_scope" then Option.some (NativeWrapKind.raw_io_passthrough "monad_view_scope")
            // `init/src/view.mo`'s `Slot Empty/Full`: same one-word handle
            // ABI as `Cell`; `slot_empty` takes no argument. Pure for the
            // same reason -- the mutation is confined to the handle.
            else if String.beq target "slot_new" then Option.some (NativeWrapKind.passthrough "monad_slot_new")
            else if String.beq target "slot_empty" then Option.some (NativeWrapKind.passthrough "monad_slot_empty")
            else if String.beq target "slot_take" then Option.some (NativeWrapKind.passthrough "monad_slot_take")
            else if String.beq target "slot_fill" then Option.some (NativeWrapKind.passthrough "monad_slot_fill")
            else if String.beq target "slot_peek" then Option.some (NativeWrapKind.passthrough "monad_slot_peek")
            else if String.beq target "slot_free" then Option.some (NativeWrapKind.passthrough "monad_slot_free")
            // `init/src/view.mo`'s indexed `Slice`: pure for the same
            // reason `Cell`/`Slot` are -- every write is confined to the
            // handle the native consumes and returns. The failing
            // operations return `Result.err` carrying that same handle.
            else if String.beq target "slice_of_list"
                then Option.some (NativeWrapKind.passthrough "monad_slice_of_list")
            else if String.beq target "slice_length" then Option.some (NativeWrapKind.passthrough "monad_slice_length")
            else if String.beq target "slice_get" then Option.some (NativeWrapKind.passthrough "monad_slice_get")
            else if String.beq target "slice_set" then Option.some (NativeWrapKind.passthrough "monad_slice_set")
            else if String.beq target "slice_split" then Option.some (NativeWrapKind.passthrough "monad_slice_split")
            else if String.beq target "slice_free" then Option.some (NativeWrapKind.passthrough "monad_slice_free")
            else if String.beq target "slice_get_in_bounds"
            then Option.some (NativeWrapKind.passthrough "monad_slice_get_in_bounds")
            else if String.beq target "slice_set_in_bounds"
            then Option.some (NativeWrapKind.passthrough "monad_slice_set_in_bounds")
            else if String.beq target "slice_split_in_bounds"
            then Option.some (NativeWrapKind.passthrough "monad_slice_split_in_bounds")
            // `String.hash`'s `#[native string_hash]` -- pure `U64`
            // result, same shape as `string_length`. `IO.file_exists`/
            // `is_dir` (`std/io.mo`, `#[native "X_native"]` on the
            // WRAPPED, `_native`-suffixed defs) were
            // the same "confirmed as a real gap" stub for any reference
            // to them that doesn't go through the term-level fast path
            // (`try_compile_inline_native_db`/`lookup_native_any`) --
            // which is every reference now that each has a real-bodied
            // `IO.X` wrapper calling `IO.X_native` as an ORDINARY call
            // (`Term.app (Term.var ...)` referencing the global by name,
            // never inlined). Confirmed live: `IO.is_dir (Path.path
            // "/tmp")`, compiled and run, always "false" -- its own
            // compiled `IO_is_dir_native` global was the bogus Unit
            // stub, called for real from `IO_is_dir`'s own compiled body.
            else if String.beq target "string_hash" then Option.some (NativeWrapKind.passthrough "monad_string_hash")
            else if String.beq target "current_time"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_current_time")
            // Raw nanoseconds, same CLOCK_MONOTONIC origin as
            // `current_time` (std/io.mo). The test runner's synthesized
            // driver times each test with this and does every unit
            // conversion itself, in Monad -- see
            // `codegen/test_driver.mo`.
            else if String.beq target "current_time_nano"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_current_time_nano")
            else if String.beq target "clock_now" then Option.some (NativeWrapKind.raw_io_passthrough "monad_clock_now")
            // `String.lt`/`String.gt` (`init/string.mo`, `instance BOrd
            // String`'s own backing natives) -- same previously-unwired
            // gap as `string_length`/`string_hash` above (a `#[native]`
            // def with no real body silently compiled to the generic
            // "return Unit" stub). Confirmed live via a real compiled
            // binary: `std/map.mo`'s `instance [BOrd K] Map BTreeMap`'s
            // own `BOrd.lt`/`BOrd.gt` calls always took the SAME branch
            // regardless of input, corrupting every `BTreeMap String _`
            // built through this backend -- see `monad_string_lt`/`_gt`'s
            // own doc comment (`runtime/src/runtime.c`) for the full
            // story. `bool_result`, not `passthrough` -- same wrap kind
            // `string_eq` uses, for the same reason (a real `i1`-shaped
            // comparison result needs boxing into a tagged `Bool`, not a
            // raw `i64` passthrough).
            else if String.beq target "string_lt" then Option.some (NativeWrapKind.bool_result "monad_string_lt")
            else if String.beq target "string_gt" then Option.some (NativeWrapKind.bool_result "monad_string_gt")
            // `String.slice`/`String.drop` (init/string.mo) -- same
            // previously-unwired-wrapper gap as `string_length`/`string_
            // hash` above, but with a DEEPER root cause underneath it:
            // `monad_string_slice`/`monad_string_drop` didn't exist in
            // `runtime/src/runtime.c` AT ALL (confirmed live via a real
            // self-compiled binary calling itself: `remove_quotes_loop`'s
            // own `String.slice s 1 (String.length s - 1)` recursion
            // never actually shrank `s`, looping until the native stack
            // overflowed instead of terminating), so both the wrapper
            // AND the runtime primitive needed adding together -- see
            // `monad_string_slice`'s own doc comment, `runtime.c`, for
            // the exact (Rust-host-matching) clamping semantics.
            else if String.beq target "string_slice" then Option.some (NativeWrapKind.passthrough "monad_string_slice")
            else if String.beq target "string_drop" then Option.some (NativeWrapKind.passthrough "monad_string_drop")
            // RawIO.pure / RawIO.bind -- the opaque IO layer's native
            // constructors. `io_pure` wraps in `RawIO.io` (tag 7);
            // `io_bind` unwraps and calls the continuation. Both return
            // `RawIO` values (not `IO`), so `passthrough` is correct.
            else if String.beq target "io_pure" then Option.some (NativeWrapKind.passthrough "monad_io_pure")
            else if String.beq target "io_bind" then Option.some (NativeWrapKind.passthrough "monad_io_bind")
            // `std/io.mo`'s two remaining raw-stdio natives -- the
            // byte-level half of stdio the stream primitives cannot
            // express (`read_stdin_exact`'s fill-to-n read and a real
            // stdout flush). `RawIO` natives behind `.mo` wrappers, so
            // `raw_io_passthrough`. `IO.println`/`write_stdout`/
            // `write_stderr`/`read_line` are ordinary Monad over
            // `std/stream.mo` and have no native at all.
            //
            // Deliberately NO `native_op_table` entries for these: a
            // BARE key in that table hijacks every call whose callee's
            // *textual* name matches, including the same-named `pub`
            // wrapper (`IO.is_dir`'s own bug -- see the long comment
            // above the table).
            else if String.beq target "read_stdin_exact"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_read_stdin_exact")
            else if String.beq target "flush_stdout"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_flush_stdout")
            // ─── The compiler's own remaining closure ───────────────
            // Exactly the set `validate_no_unwired_natives` reported for
            // a self-compile of `cli/src/main.mo` -- wired together so the
            // bootstrap ladder advances in ONE step (each self-compile
            // costs ~14 minutes, so a partial wiring just relocates the
            // fail-fast error rather than making progress).
            //
            // Most are backed by GENERATED IR (`runtime/src/natives.mo`,
            // built in Monad itself from the `llvm.ir` ADTs);
            // the rest are C in `runtime.c`. Which one a symbol is makes
            // no difference here -- an entry just names a symbol, and
            // `compile_native_def_wrapper_ir` emits the same wrapper
            // either way.

            // Generated IR: pure byte loops over the raw-`char*` String
            // representation.
            else if String.beq target "string_starts_with"
                then Option.some (NativeWrapKind.bool_result "monad_string_starts_with")
            else if String.beq target "string_to_list"
                then Option.some (NativeWrapKind.passthrough "monad_string_to_list")
            else if String.beq target "string_get" then Option.some (NativeWrapKind.passthrough "monad_string_get")
            // Generated IR: UTF-8 character-indexed variant of
            // `string_get` above -- `string_get_char(s, i)` counts
            // non-continuation bytes (`(b & 0xC0) != 0x80`), so `i`
            // is a character index, not the byte index
            // `string_get` takes.
            else if String.beq target "string_get_char"
                then Option.some (NativeWrapKind.passthrough "monad_string_get_char")
            // Generated IR: single-instruction integer bodies. `U8`/`U64`
            // values are unboxed i64s here and the reference applies NO
            // width mask (`core_native.rs`'s own doc comment records this
            // known gap), so plain i64 ops ARE the matching semantics.
            else if String.beq target "u8_eq" then Option.some (NativeWrapKind.bool_result "monad_u8_eq")
            else if String.beq target "u8_lt" then Option.some (NativeWrapKind.bool_result "monad_u8_lt")
            else if String.beq target "u8_gt" then Option.some (NativeWrapKind.bool_result "monad_u8_gt")
            else if String.beq target "u64_eq" then Option.some (NativeWrapKind.bool_result "monad_u64_eq")
            else if String.beq target "u8_sub" then Option.some (NativeWrapKind.passthrough "monad_u8_sub")
            else if String.beq target "u8_mul" then Option.some (NativeWrapKind.passthrough "monad_u8_mul")
            else if String.beq target "u8_div" then Option.some (NativeWrapKind.passthrough "monad_u8_div")
            else if String.beq target "u64_mod" then Option.some (NativeWrapKind.passthrough "monad_u64_mod")
            else if String.beq target "u64_div" then Option.some (NativeWrapKind.passthrough "monad_u64_div")
            // The `U64` arithmetic half, wired 2026-09-23. Raw i64 payloads
            // with no mask -- `U64` is already the full i64 width, so the
            // reference's width machinery (`int_binop_width`) is a no-op
            // for it; division/remainder (above) are the genuinely
            // unsigned arithmetic ops.
            else if String.beq target "u64_add" then Option.some (NativeWrapKind.passthrough "monad_u64_add")
            else if String.beq target "u64_sub" then Option.some (NativeWrapKind.passthrough "monad_u64_sub")
            else if String.beq target "u64_mul" then Option.some (NativeWrapKind.passthrough "monad_u64_mul")
            else if String.beq target "u64_xor" then Option.some (NativeWrapKind.passthrough "monad_u64_xor")
            else if String.beq target "u64_and" then Option.some (NativeWrapKind.passthrough "monad_u64_and")
            else if String.beq target "u64_or" then Option.some (NativeWrapKind.passthrough "monad_u64_or")
            else if String.beq target "u64_shl" then Option.some (NativeWrapKind.passthrough "monad_u64_shl")
            else if String.beq target "u64_shr" then Option.some (NativeWrapKind.passthrough "monad_u64_shr")
            // `u64_lt`/`u64_gt` are UNSIGNED compares: the reference routes
            // them through `uint_cmp` (`core_native.rs`) and the runtime
            // emits `icmp_ult`/`icmp_ugt` -- `bool_result`, like `u64_eq`.
            else if String.beq target "u64_lt" then Option.some (NativeWrapKind.bool_result "monad_u64_lt")
            else if String.beq target "u64_gt" then Option.some (NativeWrapKind.bool_result "monad_u64_gt")
            // The fixed-width unsigned family: every runtime fn masks
            // to width on both operands and the result, matching
            // `mask_to_suffix` (rust/core/src/core_native.rs) -- the
            // u8/u16 entries included since the Phase 2 emitter pass.
            // They exist because std/src/sha256.mo is written against
            // `U32` and could not be compiled at all without them.
            else if String.beq target "u8_add" then Option.some (NativeWrapKind.passthrough "monad_u8_add")
            else if String.beq target "u32_add" then Option.some (NativeWrapKind.passthrough "monad_u32_add")
            else if String.beq target "u32_sub" then Option.some (NativeWrapKind.passthrough "monad_u32_sub")
            else if String.beq target "u32_mul" then Option.some (NativeWrapKind.passthrough "monad_u32_mul")
            else if String.beq target "u32_lt" then Option.some (NativeWrapKind.bool_result "monad_u32_lt")
            else if String.beq target "u32_gt" then Option.some (NativeWrapKind.bool_result "monad_u32_gt")
            else if String.beq target "u32_and" then Option.some (NativeWrapKind.passthrough "monad_u32_and")
            else if String.beq target "u32_or" then Option.some (NativeWrapKind.passthrough "monad_u32_or")
            else if String.beq target "u32_xor" then Option.some (NativeWrapKind.passthrough "monad_u32_xor")
            else if String.beq target "u32_shl" then Option.some (NativeWrapKind.passthrough "monad_u32_shl")
            else if String.beq target "u32_shr" then Option.some (NativeWrapKind.passthrough "monad_u32_shr")
            else if String.beq target "u32_eq" then Option.some (NativeWrapKind.bool_result "monad_u32_eq")
            else if String.beq target "u8_to_u32" then Option.some (NativeWrapKind.passthrough "monad_u8_to_u32")
            else if String.beq target "i64_to_u32" then Option.some (NativeWrapKind.passthrough "monad_i64_to_u32")
            else if String.beq target "u32_to_u8" then Option.some (NativeWrapKind.passthrough "monad_u32_to_u8")
            // Division and to_string: newly reachable through the
            // interpreter (`lang/core_eval.mo` calls `U32.div`/
            // `U32.to_string` to implement the u32 natives), so the
            // compiled backend needs them too.
            else if String.beq target "u32_div" then Option.some (NativeWrapKind.passthrough "monad_u32_div")
            else if String.beq target "u32_rem" then Option.some (NativeWrapKind.passthrough "monad_u32_rem")
            else if String.beq target "u32_to_string"
                then Option.some (NativeWrapKind.passthrough "monad_u32_to_string")
            // `U64` widening (`I64.to_u64`, `std/src/number.mo`) is the
            // IDENTITY: the reference's `int_to_int(args, U64)` masks to
            // `v as u64 as i64`, which changes nothing about an i64
            // payload. It is here rather than in `native_op_table`
            // because the table's entries are all `NativeOp`s and a
            // conversion has nothing to fold -- `I64_to_u32` is wired the
            // same way, by this chain alone.
            else if String.beq target "i64_to_u64" then Option.some (NativeWrapKind.passthrough "monad_i64_to_u64")
            else if String.beq target "u8_to_u64" then Option.some (NativeWrapKind.passthrough "monad_u8_to_u64")
            // The reverse conversions (`UN.to_i64`): payload identity in
            // this backend, emitted by `runtime/src/natives.mo` beside
            // the forward pair. Added for the evaluator's `String.to_list`
            // bridge; `validate_no_unwired_natives` is what requires them
            // to be named here at all.
            else if String.beq target "u8_to_i64" then Option.some (NativeWrapKind.passthrough "monad_u8_to_i64")
            else if String.beq target "u16_to_i64" then Option.some (NativeWrapKind.passthrough "monad_u16_to_i64")
            else if String.beq target "u32_to_i64" then Option.some (NativeWrapKind.passthrough "monad_u32_to_i64")
            else if String.beq target "u64_to_i64" then Option.some (NativeWrapKind.passthrough "monad_u64_to_i64")
            // The `U16`/`I8` comparisons, same unmasked-i64 family as the
            // `U8` entries above (the reference sends every width except
            // `U32` through one generic `int_cmp`).
            else if String.beq target "u16_eq" then Option.some (NativeWrapKind.bool_result "monad_u16_eq")
            else if String.beq target "u16_lt" then Option.some (NativeWrapKind.bool_result "monad_u16_lt")
            else if String.beq target "u16_gt" then Option.some (NativeWrapKind.bool_result "monad_u16_gt")
            // The `U16` arithmetic, newly reachable from the HTTP motes
            // (`motes/http/src/wire.mo`/`uri.mo`). `passthrough`, the
            // same kind the `u8`/`u32`/`i64` arithmetic uses, and
            // `runtime/src/natives.mo`'s own comment records why the
            // emitters are unmasked: the reference masks `U32` alone.
            else if String.beq target "u16_add" then Option.some (NativeWrapKind.passthrough "monad_u16_add")
            else if String.beq target "u16_sub" then Option.some (NativeWrapKind.passthrough "monad_u16_sub")
            else if String.beq target "u16_mul" then Option.some (NativeWrapKind.passthrough "monad_u16_mul")
            else if String.beq target "u16_div" then Option.some (NativeWrapKind.passthrough "monad_u16_div")
            else if String.beq target "i8_eq" then Option.some (NativeWrapKind.bool_result "monad_i8_eq")
            else if String.beq target "i8_lt" then Option.some (NativeWrapKind.bool_result "monad_i8_lt")
            else if String.beq target "i8_gt" then Option.some (NativeWrapKind.bool_result "monad_i8_gt")
            // The `I32` comparisons and `I32`↔`I64` conversions, newly
            // reachable from `motes/tls`: OpenSSL entry points return
            // `int`, and the handshake compares it. No mk_decl -- these
            // are `define`s in the runtime module (runtime/src/natives.mo),
            // and a `declare` beside a `define` is the invalid
            // redefinition the d64 comment warns about.
            else if String.beq target "i32_eq" then Option.some (NativeWrapKind.bool_result "monad_i32_eq")
            else if String.beq target "i32_lt" then Option.some (NativeWrapKind.bool_result "monad_i32_lt")
            else if String.beq target "i32_gt" then Option.some (NativeWrapKind.bool_result "monad_i32_gt")
            else if String.beq target "i32_to_i64" then Option.some (NativeWrapKind.passthrough "monad_i32_to_i64")
            else if String.beq target "i64_to_i32" then Option.some (NativeWrapKind.passthrough "monad_i64_to_i32")
            // The signed-width ARITHMETIC (i8/i16/i32 add/sub/mul/div)
            // and the i16 comparisons. Unlike the i8/i32 comparisons
            // just above, these are runtime.c functions, not
            // `define`s in the runtime module: `LLVMType` has no `i16_`
            // and `LLVMValue` no `ashr`, so the trunc+sext canonicalization
            // `emit_i8_icmp_native` spells for i8/i32 is unspellable for
            // i16, and the arithmetic families follow the comparisons
            // into C for family coherence (runtime.c's narrow casts ARE
            // the reference's `mask_to_suffix`). Div guards the zero
            // divisor; every entry carries an mk_decl below.
            else if String.beq target "i8_add" then Option.some (NativeWrapKind.passthrough "monad_i8_add")
            else if String.beq target "i8_sub" then Option.some (NativeWrapKind.passthrough "monad_i8_sub")
            else if String.beq target "i8_mul" then Option.some (NativeWrapKind.passthrough "monad_i8_mul")
            else if String.beq target "i8_div" then Option.some (NativeWrapKind.passthrough "monad_i8_div")
            else if String.beq target "i16_add" then Option.some (NativeWrapKind.passthrough "monad_i16_add")
            else if String.beq target "i16_sub" then Option.some (NativeWrapKind.passthrough "monad_i16_sub")
            else if String.beq target "i16_mul" then Option.some (NativeWrapKind.passthrough "monad_i16_mul")
            else if String.beq target "i16_div" then Option.some (NativeWrapKind.passthrough "monad_i16_div")
            else if String.beq target "i16_eq" then Option.some (NativeWrapKind.bool_result "monad_i16_eq")
            else if String.beq target "i16_lt" then Option.some (NativeWrapKind.bool_result "monad_i16_lt")
            else if String.beq target "i16_gt" then Option.some (NativeWrapKind.bool_result "monad_i16_gt")
            else if String.beq target "i32_add" then Option.some (NativeWrapKind.passthrough "monad_i32_add")
            else if String.beq target "i32_sub" then Option.some (NativeWrapKind.passthrough "monad_i32_sub")
            else if String.beq target "i32_mul" then Option.some (NativeWrapKind.passthrough "monad_i32_mul")
            else if String.beq target "i32_div" then Option.some (NativeWrapKind.passthrough "monad_i32_div")
            // The `I64` arithmetic/comparison family -- the last group in
            // `native_op_table` (see that table's own doc comment, and
            // `runtime/src/natives.mo`'s emitters for the semantics).
            // Every one of these has a DIRECT call site all over the
            // corpus, and direct call sites inline through
            // `try_compile_inline_native_db`, so their defs' own compiled
            // bodies were never reached in ordinary code -- which is why
            // this group is the one that outlived every earlier wiring
            // pass. A VALUE-position reference reads the def, and the def
            // was the generic hole-bodied "return Unit" stub; a stub
            // result consumed as a `Bool` (`if f x y then ...`) then
            // answered FALSE for every operand pair, equal or not. Live
            // consequence: `lang/src/core_eval.mo` passes `I64.beq` into
            // `native_i64_bool_binop` as a first-class argument, so the
            // self-hosted meta-evaluator computed `0 == 0` as false and
            // every `#[derive]`d `BEq`/`BOrd` body silently took its
            // "different constructor" arm.
            else if String.beq target "i64_add" then Option.some (NativeWrapKind.passthrough "monad_i64_add")
            else if String.beq target "i64_sub" then Option.some (NativeWrapKind.passthrough "monad_i64_sub")
            else if String.beq target "i64_mul" then Option.some (NativeWrapKind.passthrough "monad_i64_mul")
            else if String.beq target "i64_div" then Option.some (NativeWrapKind.passthrough "monad_i64_div")
            else if String.beq target "i64_rem" then Option.some (NativeWrapKind.passthrough "monad_i64_rem")
            else if String.beq target "i64_and" then Option.some (NativeWrapKind.passthrough "monad_i64_and")
            else if String.beq target "i64_or" then Option.some (NativeWrapKind.passthrough "monad_i64_or")
            else if String.beq target "i64_xor" then Option.some (NativeWrapKind.passthrough "monad_i64_xor")
            else if String.beq target "i64_shl" then Option.some (NativeWrapKind.passthrough "monad_i64_shl")
            else if String.beq target "i64_shr" then Option.some (NativeWrapKind.passthrough "monad_i64_shr")
            else if String.beq target "i64_eq" then Option.some (NativeWrapKind.bool_result "monad_i64_eq")
            else if String.beq target "i64_lt" then Option.some (NativeWrapKind.bool_result "monad_i64_lt")
            else if String.beq target "i64_gt" then Option.some (NativeWrapKind.bool_result "monad_i64_gt")
            // `F64` (`init/number.mo`): the family that used to be named
            // here only as the reason this backend had no floating point
            // at all. An F64 value is its IEEE-754 BIT PATTERN in an
            // ordinary i64 payload, so every one of these is an ordinary
            // i64-in/i64-out C call and the `NativeWrapKind`s are the
            // same ones the integer families use -- `passthrough` for the
            // arithmetic and the two conversions, `bool_result` for the
            // comparisons (`F64.beq`/`blt`/`bgt` really are `Bool`).
            // runtime.c's F64 section is where the bit patterns are
            // unpacked; its own comment records why the semantics there
            // are C arithmetic rather than something hand-rolled.
            else if String.beq target "f64_add" then Option.some (NativeWrapKind.passthrough "monad_f64_add")
            else if String.beq target "f64_sub" then Option.some (NativeWrapKind.passthrough "monad_f64_sub")
            else if String.beq target "f64_mul" then Option.some (NativeWrapKind.passthrough "monad_f64_mul")
            else if String.beq target "f64_div" then Option.some (NativeWrapKind.passthrough "monad_f64_div")
            else if String.beq target "f64_eq" then Option.some (NativeWrapKind.bool_result "monad_f64_eq")
            else if String.beq target "f64_lt" then Option.some (NativeWrapKind.bool_result "monad_f64_lt")
            else if String.beq target "f64_gt" then Option.some (NativeWrapKind.bool_result "monad_f64_gt")
            else if String.beq target "f64_to_string"
                then Option.some (NativeWrapKind.passthrough "monad_f64_to_string")
            // `f64_of_string` is the one member of this family with no
            // `#[native]` def behind it in `init/number.mo`: the COMPILER
            // calls it, to lower a float literal (`codegen/emit.mo`'s
            // `compile_lit_ir`), so its call site is a compiler-internal
            // def rather than a number.mo one. Same convention, same
            // table -- a native reached from a def the compiler compiles
            // is an ordinary native.
            else if String.beq target "f64_of_string"
                then Option.some (NativeWrapKind.passthrough "monad_f64_of_string")
            // `F32` (`init/number.mo`): the f64 family's single-precision
            // sibling, same conventions end to end -- an F32 value is its
            // f32-ROUNDED double's bit pattern in an i64 payload
            // (runtime.c's monad_f32_unbits/bits pair), `passthrough` for
            // the arithmetic and formatting, `bool_result` for the
            // comparisons. All runtime.c functions, so all of these
            // carry mk_decl entries below.
            else if String.beq target "f32_add" then Option.some (NativeWrapKind.passthrough "monad_f32_add")
            else if String.beq target "f32_sub" then Option.some (NativeWrapKind.passthrough "monad_f32_sub")
            else if String.beq target "f32_mul" then Option.some (NativeWrapKind.passthrough "monad_f32_mul")
            else if String.beq target "f32_div" then Option.some (NativeWrapKind.passthrough "monad_f32_div")
            else if String.beq target "f32_eq" then Option.some (NativeWrapKind.bool_result "monad_f32_eq")
            else if String.beq target "f32_lt" then Option.some (NativeWrapKind.bool_result "monad_f32_lt")
            else if String.beq target "f32_gt" then Option.some (NativeWrapKind.bool_result "monad_f32_gt")
            else if String.beq target "f32_to_string"
                then Option.some (NativeWrapKind.passthrough "monad_f32_to_string")
            else if String.beq target "f64_to_f32" then Option.some (NativeWrapKind.passthrough "monad_f64_to_f32")
            else if String.beq target "f32_to_f64" then Option.some (NativeWrapKind.passthrough "monad_f32_to_f64")
            else if String.beq target "i64_to_f64" then Option.some (NativeWrapKind.passthrough "monad_i64_to_f64")
            else if String.beq target "f64_to_i64" then Option.some (NativeWrapKind.passthrough "monad_f64_to_i64")
            // The bit-pattern pair (`init/src/number.mo`): `F64.to_bits`/
            // `of_bits` and `F32.to_bits`/`of_bits`
            // (`implementations/float-bit-conversions.md`, mlir-codegen
            // Phase 2's F32-scalar prerequisite). All four are pure
            // i64-word-in/i64-word-out, so `passthrough` is right: no
            // boxing, no allocation. `F32.to_bits`'s declared `U32` result
            // is a .mo-side type only -- the runtime hands back the
            // zero-extended 32-bit pattern in the uniform word.
            else if String.beq target "f64_to_bits" then Option.some (NativeWrapKind.passthrough "monad_f64_to_bits")
            else if String.beq target "f64_of_bits" then Option.some (NativeWrapKind.passthrough "monad_f64_of_bits")
            else if String.beq target "f32_to_bits" then Option.some (NativeWrapKind.passthrough "monad_f32_to_bits")
            else if String.beq target "f32_of_bits" then Option.some (NativeWrapKind.passthrough "monad_f32_of_bits")
            // `bench_report` is a documented stub (0 / true). `Bench` is
            // a measurement API, never load-bearing for correctness, and
            // a typed zero keeps `--verbose` compiles from crashing on a
            // Unit stub.
            else if String.beq target "bench_report" then Option.some (NativeWrapKind.bool_result "monad_bench_report")
            else if String.beq target "process_id" then Option.some (NativeWrapKind.passthrough "monad_process_id")
            // The OS floor (`sys/src/raw.mo`): one entry point for the scalar
            // syscalls, `-errno` on failure.
            else if String.beq target "sys_int" then Option.some (NativeWrapKind.raw_io_passthrough "monad_sys_int")
            else if String.beq target "sys_str" then Option.some (NativeWrapKind.raw_io_passthrough "monad_sys_str")
            else if String.beq target "sys_stat" then Option.some (NativeWrapKind.raw_io_passthrough "monad_sys_stat")
            // The directory stream (`Dir` is the `DIR*` word compiled).
            else if String.beq target "sys_dir_open"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_sys_dir_open")
            else if String.beq target "sys_dir_next"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_sys_dir_next")
            else if String.beq target "sys_dir_close"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_sys_dir_close")
            else if String.beq target "build_commit" then Option.some (NativeWrapKind.passthrough "monad_build_commit")
            // C: libc-shaped or growable-buffer-shaped.
            else if String.beq target "string_to_lowercase"
                then Option.some (NativeWrapKind.passthrough "monad_string_to_lowercase")
            else if String.beq target "string_from_list"
                then Option.some (NativeWrapKind.passthrough "monad_string_from_list")
            // `#[native i64_to_string]` (`I64.to_string`, init/number.mo)
            // was the ONE member of this formatting family missing an
            // entry -- i32/u8/u64 just below all have one. `I64_to_string`
            // is in `native_op_table`, so every DIRECT call inlines and
            // works; only a VALUE-position reference fell through to the
            // "return Unit" stub and silently yielded an empty string.
            // Measured 2026-09-19: `list_show I64.to_string [42]` printed
            // `[]` instead of `[42]`, the emitted def's whole body being
            // `%t4 = call i64 @alloc_constructor(i64 0, i64 0)`; the
            // corpus repro is `std/src/list_tests1.mo`'s two
            // `list_show I64.to_string` tests, which is also why it went
            // unnoticed -- the direct-call path hides it.
            else if String.beq target "i64_to_string"
                then Option.some (NativeWrapKind.passthrough "monad_i64_to_string")
            else if String.beq target "i32_to_string"
                then Option.some (NativeWrapKind.passthrough "monad_i32_to_string")
            // The narrower signed formatters, same canonicalize-then-print
            // shape (runtime_libc.c delegates to monad_i64_to_string after
            // the narrow cast); web does the same in platform_web.c.
            else if String.beq target "i8_to_string" then Option.some (NativeWrapKind.passthrough "monad_i8_to_string")
            else if String.beq target "i16_to_string"
                then Option.some (NativeWrapKind.passthrough "monad_i16_to_string")
            // Unsigned formatting: a U64 near the top of its range is a
            // NEGATIVE i64 in this backend's uniform representation, so
            // these can't share `monad_i64_to_string`. `U16.to_string`
            // joins them -- same reason (a 16-bit-truncated unsigned
            // decimal), newly reached by the HTTP motes' URL rendering
            // and `Wire.format_request`.
            else if String.beq target "u8_to_string" then Option.some (NativeWrapKind.passthrough "monad_u8_to_string")
            else if String.beq target "u16_to_string"
                then Option.some (NativeWrapKind.passthrough "monad_u16_to_string")
            else if String.beq target "u64_to_string"
                then Option.some (NativeWrapKind.passthrough "monad_u64_to_string")
            // `U64.bits_of_string` (`init/number.mo`): the parse half of
            // the `monad_u64_to_string` pair above, in the same
            // text-to-bits shape as `monad_f64_of_string` below. A
            // runtime facility with no compiler caller (the parser's
            // u64 gate reuses its own digit fold); the String argument and I64 result are both one word under
            // the native ABI, so `passthrough` is the wrap.
            else if String.beq target "string_to_u64_bits"
                then Option.some (NativeWrapKind.passthrough "monad_string_to_u64_bits")
            // (`exec_cmd` used to have an entry here. It is ordinary
            // Monad over `proc_spawn` + `proc_wait` now, so there is no
            // `monad_exec_cmd` call to name -- and never was one in
            // `native_op_table`, which is why nothing inlined past it.
            // The operation is still the ladder's load-bearing one:
            // `llvm/src/link.mo` shells out to `llc`/`clang` through it.)
            else if String.beq target "exec_child_output"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_exec_child_output")
            // The piped-subprocess family (std/process.mo,
            // agent-skills.md Phase 4) -- `proc_spawn`, `proc_wait`, and
            // `proc_stream_fd`, which hands out an `FdStream` view of one
            // pipe so the stream natives below do the reading and
            // writing. All three are `RawIO`-returning C functions that
            // build their own `Result`/`I64` payloads from the fixed
            // prelude tags, so all three take `raw_io_passthrough`: one
            // `RawIO.io` wrap, with the user-facing `IO` built by the
            // `Proc.*` wrappers in process.mo. `proc_stream_fd`'s second
            // arg picks the stream (0 = stdin, 1 = stdout, 2 = stderr)
            // and `proc_wait`'s picks the disposition (0 = reap,
            // 1 = SIGKILL-then-reap) -- twin natives merged behind an I64
            // flag rather than duplicated. Deliberately no
            // `native_op_table` entries, for the same reason the
            // raw-stdio group above has none: a bare key in that table
            // hijacks every same-named textual callee.
            else if String.beq target "proc_spawn"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_proc_spawn")
            else if String.beq target "proc_stream_fd"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_proc_stream_fd")
            else if String.beq target "proc_wait" then Option.some (NativeWrapKind.raw_io_passthrough "monad_proc_wait")
            else if String.beq target "proc_kill_group"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_proc_kill_group")
            // `term_ctl : I64 -> I64 -> RawIO I64` (motes/tui/src/
            // terminal.mo) -- the tui mote's ONE terminal-control
            // native: cbreak enter/leave, TIOCGWINSZ and stdin-poll
            // merged behind an I64 op flag (the second i64 is the
            // poll timeout; the mode/size ops ignore it),
            // the same one-entry-point-one-flag shape the proc family
            // just above set. `raw_io_passthrough` (one `RawIO.io` wrap;
            // the `Terminal.*` wrappers add the `IO.mk`), and
            // deliberately no `native_op_table` key, for the same
            // hijack reason as the proc family.
            else if String.beq target "term_ctl" then Option.some (NativeWrapKind.raw_io_passthrough "monad_term_ctl")
            // `IO.get_env` (std/io.mo) -- `IO (Option String)`: the raw
            // result is a real `Option` Constructor built in runtime.c
            // (some=4/none=3, the same fixed tags `monad_array_get` and
            // runtime.mo's `rt_tag_some`/`rt_tag_none` use), so plain
            // `raw_io_passthrough` (one `RawIO.io` wrap) like `list_dir`.
            // Wired because `std/ansi.mo`'s `colors_enabled` reads
            // NO_COLOR/FORCE_COLOR/TERM through it, and the compiler's
            // own `--verbose` stage trace (std/src/log.mo) colorizes through
            // that.
            // The async runtime (`std/concurrent/{fiber,combine}.mo`).
            // All eight are `RawIO` natives behind `.mo` wrappers: the
            // runtime call's raw result is wrapped ONCE as `RawIO.io`,
            // and the wrapper adds `IO.mk`. `await_fiber` and
            // `poll_fiber` return a raw `Result I64 A` (poll: `Option`
            // of it); the rest return a handle, a value or Unit.
            //
            // The handles themselves are opaque: `Fiber`/`Scope` values
            // are raw runtime pointers, never constructors, which is why
            // nothing here needs a `constructor_tag` lookup for them.
            // `Fiber`'s own module says so ("Fiber handles are opaque
            // runtime objects; do not pattern match on them").
            else if String.beq target "fork_io" then Option.some (NativeWrapKind.raw_io_passthrough "monad_fork_io")
            // `fiber_wait_any`: the one primitive `race`/`select`/`timeout`
            // park on instead of polling. A raw i64 index, so the same
            // one-`RawIO.io` wrap as its siblings.
            else if String.beq target "fiber_wait_any"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_fiber_wait_any")
            else if String.beq target "await_fiber"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_await_fiber")
            else if String.beq target "cancel_fiber"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_cancel_fiber")
            // `pollFiber`'s raw native, await's non-blocking sibling:
            // the async event-loop primitive tui's `Cmd.perform_async`
            // and weaver's turn loop poll every tick (weaver.md Phase 12).
            else if String.beq target "poll_fiber"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_poll_fiber")
            else if String.beq target "sleep_io" then Option.some (NativeWrapKind.raw_io_passthrough "monad_sleep_io")
            else if String.beq target "scope_new" then Option.some (NativeWrapKind.raw_io_passthrough "monad_scope_new")
            else if String.beq target "scope_fork"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_scope_fork")
            else if String.beq target "scope_drop"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_scope_drop")
            // `std/concurrent/channel.mo` -- an MVar-style channel. All
            // four are `RawIO` natives behind `.mo` wrappers: the runtime
            // returns the raw handle/value/`Option` pointer and the
            // backend adds one `RawIO.io`. `channel_put`'s result is the
            // Unit constructor. Native targets only (no threads on wasm).
            else if String.beq target "channel_new"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_channel_new")
            else if String.beq target "channel_put"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_channel_put")
            else if String.beq target "channel_take"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_channel_take")
            else if String.beq target "channel_try_take"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_channel_try_take")
            // `Channel.take_any`/`select`: block until any listed channel
            // holds a value. The raw payload is the value word, or NULL
            // for "cancelled / empty list", which the `.mo` wrapper turns
            // into an `Option`.
            else if String.beq target "channel_take_any"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_channel_take_any")
            // The TCP family (`std/io.mo`'s `#[native "tcp_*"]` defs,
            // reached by `motes/moon`'s server and `motes/moose`'s
            // client). They are `RawIO` natives behind `.mo` wrappers, so
            // `raw_io_passthrough`, like the `stream_*` family below that
            // reads, writes and closes what they open. A connection or
            // listener is an `FdStream`, whose runtime value is the file
            // descriptor itself. `tcp_connect` is NOT here: it is the
            // zero-deadline spelling of `tcp_connect_timeout`, composed
            // in `std/io.mo`, so one native serves both contracts.
            //
            // There is no Rust-host half to mirror: the reference
            // deliberately does not implement TCP (its maintenance cost
            // was not worth a second implementation), so this backend is
            // TCP's only implementation and `runtime/src/runtime.c`'s
            // comments are its specification.
            else if String.beq target "tcp_connect_timeout"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_tcp_connect_timeout")
            else if String.beq target "tcp_listen"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_tcp_listen")
            else if String.beq target "tcp_listen_on"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_tcp_listen_on")
            else if String.beq target "tcp_accept"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_tcp_accept")
            else if String.beq target "tcp_local_port"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_tcp_local_port")
            // `Ptr.null` (init/prelude.mo) -- the NULL pointer for the C
            // FFI's callback arguments. `passthrough` with zero params:
            // the call's result IS the def's value, the raw word 0.
            else if String.beq target "ptr_null" then Option.some (NativeWrapKind.passthrough "monad_ptr_null")
            // `Ptr.is_null` (init/src/prelude.mo): the ONLY null test Monad
            // code has, since `Ptr` is `#[opaque]` and has no `BEq` instance.
            // `bool_result`, not `passthrough`: `monad_ptr_is_null` is a plain
            // 0/1 `int64_t`, and a raw 0/1 is not a valid `Bool` value in this
            // backend (`Bool` is a tagged constructor) -- see
            // `NativeWrapKind.bool_result`'s own doc comment.
            else if String.beq target "ptr_is_null" then Option.some (NativeWrapKind.bool_result "monad_ptr_is_null")
            // `std/dl.mo`'s handle null tests and call-through bridges.
            // `dl_library_is_null`/`dl_sym_is_null` are `bool_result`
            // (plain 0/1); the six `dl_call*` are `raw_io_passthrough`
            // because the CALLEE is arbitrary foreign code, which is the
            // definition of side-effecting.
            else if String.beq target "dl_library_is_null"
                then Option.some (NativeWrapKind.bool_result "monad_dl_library_is_null")
            else if String.beq target "dl_sym_is_null"
                then Option.some (NativeWrapKind.bool_result "monad_dl_sym_is_null")
            else if String.beq target "dl_call0_i"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_dl_call0_i")
            else if String.beq target "dl_call0_s"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_dl_call0_s")
            else if String.beq target "dl_call1_i"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_dl_call1_i")
            else if String.beq target "dl_call1_s"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_dl_call1_s")
            else if String.beq target "dl_call1_v"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_dl_call1_v")
            else if String.beq target "dl_call1_sv"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_dl_call1_sv")
            else if String.beq target "dl_call0_v"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_dl_call0_v")
            else if String.beq target "dl_call2_ii"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_dl_call2_ii")
            // The CAPABILITY calls (`motes/dl`'s `Capabilities`): the address of
            // a host function the loader was handed as a plain C function
            // pointer, not a DSO symbol. Same shape as the `dl_call*` bridges
            // and for the same reason -- the callee is arbitrary foreign code,
            // which is the definition of side-effecting.
            else if String.beq target "cap_call1_i"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_cap_call1_i")
            else if String.beq target "cap_call1_v"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_cap_call1_v")
            // The HOST's own `alloc`/`free`, as addresses. A native rather than
            // an `#[extern "c"]` declaration, because an extern would bind the
            // symbol at LINK time and these two are what a plugin resolves from
            // the host's dynamic table at `dlopen`; taking their address here is
            // what makes the two paths the same function.
            else if String.beq target "cap_host_alloc"
                then Option.some (NativeWrapKind.passthrough "monad_cap_host_alloc")
            else if String.beq target "cap_host_free"
                then Option.some (NativeWrapKind.passthrough "monad_cap_host_free")
            // The ADDRESSES, which is what a capability struct holds. A def
            // written as `:= cap_host_alloc_raw Unit.unit` CALLS the native; these
            // two exist so a host can take the function's address instead.
            else if String.beq target "cap_host_alloc_addr"
                then Option.some (NativeWrapKind.passthrough "monad_cap_host_alloc_addr")
            else if String.beq target "cap_host_free_addr"
                then Option.some (NativeWrapKind.passthrough "monad_cap_host_free_addr")
            // The counter the Phase 3 gate reads, and the word/`Ptr` cast the
            // capability struct needs. `ptr_of_word` is pure (a
            // reinterpretation); the count is a pure READ of a process-wide
            // number, so both stay `passthrough`.
            else if String.beq target "cap_alloc_count"
                then Option.some (NativeWrapKind.passthrough "monad_cap_alloc_count")
            else if String.beq target "ptr_of_word" then Option.some (NativeWrapKind.passthrough "monad_ptr_of_word")
            else if String.beq target "word_of_ptr" then Option.some (NativeWrapKind.passthrough "monad_word_of_ptr")
            // `Ptr.minus_one` (init/prelude.mo) -- the fixed (void*)-1
            // sentinel. Zero params; the call's result is the def's value.
            else if String.beq target "ptr_minus_one"
                then Option.some (NativeWrapKind.passthrough "monad_ptr_minus_one")
            // `std/bytebuf.mo`'s eight `#[native "bytebuf_*"]` defs -- a
            // flat byte buffer the FFI can address (motes/tls's
            // `SSL_read`/`SSL_write`). Compiled, a `ByteBuf` is a pointer
            // to a `BufObj` (runtime.c: element kind, recorded length,
            // 64-byte-aligned payload); the four side-effecting ones are
            // `raw_io_passthrough` like the TCP family (their `.mo`
            // wrappers add `IO.mk`), `ptr` and `length`
            // are pure and stay bare `passthrough`es, and the two
            // `RawIO` text-bridge ones below are `raw_io_passthrough`.
            else if String.beq target "bytebuf_alloc"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_bytebuf_alloc")
            else if String.beq target "bytebuf_of_list"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_bytebuf_of_list")
            else if String.beq target "bytebuf_to_list"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_bytebuf_to_list")
            else if String.beq target "bytebuf_free"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_bytebuf_free")
            else if String.beq target "bytebuf_ptr" then Option.some (NativeWrapKind.passthrough "monad_bytebuf_ptr")
            else if String.beq target "bytebuf_take_ptr"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_take_ptr")
            else if String.beq target "bytebuf_len" then Option.some (NativeWrapKind.passthrough "monad_bytebuf_len")
            // `std/buf.mo`: the typed `Buf E`, which is the `ByteBuf` heap
            // kind generalised by `elem_kind`. SAME wrap-kind vocabulary as
            // bytebuf -- every one of these is an i64 word either way (a
            // buffer is a word, an index is a word, and a float is its bit
            // pattern), so the only distinction needed is whether the def
            // mutates. The `new_*`/`set_*`/`copy_into` families return
            // `RawIO`, hence `raw_io_passthrough`; `len`/`elem_kind`/
            // `get_*`/`data_ptr` are pure reads, hence `passthrough`.
            else if String.beq target "buf_new_i64"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_new_i64")
            else if String.beq target "buf_new_f64"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_new_f64")
            else if String.beq target "buf_new_f32"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_new_f32")
            else if String.beq target "buf_new_i32"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_new_i32")
            else if String.beq target "buf_new_u8"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_new_u8")
            else if String.beq target "buf_of_list"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_of_list")
            else if String.beq target "buf_of_bytebuf"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_of_bytebuf")
            else if String.beq target "buf_len" then Option.some (NativeWrapKind.passthrough "monad_buf_len")
            else if String.beq target "buf_elem_kind"
                then Option.some (NativeWrapKind.passthrough "monad_buf_elem_kind")
            else if String.beq target "buf_get_i64" then Option.some (NativeWrapKind.passthrough "monad_buf_get_i64")
            else if String.beq target "buf_set_i64"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_set_i64")
            else if String.beq target "buf_get_f64" then Option.some (NativeWrapKind.passthrough "monad_buf_get_f64")
            else if String.beq target "buf_set_f64"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_set_f64")
            else if String.beq target "buf_get_f32" then Option.some (NativeWrapKind.passthrough "monad_buf_get_f32")
            else if String.beq target "buf_set_f32"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_set_f32")
            else if String.beq target "buf_get_i32" then Option.some (NativeWrapKind.passthrough "monad_buf_get_i32")
            else if String.beq target "buf_set_i32"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_set_i32")
            else if String.beq target "buf_get_u8" then Option.some (NativeWrapKind.passthrough "monad_buf_get_u8")
            else if String.beq target "buf_set_u8"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_set_u8")
            else if String.beq target "buf_data_ptr" then Option.some (NativeWrapKind.passthrough "monad_buf_data_ptr")
            else if String.beq target "buf_copy_into"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_copy_into")
            // `buf_blend_mask` (`init/buf.mo`): the coverage-mask composite
            // behind `canopy_raster`'s glyph blit. `RawIO Unit` -- it writes
            // through a `Shared (Buf U8)`, which is `Copy`, so there is no
            // linear handle to launder the write through (AGENTS.md's
            // linear-mutation escape does not apply). Returns the empty
            // `Unit` constructor, so `raw_io_passthrough` is the right kind.
            else if String.beq target "buf_blend_mask"
            then Option.some (NativeWrapKind.raw_io_passthrough "monad_buf_blend_mask")
            // The text bridge (`ByteBuf.to_string`/`of_string`): `RawIO`
            // natives behind `.mo` wrappers, so `raw_io_passthrough` --
            // the C side hands back a bare string / `BufObj` pointer.
            else if String.beq target "bytebuf_to_string"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_bytebuf_to_string")
            else if String.beq target "bytebuf_of_string"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_bytebuf_of_string")
            // `ByteBuf.truncate`'s raw half: a `RawIO Unit`, same kind.
            else if String.beq target "bytebuf_truncate"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_bytebuf_truncate")
            else if String.beq target "bytebuf_copy_into"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_bytebuf_copy_into")
            // The `_own` targets: the SAME C symbols as their `IO`-typed
            // twins, but the def is pure and threads the handle, so the wrap
            // kind is bare `passthrough`. Not a new native --
            // `runtime_declarations` already declares each `monad_*` symbol,
            // and the dispatch only differs by target. Deleted at finalize,
            // when the `_own` names become canonical and the originals flip to
            // `passthrough`.
            else if String.beq target "bytebuf_alloc_own"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_alloc")
            else if String.beq target "bytebuf_of_list_own"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_of_list")
            else if String.beq target "bytebuf_of_string_own"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_of_string")
            else if String.beq target "bytebuf_to_list_own"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_to_list")
            else if String.beq target "bytebuf_to_string_own"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_to_string")
            else if String.beq target "bytebuf_free_own"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_free")
            else if String.beq target "bytebuf_truncate_own"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_truncate")
            else if String.beq target "bytebuf_copy_into_own"
                then Option.some (NativeWrapKind.passthrough "monad_bytebuf_copy_into")
            else if String.beq target "buf_new_i64_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_new_i64")
            else if String.beq target "buf_new_f64_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_new_f64")
            else if String.beq target "buf_new_f32_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_new_f32")
            else if String.beq target "buf_new_i32_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_new_i32")
            else if String.beq target "buf_new_u8_own" then Option.some (NativeWrapKind.passthrough "monad_buf_new_u8")
            else if String.beq target "buf_of_list_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_of_list")
            else if String.beq target "buf_of_bytebuf_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_of_bytebuf")
            else if String.beq target "buf_set_i64_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_set_i64")
            else if String.beq target "buf_set_f64_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_set_f64")
            else if String.beq target "buf_set_f32_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_set_f32")
            else if String.beq target "buf_set_i32_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_set_i32")
            else if String.beq target "buf_set_u8_own" then Option.some (NativeWrapKind.passthrough "monad_buf_set_u8")
            else if String.beq target "buf_copy_into_own"
                then Option.some (NativeWrapKind.passthrough "monad_buf_copy_into")
            // `std/stream.mo`'s byte streams: the five effectful ones are
            // `RawIO` natives behind `.mo` wrappers (`raw_io_passthrough`;
            // the `Result`/`Unit`/fd words come back raw), and `std_fd` is
            // pure, so a bare `passthrough` -- the fd IS the value.
            else if String.beq target "stream_open"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_open")
            else if String.beq target "stream_read"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_read")
            else if String.beq target "stream_write"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_write")
            else if String.beq target "stream_close"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_close")
            else if String.beq target "stream_fd" then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_fd")
            else if String.beq target "stream_poll"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_poll")
            else if String.beq target "stream_seek"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_seek")
            else if String.beq target "stream_set_timeout"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_set_timeout")
            else if String.beq target "stream_read_line"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_stream_read_line")
            else if String.beq target "std_fd" then Option.some (NativeWrapKind.passthrough "monad_std_fd")
            // `std/watch.mo`'s inotify family: four `RawIO` natives behind
            // `.mo` wrappers, all `raw_io_passthrough` (the `Result`, the
            // fd/`BufObj` words and the `Unit` come back raw). A watch IS an
            // `FdStream`, so no handle type is involved.
            else if String.beq target "inotify_init"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_inotify_init")
            else if String.beq target "inotify_add_watch"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_inotify_add_watch")
            else if String.beq target "inotify_rm_watch"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_inotify_rm_watch")
            else if String.beq target "inotify_read"
                then Option.some (NativeWrapKind.raw_io_passthrough "monad_inotify_read")
            else Option.none,
    }

#[partial]
def mk_decl (name : String) (params : List String) (ret_ty : String) : LLVMDeclaration :=
    LLVMDeclaration.mk name params ret_ty

/// The `declare` list for `kind`: the same C symbols everywhere, except
/// that the natives whose IR calls are typed `i64` are declared `i64` on
/// wasm (wasm-ld checks signatures; native llc tolerates the historical
/// `void` mismatch).
#[partial]
/// The default build's declaration list: ownership declarations omitted,
/// so its IR stays byte-identical to the pre-ownership compiler.
pub def runtime_declarations_for (kind : TargetKind) : List LLVMDeclaration :=
    runtime_declarations_for_with_ownership kind false

pub def runtime_declarations_for_with_ownership (kind : TargetKind) (ownership_on : Bool) : List LLVMDeclaration :=
    // CONVENTION: every parameter and return type below is i64. The
    // backend holds Strings (and pointers generally) as raw i64 values
    // ("a String is always a bare char*/i64", `NativeWrapKind`'s own doc
    // comment), so EVERY emitter -- `compile_native_def_wrapper_ir` (all
    // `NativeWrapKind`s), the `native_op` paths, the generated natives
    // -- types its calls with `LLVMType.i64_`, and a declare typed any
    // other way (`i8*` used to appear here, copied from the C header
    // shapes) silently mismatches every call site of that native in the
    // emitted module. The current `llc` (21.1.8) happens to accept a
    // mismatched direct call (verified: the call survives into real
    // assembly; the v28 binary built and ran with dozens of them), but
    // it is malformed IR per the spec and a stricter parser could
    // reject it. `test_runtime_decls_i64_convention` pins this.
    let void_ret : String := if TargetKind.is_wasm kind then "i64" else "void" in
    let d1 := mk_decl "monad_alloc" (List.cons "i64" List.empty) "i64" in
    let d2 := mk_decl "monad_retain" (List.cons "i64" List.empty) "void" in
    let d3 := mk_decl "monad_release" (List.cons "i64" List.empty) "void" in
    let d7c := mk_decl "monad_string_hash" (List.cons "i64" List.empty) "i64" in
    let d7d := mk_decl "monad_current_time" List.empty "i64" in
    let d7e := mk_decl "monad_current_time_nano" List.empty "i64" in
    let d7f := mk_decl "monad_clock_now" ["i64"] "i64" in
    let d8 := mk_decl "alloc_closure" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) "i64" in
    let d9 := mk_decl "alloc_constructor" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d10 := mk_decl "alloc_string" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // Tag/field accessors for match dispatch (compile_case_arms_ir) --
    // there's no other way to read back what an already-allocated value
    // was tagged/constructed with.
    let d11 := mk_decl "monad_get_tag" (List.cons "i64" List.empty) "i64" in
    let d12 := mk_decl "monad_get_field" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // Writes a constructor's field at allocation time (compile_con_ir) --
    // alloc_constructor only ever allocates space, it has no way to
    // accept field values itself.
    let d13 := mk_decl "monad_set_field" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) void_ret in
    // Fixed-arity indirect-call trampolines for a boxed, zero-capture
    // closure value (runtime.c's apply_closureN family) -- see that
    // file's own doc comment on the family. Used by
    // compile_general_db_call's callee dispatch whenever the callee is a
    // computed value rather than a statically-known global name.
    let d14 := mk_decl "apply_closure1" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d15 := mk_decl "apply_closure2" (apply_closure_arg_types 2) "i64" in
    let d16 := mk_decl "apply_closure3" (apply_closure_arg_types 3) "i64" in
    let d17 := mk_decl "apply_closure4" (apply_closure_arg_types 4) "i64" in
    let d18 := mk_decl "apply_closure5" (apply_closure_arg_types 5) "i64" in
    let d19 := mk_decl "apply_closure6" (apply_closure_arg_types 6) "i64" in
    let d20 := mk_decl "apply_closure7" (apply_closure_arg_types 7) "i64" in
    let d21 := mk_decl "apply_closure8" (apply_closure_arg_types 8) "i64" in
    // `I64.to_string` (init/number.mo) is, like `I64.add`, a
    // native-signature-only def with no `:=` body at all -- unlike
    // `I64.add`, it had no runtime backing whatsoever (no C function,
    // no NativeOp variant), so every call to it -- reached only once
    // `lookup_native_any`'s I64_add-style fast path was fixed to
    // actually fire, see that fix's own doc comment -- fell through to
    // the same "Term.hole compiles as a bogus Unit stub" bug: `println
    // (I64.to_string n)` printed nothing at all (a real, hand-compiled
    // repro). `monad_i64_to_string` (runtime.c) is the actual
    // implementation; `test_compile_i64_to_string_native`
    // (codegen/test/compile_tests.mo) is its regression test.
    // i64, not the C header's `char*` -- see the CONVENTION comment at
    // the head of this list (the returned char* IS the String value,
    // held as i64, and every call site types it i64).
    let d22 := mk_decl "monad_i64_to_string" (List.cons "i64" List.empty) "i64" in
    // `Term.ntv`/`compile_ntv_ir`'s generic native-call mechanism (used
    // for every `#[native ...]`-attributed def, e.g. `String.length`)
    // emits a bare `call i64 @monad_<name>(...)` with no accompanying
    // `declare` of its own -- unlike a genuinely first-referenced-by-call
    // symbol in ordinary C, LLVM's textual IR does NOT implicitly
    // synthesize a declaration for it (confirmed via a direct repro: omitting
    // this line reproduced the exact same "use of undefined value
    // '@monad_string_length'" `llc` failure `monad_i64_to_string` (just
    // above) needed its own explicit declare entry to avoid) -- every
    // native this module ever calls needs its own entry here regardless
    // of which of the two parallel native-dispatch mechanisms
    // (`lookup_native_any` vs. `Term.ntv`) it goes through.
    let d23 := mk_decl "monad_string_length" (List.cons "i64" List.empty) "i64" in
    // `monad_string_count_newlines`/`monad_string_trailing_chars`
    // (runtime.c) -- two args, same i64-not-`char*` convention as d23.
    let d23a := mk_decl "monad_string_count_newlines" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d23b := mk_decl "monad_string_trailing_chars" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // `monad_string_has_index` (runtime.c): the runtime IR's `String.get`
    // bounds check; generated IR calls it, so it needs a declare too.
    let d23c := mk_decl "monad_string_has_index" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // `monad_string_byte_at` (runtime_core.c): the O(1), bounds-free byte read
    // `json`'s scanner uses. Same "no implicit declare" requirement as d23c.
    let d23d := mk_decl "monad_string_byte_at" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // Same requirement as `monad_string_length` just above --
    // `compile_native_def_wrapper_ir`'s own `call` (the "native def
    // compiles to a real wrapper" fix) hits the identical "no implicit
    // declare" gap.
    let d24 := mk_decl "monad_string_concat" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d24b := mk_decl "monad_string_concat_list" (List.cons "i64" List.empty) "i64" in
    let d25 := mk_decl "monad_string_eq" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // Closure free-variable capture (see `monad_closure_get_env`/
    // `monad_closure_set_env`, `runtime.c`, and `compile_db_lam_ir`'s
    // own doc comment above).
    let d26 := mk_decl "monad_closure_get_env" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d27 := mk_decl "monad_closure_set_env" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) void_ret in
    // Same "no implicit declare" requirement as every other native above
    // -- `monad_string_slice`/`monad_string_drop` (runtime.c) were added
    // together with their own `native_runtime_fn_name` wiring, see that
    // wiring's own doc comment.
    let d28 := mk_decl "monad_string_slice" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) "i64" in
    let d29 := mk_decl "monad_string_drop" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // Same "no implicit declare" requirement as every other native above
    // -- `monad_string_lt`/`monad_string_gt` (runtime.c) were added
    // together with their own `native_runtime_fn_name` wiring, see that
    // wiring's own doc comment. Same signature shape as `monad_string_eq`
    // just above (two boxed-string i64s in, a raw 0/1 i64 out).
    let d30 := mk_decl "monad_string_lt" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d31 := mk_decl "monad_string_gt" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // The remaining genuinely-C-shaped natives (`runtime.c`): they need
    // libc (fork/exec, opendir, qsort) or growable buffers, which the
    // GENERATED natives (`runtime/src/natives.mo`) have no way to
    // express yet. Note the asymmetry: only these get a `declare` --
    // a generated native is `define`d in this same module, and a
    // `declare` alongside a `define` of one name is an invalid
    // redefinition `llc` rejects outright.
    let d32 := mk_decl "monad_string_to_lowercase" (List.cons "i64" List.empty) "i64" in
    let d33 := mk_decl "monad_string_from_list" (List.cons "i64" List.empty) "i64" in
    // Same i64-not-`char*` convention as `monad_i64_to_string` (d22) --
    // the CONVENTION comment at the head of this list.
    let d34 := mk_decl "monad_i32_to_string" (List.cons "i64" List.empty) "i64" in
    let d35b := mk_decl "monad_exec_child_output" ["i64"] "i64" in
    let d37 := mk_decl "monad_u8_to_string" (List.cons "i64" List.empty) "i64" in
    let d38 := mk_decl "monad_u64_to_string" (List.cons "i64" List.empty) "i64" in
    // `monad_string_to_u64_bits` is the parse half of the u64 text/bits
    // pair -- d38 renders, this parses (digit text in, u64 bit pattern
    // out), both one i64 word under the native convention.
    let d38b := mk_decl "monad_string_to_u64_bits" (List.cons "i64" List.empty) "i64" in
    let d39 := mk_decl "monad_process_id" List.empty "i64" in
    let dSysInt := mk_decl "monad_sys_int" ["i64", "i64", "i64"] "i64" in
    let dSysStr := mk_decl "monad_sys_str" ["i64", "i64"] "i64" in
    let dSysStat := mk_decl "monad_sys_stat" ["i64", "i64"] "i64" in
    let dSysDirOpen := mk_decl "monad_sys_dir_open" ["i64"] "i64" in
    let dSysDirNext := mk_decl "monad_sys_dir_next" ["i64"] "i64" in
    let dSysDirClose := mk_decl "monad_sys_dir_close" ["i64"] "i64" in
    let d40 := mk_decl "monad_build_commit" List.empty "i64" in
    // `std/array.mo`'s six (runtime.c). Same "no implicit declare"
    // requirement as every native above -- without these, the
    // call-target gate (`gate_result`, `codegen/emit.mo`) rejects
    // the module with "call to undefined symbol(s): monad_array_new".
    let d41 := mk_decl "monad_array_new" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d42 := mk_decl "monad_array_len" (List.cons "i64" List.empty) "i64" in
    let d43 := mk_decl "monad_array_get" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d43b := mk_decl "monad_array_get_or" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) "i64" in
    let d44 := mk_decl "monad_array_with" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) "i64" in
    let d45 := mk_decl "monad_array_set_in_place" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) "i64" in
    let d46 := mk_decl "monad_array_freeze" (List.cons "i64" List.empty) "i64" in
    // `IO.get_env` (runtime.c) -- same "no implicit declare" requirement
    // as every native above; see its `native_runtime_fn_name` entry.
    // `init/number.mo`'s F64 family (runtime.c). Same "no implicit
    // declare" requirement as every native above; `monad_f64_to_string`
    // and `monad_f64_of_string` are the binary<->text pair, both i64->i64
    // like `monad_i64_to_string` (d22) -- a `char*` and a bit pattern are
    // both just i64 here.
    let d48 := mk_decl "monad_f64_add" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d49 := mk_decl "monad_f64_sub" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d50 := mk_decl "monad_f64_mul" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d51 := mk_decl "monad_f64_div" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d52 := mk_decl "monad_f64_eq" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d53 := mk_decl "monad_f64_lt" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d54 := mk_decl "monad_f64_gt" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d55 := mk_decl "monad_f64_to_string" (List.cons "i64" List.empty) "i64" in
    let d56 := mk_decl "monad_f64_of_string" (List.cons "i64" List.empty) "i64" in
    // The async runtime (`runtime.c`). Same "no implicit declare"
    // requirement as every native above: without these the call-target
    // gate (`gate_result`, `codegen/emit.mo`) rejects the module
    // with "call to undefined symbol(s): monad_fork_io". Every one
    // returns i64 under the CONVENTION at the head of this list -- a
    // fiber/scope handle and a `char*`/bit-pattern are all just i64 here.
    // `monad_scope_new` genuinely takes no arguments
    // (`def scope_new : IO Scope`), so its parameter list is empty and
    // the emitted `call` has no operands to type.
    // `fiber_wait_any` (plans/implementations/monad-fiber-scheduler.md P1):
    // a `List (Fiber A)` in, the first stopped index out (-1 for none).
    // Both are i64 words under the CONVENTION above, the list being a
    // cons-cell pointer.
    let d57w := mk_decl "monad_fiber_wait_any" (List.cons "i64" List.empty) "i64" in
    // `channel_take_any` (channel `select`): a `List (Channel A)` in, the
    // taken value word out (NULL when cancelled).
    let d57c := mk_decl "monad_channel_take_any" (List.cons "i64" List.empty) "i64" in
    let d57 := mk_decl "monad_fork_io" (List.cons "i64" List.empty) "i64" in
    let d58 := mk_decl "monad_await_fiber" (List.cons "i64" List.empty) "i64" in
    let d59 := mk_decl "monad_cancel_fiber" (List.cons "i64" List.empty) "i64" in
    let d60 := mk_decl "monad_sleep_io" (List.cons "i64" List.empty) "i64" in
    let d61 := mk_decl "monad_scope_new" List.empty "i64" in
    let d62 := mk_decl "monad_scope_fork" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d63 := mk_decl "monad_scope_drop" (List.cons "i64" List.empty) "i64" in
    // `U16.to_string` (`runtime.c`), the u8/u64 siblings' shape
    // (d37/d38). Same "no implicit declare" requirement as every native
    // above; the `u16` ARITHMETIC next to it in the wiring needs no
    // entry here because it is GENERATED (`runtime/src/natives.mo`),
    // and a declare beside a define of one name is the invalid
    // redefinition the comment above d32 warns about.
    let d64 := mk_decl "monad_u16_to_string" (List.cons "i64" List.empty) "i64" in
    // The TCP family (`runtime.c`). Same "no implicit declare"
    // requirement as every native above -- without these the call-target
    // gate (`gate_result`, `codegen/emit.mo`) rejects the module
    // with "call to undefined symbol(s): monad_tcp_connect_timeout".
    // Every parameter and return is i64 under the CONVENTION at the head
    // of this list: a String, an `FdStream` (the file descriptor) and a
    // port are all i64 here.
    let d65 := mk_decl "monad_tcp_connect_timeout" ["i64", "i64", "i64"] "i64" in
    let d66 := mk_decl "monad_tcp_listen" (List.cons "i64" List.empty) "i64" in
    let d66a := mk_decl "monad_tcp_listen_on" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d67 := mk_decl "monad_tcp_accept" (List.cons "i64" List.empty) "i64" in
    let d72 := mk_decl "monad_tcp_local_port" (List.cons "i64" List.empty) "i64" in
    // `std/io.mo`'s two raw-stdio natives (`runtime.c`). Same "no
    // implicit declare" requirement as every native above. All i64
    // under the CONVENTION at the head of this list;
    // `monad_flush_stdout` genuinely takes no arguments, and returns the
    // Unit constructor pointer like `monad_stream_close` (d98).
    let d74 := mk_decl "monad_read_stdin_exact" (List.cons "i64" List.empty) "i64" in
    let d76 := mk_decl "monad_flush_stdout" List.empty "i64" in
    // `monad_io_pure`/`monad_io_bind` (runtime.c) -- the opaque IO layer's
    // native constructors. `io_pure` takes one i64 (the value) and returns
    // `RawIO.io` wrapping it; `io_bind` takes two i64s (the `RawIO` value and
    // the continuation closure) and returns the result of applying the
    // continuation. Same "no implicit declare" requirement as every native
    // above.
    let d78 := mk_decl "monad_io_pure" (List.cons "i64" List.empty) "i64" in
    let d79 := mk_decl "monad_io_bind" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // `monad_io_bind_guard` (runtime_core.c) -- the cancellation check the
    // fused IO do-bind emits before reading the payload. Codegen emits this
    // call directly (`try_compile_io_bind_db`), never through a native
    // wrapper, so it has no `native_runtime_fn_name` entry -- same split as
    // `monad_view_payload`.
    let d79c := mk_decl "monad_io_bind_guard" (List.cons "i64" List.empty) "i64" in
    // `monad_ptr_null` (runtime.c) -- `Ptr.null`'s backing function. No
    // parameters; the i64 result is the NULL word itself.
    let d80 := mk_decl "monad_ptr_null" List.empty "i64" in
    // `monad_ptr_is_null` (runtime_core.c) -- `Ptr.is_null`'s backing
    // function: one `Ptr` word in, a plain 0/1 `i64` out.
    let d80b := mk_decl "monad_ptr_is_null" (List.cons "i64" List.empty) "i64" in
    // `std/dl.mo`: the two handle null tests (one word in, 0/1 out) and the
    // six call-through bridges. Every parameter and result is the uniform
    // `i64` word -- a `DlSym` is an address in one, and a `String` is a
    // `char*` in one, exactly like the extern wrapper's own conversions.
    let d80c := mk_decl "monad_dl_library_is_null" (List.cons "i64" List.empty) "i64" in
    let d80d := mk_decl "monad_dl_sym_is_null" (List.cons "i64" List.empty) "i64" in
    let d80e := mk_decl "monad_dl_call0_i" (List.cons "i64" List.empty) "i64" in
    let d80k := mk_decl "monad_dl_call0_s" (List.cons "i64" List.empty) "i64" in
    let d80f := mk_decl "monad_dl_call0_v" (List.cons "i64" List.empty) "i64" in
    let d80g := mk_decl "monad_dl_call1_i" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d80gg := mk_decl "monad_dl_call2_ii" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) "i64" in
    let dcap_i := mk_decl "monad_cap_call1_i" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let dcap_v := mk_decl "monad_cap_call1_v" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let dcap_alloc := mk_decl "monad_cap_host_alloc" List.empty "i64" in
    let dcap_alloc_addr := mk_decl "monad_cap_host_alloc_addr" List.empty "i64" in
    let dcap_free_addr := mk_decl "monad_cap_host_free_addr" List.empty "i64" in
    let dcap_free := mk_decl "monad_cap_host_free" List.empty "i64" in
    let dcap_count := mk_decl "monad_cap_alloc_count" List.empty "i64" in
    let dptr_of := mk_decl "monad_ptr_of_word" (List.cons "i64" List.empty) "i64" in
    let dword_of := mk_decl "monad_word_of_ptr" (List.cons "i64" List.empty) "i64" in
    let d80h := mk_decl "monad_dl_call1_s" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d80i := mk_decl "monad_dl_call1_v" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d80j := mk_decl "monad_dl_call1_sv" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // `monad_ptr_minus_one` (runtime.c) -- `Ptr.minus_one`'s backing
    // function: no parameters, the fixed (void*)-1 word as i64.
    let d104 := mk_decl "monad_ptr_minus_one" List.empty "i64" in
    // `std/bytebuf.mo`'s first six (runtime.c) -- every arg and result i64
    // under the head-of-list convention: a `ByteBuf` is a pointer to its
    // `BufObj`, and `of_list`/`to_list`'s `List U8` is one i64 pointer to
    // the list's head, not a (pointer, length) pair.
    let d81 := mk_decl "monad_bytebuf_alloc" (List.cons "i64" List.empty) "i64" in
    let d82 := mk_decl "monad_bytebuf_of_list" (List.cons "i64" List.empty) "i64" in
    let d83 := mk_decl "monad_bytebuf_to_list" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d84 := mk_decl "monad_bytebuf_free" (List.cons "i64" List.empty) "i64" in
    let d85 := mk_decl "monad_bytebuf_ptr" (List.cons "i64" List.empty) "i64" in
    // `monad_bytebuf_len` (runtime.c) -- `ByteBuf.length`'s backing
    // function: the element count recorded in the `BufObj`.
    let d87 := mk_decl "monad_bytebuf_len" (List.cons "i64" List.empty) "i64" in
    // `monad_bytebuf_take_ptr` (runtime.c) -- `ByteBuf.take_ptr`'s backing
    // function: the `BufObj` word in, the pointer-sized word at the start
    // of its payload out (0 if the buffer is shorter than a pointer).
    let d105 := mk_decl "monad_bytebuf_take_ptr" (List.cons "i64" List.empty) "i64" in
    // `std/buf.mo`'s `Buf E` family (runtime_core.c, beside the bytebuf
    // block). Every argument and result is one i64 word, exactly as the
    // bytebuf declarations above are: a buffer handle, an index, an
    // element count and a float's bit pattern are all just i64 here.
    // `buf_new_*` (n) -> buf.
    let d168 := mk_decl "monad_buf_new_i64" ["i64"] "i64" in
    let d169 := mk_decl "monad_buf_new_f64" ["i64"] "i64" in
    let d170 := mk_decl "monad_buf_new_f32" ["i64"] "i64" in
    let d171 := mk_decl "monad_buf_new_i32" ["i64"] "i64" in
    let d172 := mk_decl "monad_buf_new_u8" ["i64"] "i64" in
    // `Buf.of_list` / `Buf.of_bytebuf` (buf, or list) -> the same word: a
    // `ByteBuf` and a `Buf U8` share one heap kind.
    let d189 := mk_decl "monad_buf_of_list" ["i64"] "i64" in
    let d190 := mk_decl "monad_buf_of_bytebuf" ["i64"] "i64" in
    // `buf_len`, `buf_elem_kind`, `buf_data_ptr` (buf) -> i64.
    let d173 := mk_decl "monad_buf_len" ["i64"] "i64" in
    let d174 := mk_decl "monad_buf_elem_kind" ["i64"] "i64" in
    let d175 := mk_decl "monad_buf_data_ptr" ["i64"] "i64" in
    // `buf_get_*` (buf, idx) -> word, and `buf_set_*` (buf, idx, word) -> Unit.
    let d176 := mk_decl "monad_buf_get_i64" ["i64", "i64"] "i64" in
    let d177 := mk_decl "monad_buf_set_i64" ["i64", "i64", "i64"] "i64" in
    let d178 := mk_decl "monad_buf_get_f64" ["i64", "i64"] "i64" in
    let d179 := mk_decl "monad_buf_set_f64" ["i64", "i64", "i64"] "i64" in
    let d180 := mk_decl "monad_buf_get_f32" ["i64", "i64"] "i64" in
    let d181 := mk_decl "monad_buf_set_f32" ["i64", "i64", "i64"] "i64" in
    let d182 := mk_decl "monad_buf_get_i32" ["i64", "i64"] "i64" in
    let d183 := mk_decl "monad_buf_set_i32" ["i64", "i64", "i64"] "i64" in
    let d184 := mk_decl "monad_buf_get_u8" ["i64", "i64"] "i64" in
    let d185 := mk_decl "monad_buf_set_u8" ["i64", "i64", "i64"] "i64" in
    // `buf_copy_into` (dst, offset, src) -> dst.
    let d186 := mk_decl "monad_buf_copy_into" ["i64", "i64", "i64"] "i64" in
    // `init/buf.mo`'s `buf_blend_mask`: sixteen one-word parameters (two buffer
    // handles, the destination pen, the mask box, the tint bytes, the stride and
    // height, and the clip rect), returning the empty `Unit` constructor.
    let d186b := mk_decl "monad_buf_blend_mask"
        ["i64", "i64", "i64", "i64", "i64", "i64", "i64", "i64", "i64", "i64",
            "i64", "i64", "i64", "i64", "i64", "i64"] "i64" in
    // `std/src/ref.mo` (runtime_core.c): a Ref handle, value, function and
    // delta are each one i64 word under the uniform boxed convention;
    // `view_update`'s function is a closure pointer.
    let d111 := mk_decl "monad_view_update" ["i64", "i64"] "i64" in
    let d112 := mk_decl "monad_view_add_i64" ["i64", "i64"] "i64" in
    // `init/src/view.mo` (runtime_core.c): a Cell handle, its payload, and
    // the same handle back are each one i64 word.
    let d121 := mk_decl "monad_view_new" ["i64"] "i64" in
    let d122 := mk_decl "monad_view_copy" ["i64"] "i64" in
    let d_view_split := mk_decl "monad_view_split" ["i64"] "i64" in
    let d123 := mk_decl "monad_view_set" ["i64", "i64"] "i64" in
    let d124 := mk_decl "monad_view_free" ["i64"] "i64" in
    let d_view_scope := mk_decl "monad_view_scope" ["i64", "i64"] "i64" in
    let d_view_map := mk_decl "monad_view_map" ["i64", "i64"] "i64" in
    // `init/src/view.mo`'s `Slot`: the handle is one i64 word, the empty
    // constructor takes none, and `take`/`peek` return a built `Pair`.
    let d160 := mk_decl "monad_slot_new" ["i64"] "i64" in
    let d161 := mk_decl "monad_slot_empty" [] "i64" in
    let d162 := mk_decl "monad_slot_take" ["i64"] "i64" in
    let d163 := mk_decl "monad_slot_fill" ["i64", "i64"] "i64" in
    let d164 := mk_decl "monad_slot_peek" ["i64"] "i64" in
    let d165 := mk_decl "monad_slot_free" ["i64"] "i64" in
    // `init/src/view.mo`'s indexed `Slice`: the handle, the list, the
    // offset and every result are one i64 word. `split` returns a built
    // `Pair` of two handles; `get` a `Pair` of an element and the handle.
    let d200 := mk_decl "monad_slice_of_list" ["i64", "i64"] "i64" in
    let d201 := mk_decl "monad_slice_length" ["i64"] "i64" in
    let d202 := mk_decl "monad_slice_get" ["i64", "i64"] "i64" in
    let d203 := mk_decl "monad_slice_set" ["i64", "i64", "i64"] "i64" in
    let d204 := mk_decl "monad_slice_split" ["i64", "i64"] "i64" in
    let d205 := mk_decl "monad_slice_free" ["i64"] "i64" in
    // The statically-proven accessors (init/src/view.mo's `Slice.get`/`set`/
    // `split`): the index proof is discharged at compile time, so no `Result` --
    // and the C half traps rather than reading out of bounds if the
    // invariant is ever violated.
    let d206 := mk_decl "monad_slice_get_in_bounds" ["i64", "i64"] "i64" in
    let d207 := mk_decl "monad_slice_set_in_bounds" ["i64", "i64", "i64"] "i64" in
    let d208 := mk_decl "monad_slice_split_in_bounds" ["i64", "i64"] "i64" in
    // `monad_view_payload` (runtime_core.c) -- reads the payload word out of a
    // view. Reached two ways: DIRECTLY by `try_compile_view_bind_db`
    // (`codegen/src/emit.mo`, the fused `let`), and through the ordinary
    // native wrapper for `View.clone` (`init/src/view.mo`).
    let d150 := mk_decl "monad_view_payload" ["i64"] "i64" in
    // Applying a function held in a view (`View.call1`/`View.call2`,
    // `init/src/view.mo`). The payload word IS a closure, so this is the
    // payload read followed by the ordinary `apply_closureN` -- the view may
    // be called but never extracted.
    let d_view_call1 := mk_decl "monad_view_call1" ["i64", "i64"] "i64" in
    let d_view_call2 := mk_decl "monad_view_call2" ["i64", "i64", "i64"] "i64" in
    let d_view_call2v := mk_decl "monad_view_call2v" ["i64", "i64", "i64"] "i64" in
    // The piped-subprocess family (runtime.c) -- every handle, string
    // and `List String` is one i64 word under the uniform boxed
    // convention (`Child` is an opaque registry index, `FdStream`'s own
    // trick), and every result is i64: the `Result`/`I64` values these
    // return are constructor POINTERS, and `raw_io_passthrough` types
    // the call's result as i64 and wraps that word ONCE as `RawIO.io`
    // (the `.mo` wrappers add the `IO.mk`) -- the same "declare i64, not
    // the struct you'd expect" note the three `IO Unit` natives above
    // carry. `monad_proc_stream_fd`'s and `monad_proc_wait`'s second i64
    // are the stream/kill flags. Reads and writes themselves are the
    // `monad_stream_*` declarations below.
    let d88 := mk_decl "monad_proc_spawn" (List.cons "i64" (List.cons "i64" (List.cons "i64" List.empty))) "i64" in
    let d91 := mk_decl "monad_proc_wait" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d91a := mk_decl "monad_proc_kill_group" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // `monad_term_ctl` (runtime.c) -- `term_ctl : I64 -> I64 ->
    // RawIO I64`'s backing function: the i64 op flag plus one i64
    // argument (the poll timeout; the mode/size ops ignore it) in,
    // i64 result out (the mode ops' 1/0, the size packed as
    // rows*65536+cols, or the poll's readable/timeout/error).
    let d92 := mk_decl "monad_term_ctl" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // `std/bytebuf.mo`'s text bridge (runtime.c): buffer + length in,
    // string pointer out; string pointer in, `BufObj` pointer out.
    let d93 := mk_decl "monad_bytebuf_to_string" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d94 := mk_decl "monad_bytebuf_of_string" (List.cons "i64" List.empty) "i64" in
    // `std/stream.mo`'s byte streams (runtime.c): an `FdStream` is its
    // descriptor and a `ByteBuf` its `BufObj` pointer, so every arg and
    // result is one i64 word.
    let d95 := mk_decl "monad_stream_open" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d96 := mk_decl "monad_stream_read" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d97 := mk_decl "monad_stream_write" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    let d98 := mk_decl "monad_stream_close" (List.cons "i64" List.empty) "i64" in
    let d99 := mk_decl "monad_stream_fd" (List.cons "i64" List.empty) "i64" in
    let d99a := mk_decl "monad_stream_poll" ["i64", "i64", "i64"] "i64" in
    let d99a1 := mk_decl "monad_stream_seek" ["i64", "i64", "i64"] "i64" in
    let d99b := mk_decl "monad_stream_set_timeout" ["i64", "i64", "i64"] "i64" in
    let d100 := mk_decl "monad_std_fd" (List.cons "i64" List.empty) "i64" in
    // `ByteBuf.truncate` (runtime.c): buffer + new length in, Unit out.
    let d101 := mk_decl "monad_bytebuf_truncate" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // `pollFiber` (runtime.c): an opaque fiber handle in, a real
    // `Option` Constructor out (some=4/none=3) -- the async event
    // loop's poll primitive.
    let d102 := mk_decl "monad_poll_fiber" (List.cons "i64" List.empty) "i64" in
    // `ByteBuf.copy_into` (runtime_core.c): dst, offset, src in; Unit out.
    let d103 := mk_decl "monad_bytebuf_copy_into" ["i64", "i64", "i64"] "i64" in
    // `proc_stream_fd` (runtime.c): a `Child` handle and the pipe flag
    // in, the child's descriptor out (-1 for a dead child).
    let d106 := mk_decl "monad_proc_stream_fd" (List.cons "i64" (List.cons "i64" List.empty)) "i64" in
    // `stream_read_line` (runtime.c): stream, bound and discard flag in;
    // a `Result`/`Option` pointer out.
    let d107 := mk_decl "monad_stream_read_line" ["i64", "i64", "i64"] "i64" in
    // `std/watch.mo`'s inotify family (platform_posix.c): the watch is an
    // `FdStream` (one i64 word), the path a string word, the mask/timeout/
    // bound i64s, and every result -- `Result`, fd, watch descriptor, `Unit`
    // or `BufObj` pointer -- one i64 word under the same convention.
    let d117 := mk_decl "monad_inotify_init" ["i64"] "i64" in
    let d118 := mk_decl "monad_inotify_add_watch" ["i64", "i64", "i64"] "i64" in
    let d119 := mk_decl "monad_inotify_rm_watch" ["i64", "i64"] "i64" in
    let d120 := mk_decl "monad_inotify_read" ["i64", "i64", "i64"] "i64" in
    // The `F32` family and the signed-width arithmetic (runtime_core.c):
    // every operand and result is one i64 word under the head-of-list
    // convention -- an F32 payload is the f32-rounded double's bit
    // pattern, a narrow int is its sign-extended canonical value, and
    // the eq/lt/gt members return the raw 0/1 the `bool_result` wrap
    // boxes as `Bool` (the f64 family's d48-d54 note, word for word).
    // The i8/i32 comparison `define`s in the runtime module need no
    // entry here; the i16 comparisons do -- they are C functions like
    // everything in this group (the no-`i16_`/no-`ashr` story the
    // native_runtime_fn_name entries carry).
    let d125 := mk_decl "monad_f32_add" ["i64", "i64"] "i64" in
    let d126 := mk_decl "monad_f32_sub" ["i64", "i64"] "i64" in
    let d127 := mk_decl "monad_f32_mul" ["i64", "i64"] "i64" in
    let d128 := mk_decl "monad_f32_div" ["i64", "i64"] "i64" in
    let d129 := mk_decl "monad_f32_eq" ["i64", "i64"] "i64" in
    let d130 := mk_decl "monad_f32_lt" ["i64", "i64"] "i64" in
    let d131 := mk_decl "monad_f32_gt" ["i64", "i64"] "i64" in
    let d132 := mk_decl "monad_f32_to_string" ["i64"] "i64" in
    let d132a := mk_decl "monad_f64_to_f32" ["i64"] "i64" in
    let d132b := mk_decl "monad_f32_to_f64" ["i64"] "i64" in
    let d132c := mk_decl "monad_i64_to_f64" ["i64"] "i64" in
    let d132d := mk_decl "monad_f64_to_i64" ["i64"] "i64" in
    // The bit-pattern pair (runtime_core.c, beside the F64/F32 families).
    // `d132e`/`d132f` continue the `d132x` series the F32 conversions opened
    // rather than renumbering from `d133`, which would have to touch every
    // declaration below.
    let d132e := mk_decl "monad_f64_to_bits" ["i64"] "i64" in
    let d132f := mk_decl "monad_f64_of_bits" ["i64"] "i64" in
    let d132g := mk_decl "monad_f32_to_bits" ["i64"] "i64" in
    let d132h := mk_decl "monad_f32_of_bits" ["i64"] "i64" in
    let d133 := mk_decl "monad_i8_add" ["i64", "i64"] "i64" in
    let d134 := mk_decl "monad_i8_sub" ["i64", "i64"] "i64" in
    let d135 := mk_decl "monad_i8_mul" ["i64", "i64"] "i64" in
    let d136 := mk_decl "monad_i8_div" ["i64", "i64"] "i64" in
    let d137 := mk_decl "monad_i8_to_string" ["i64"] "i64" in
    let d138 := mk_decl "monad_i16_add" ["i64", "i64"] "i64" in
    let d139 := mk_decl "monad_i16_sub" ["i64", "i64"] "i64" in
    let d140 := mk_decl "monad_i16_mul" ["i64", "i64"] "i64" in
    let d141 := mk_decl "monad_i16_div" ["i64", "i64"] "i64" in
    let d142 := mk_decl "monad_i16_eq" ["i64", "i64"] "i64" in
    let d143 := mk_decl "monad_i16_lt" ["i64", "i64"] "i64" in
    let d144 := mk_decl "monad_i16_gt" ["i64", "i64"] "i64" in
    let d145 := mk_decl "monad_i16_to_string" ["i64"] "i64" in
    let d146 := mk_decl "monad_i32_add" ["i64", "i64"] "i64" in
    let d147 := mk_decl "monad_i32_sub" ["i64", "i64"] "i64" in
    let d148 := mk_decl "monad_i32_mul" ["i64", "i64"] "i64" in
    let d149 := mk_decl "monad_i32_div" ["i64", "i64"] "i64" in
    // `std/concurrent/channel.mo` (platform_posix.c): the channel handle is
    // one i64 word, `put`'s value another, and every result is i64 --
    // `channel_put` returns the Unit constructor pointer, `channel_take`
    // the value word, `channel_try_take` a real `Option` pointer. The
    // `.mo` wrappers add `IO.mk`; `raw_io_passthrough` adds the `RawIO.io`.
    let d113 := mk_decl "monad_channel_new" List.empty "i64" in
    let d114 := mk_decl "monad_channel_put" ["i64", "i64"] "i64" in
    let d115 := mk_decl "monad_channel_take" ["i64"] "i64" in
    let d116 := mk_decl "monad_channel_try_take" ["i64"] "i64" in
    // Ownership (ownership-regions-memory O3/O4): the owned constructor
    // allocator and the free the generated `drop_<T>` functions call.
    // Both are emitted only in an ownership build; keeping the declarations
    // target-independent means the wasm `void_ret` convention is right if
    // the mode is ever widened.
    let d166 := mk_decl "alloc_constructor_owned" ["i64", "i64"] "i64" in
    let d167 := mk_decl "monad_owned_free" ["i64"] void_ret in
    // The export boundary (`export_shim`, emit.mo): every `#[export "c"]`
    // thunk brackets its call with these. i64 on every target; the web
    // runtime collects in `leave` when the depth returns to 0.
    let d187 := mk_decl "monad_export_enter" List.empty "i64" in
    let d188 := mk_decl "monad_export_leave" ["i64"] "i64" in
    [d1, d2, d3, d7c, d7d, d7e, d7f, d8, d9, d10, d11, d12, d13,
        d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d23a, d23b, d23c, d23d, d24, d24b, d25, d26, d27, d28, d29, d30, d31,
        d32, d33, d34, d35b, d37, d38, d38b, d39, dSysInt, dSysStr, dSysStat, dSysDirOpen, dSysDirNext, dSysDirClose, d40, d41, d42, d43, d43b, d44,
        d45, d46,
        d48, d49, d50, d51, d52, d53, d54, d55, d56,
        d57w, d57c, d57, d58, d59, d60, d61, d62, d63, d64,
        d65, d66, d66a, d67, d72,
        d74, d76, d78, d79, d79c, d80, d80b, d80c, d80d, d80e, d80f, d80g, d80h, d80i, d80j,
        d80k, d81, d82, d83, d84, d85, d87,
        d88, d91, d91a, d92, d93, d94, d95, d96, d97, d98, d99, d99a, d99a1, d99b, d100, d101, d102, d103,
        d104, d105, d106, d107, d111, d112, d113, d114, d115, d116,
        d117, d118, d119, d120, d121, d122, d123, d124, d150, d_view_split,
        d_view_scope, d_view_map, d_view_call1, d_view_call2, d_view_call2v,
        d160, d161, d162, d163, d164, d165,
        d200, d201, d202, d203, d204, d205, d206, d207, d208,
        d125, d126, d127, d128, d129, d130, d131, d132, d132a, d132b, d132c,
        d132d, d132e, d132f, d132g, d132h, d133,
        d134, d135, d136, d137, d138, d139, d140, d141,
        d142, d143, d144, d145, d146, d147, d148, d149,
        d168, d169, d170, d171, d172, d173, d174, d175,
        d176, d177, d178, d179, d180, d181, d182, d183,
        d184, d185, d186, d186b, d187, d188, d189, d190,
        d80gg, dcap_i, dcap_v, dcap_alloc, dcap_alloc_addr, dcap_free_addr, dcap_free,
        dcap_count, dptr_of, dword_of]
        ++ (if ownership_on then [d166, d167] else List.empty)

/// The native target's declaration list -- the historical name, kept for
/// every existing caller and test.
pub def runtime_declarations : List LLVMDeclaration := runtime_declarations_for TargetKind.native

/// Whether an IR-facing native is available on `kind`.
pub type NativeAvailability {
    available,
    unavailable (reason : String),
}

/// Natives backed by OS processes, threads, sockets, files or preopens.
/// Both wasm profiles omit them; the target gate turns a reachable use into
/// a compile error naming the native and the target.
def wasm_os_only_natives : List String := [
    "fork_io", "fiber_wait_any", "await_fiber", "poll_fiber", "cancel_fiber", "scope_new", "scope_fork",
    "scope_drop", "sleep_io", "channel_new", "channel_put", "channel_take", "channel_take_any",
    "channel_try_take", "exec_child_output", "process_id", "sys_int",
    "sys_str", "sys_stat", "sys_dir_open", "sys_dir_next", "sys_dir_close",
    "proc_spawn",
    "proc_stream_fd", "proc_wait", "proc_kill_group", "tcp_connect_timeout", "tcp_listen",
    "tcp_listen_on", "tcp_accept", "tcp_local_port",
    "stream_open", "stream_poll", "stream_seek", "stream_set_timeout", "term_ctl",
    "inotify_init", "inotify_add_watch", "inotify_rm_watch", "inotify_read",
    // `std/dl.mo`: there is no `dlopen` in wasi-libc, and the module's
    // externs (`dlopen`/`dlsym`/`dlclose`) would fail to LINK before any of
    // these natives ran -- so the gate names them individually rather than
    // letting a wasm program that merely imports `std::dl` die at `ld` with
    // an undefined `dlopen`. `ptr_is_null` is deliberately NOT here: it is a
    // comparison against zero with no OS dependency, and `Ptr` is in the
    // prelude, so gating it would refuse `Ptr.is_null` in a portable program.
    "dl_library_is_null", "dl_sym_is_null",
    "dl_call0_i", "dl_call1_i", "dl_call1_s", "dl_call1_v", "dl_call1_sv", "dl_call0_v", "dl_call0_s",
]

/// Natives whose C implementation needs `strtod`; the web profile is
/// freestanding, wasi-libc has it. (`f64_to_string` is NOT here: the web
/// profile implements it through the JS host, `platform_web.c`.)
def web_only_natives : List String := ["f64_of_string"]

/// Natives the WINDOWS target omits. Deliberately its own list rather than
/// an alias of `wasm_os_only_natives`, because the two platforms differ in
/// both directions and each difference is a fact about platform_win32.c:
///
///   * The FIBER surface is here (`fork_io`, `await_fiber`, `poll_fiber`,
///     `cancel_fiber`, `fiber_wait_any`, `scope_*`, `channel_*`): every one
///     of those is an OS thread on POSIX, and a channel `put` must park one.
///     There is no honest single-threaded substitute, and Boehm is built
///     without GC_THREADS here (runtime_windows_prelude.h).
///   * `sleep_io` is deliberately NOT refused: `Sleep` is a real substitute
///     and a core-only program that waits is a reasonable thing to want.
///   * `proc_*`/`exec_*` are here: CreateProcess is not a drop-in for
///     fork+execvp, and the child's inherited-stdio contract would have to
///     be rebuilt out of handles.
///   * The socket family is here: Winsock needs its own startup, error
///     space and handle type.
///   * `stream_open`/`poll`/`seek`/`set_timeout` and `term_ctl`/inotify are
///     here: the CRT descriptor is an int with a per-process table this
///     runtime cannot reason about, and the three stdio descriptors cover
///     the console.
///   * `read_line` is here for a file stream, but the CONSOLE path works
///     (`monad_stream_read_line` reads fd 0); `IO.read_line` is kept by the
///     list below NOT naming it, which is the one place this list is
///     deliberately narrower than the wasm one.
///
/// NOT here, and it is the point of the whole target: allocator, `print_str`,
/// `flush_stdout`, `read_stdin_exact`, `stream_read`/`write`/`close` over
/// 0/1/2, the clock family, `sleep_io`, `process_id`, and the whole `sys`
/// floor (`sys_int`/`sys_str`/`sys_stat`/`sys_dir_*` are implemented over
/// Win32 in platform_win32.c, unlike on wasm). Also not here: `exec_cmd`,
/// which is ordinary Monad over `proc_spawn` in std/src/process.mo, so the
/// reachable-use gate never sees it as a native at all.
def windows_os_only_natives : List String := [
    "fork_io", "fiber_wait_any", "await_fiber", "poll_fiber", "cancel_fiber",
    "scope_new", "scope_fork", "scope_drop",
    "channel_new", "channel_put", "channel_take", "channel_take_any", "channel_try_take",
    // `sleep_io` is NOT here even though it sits beside these in
    // `wasm_os_only_natives`: `Sleep` is a real substitute, and a core-only
    // program that waits is a reasonable thing to want.
    "proc_spawn", "proc_stream_fd", "proc_wait", "proc_kill_group",
    "exec_child_output",
    "tcp_connect_timeout", "tcp_listen", "tcp_listen_on", "tcp_accept", "tcp_local_port",
    "stream_open", "stream_poll", "stream_seek", "stream_set_timeout", "term_ctl",
    "inotify_init", "inotify_add_watch", "inotify_rm_watch", "inotify_read",
    // `std/dl.mo`: Windows has no `dlopen` at all (`LoadLibrary`/
    // `GetProcAddress` are the separate arm `dynamic-loading.md` Phase 1
    // defers), so the same reasoning as the wasm list applies.
    "dl_library_is_null", "dl_sym_is_null",
    "dl_call0_i", "dl_call1_i", "dl_call1_s", "dl_call1_v", "dl_call1_sv", "dl_call0_v", "dl_call0_s",
]

#[terminating]
def name_in (name : String) (names : List String) : Bool := match names {
    List.empty => false,
    List.cons hd tl => if String.beq name hd then true else name_in name tl,
}

/// Whether the native named `target` (its `#[native "..."]` spelling) can
/// be served on `kind`. Unknown names default to available, so a new native
/// is gated only when it is explicitly listed here.
pub def native_target_availability (kind : TargetKind) (target : String) : NativeAvailability :=
    match kind {
        TargetKind.native => NativeAvailability.available,
        TargetKind.wasi =>
            if name_in target wasm_os_only_natives
            then NativeAvailability.unavailable "the wasi profile has no OS threads, processes, sockets or filesystem preopens"
            else NativeAvailability.available,
        TargetKind.web =>
            if name_in target wasm_os_only_natives
            then NativeAvailability.unavailable "the web profile has no OS threads, processes, sockets or filesystems"
            else if name_in target web_only_natives
            then NativeAvailability.unavailable "the web profile is freestanding: no C library float formatting"
            else NativeAvailability.available,
        TargetKind.windows =>
            if name_in target windows_os_only_natives
            then NativeAvailability.unavailable "the Windows target is core-only: no OS threads, processes, sockets or file streams (see docs/src/windows.md)"
            else NativeAvailability.available,
    }

/// `apply_closureN`'s own declared param list: the closure value itself
/// plus `n` ordinary args, all i64 (matches every def's own uniform
/// boxed-i64 calling convention). `n` is the applied arity, so this
/// always produces `n + 1` total "i64" strings.
#[partial]
def apply_closure_arg_types (n : I64) : List String :=
    List.cons "i64" (repeat_str "i64" n)

#[partial]
def repeat_str (s : String) (n : I64) : List String :=
    if I64.beq n 0 then List.empty else List.cons s (repeat_str s (n - 1))
