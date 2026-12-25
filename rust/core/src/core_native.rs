//! Native/builtin execution — Phase 5 of
//! `plans/implementations/core-term-closure-evaluator.md`.
//!
//! Ports `eval_term.rs::exec_prim`'s dispatch table (and its own helper
//! functions) near-verbatim, per the plan's own recommendation: these are
//! pure value-in/value-out operations with no dependency on `EvalTerm`'s
//! substitution-based representation, so reusing the *logic* while
//! retargeting the *types* (`EvalTerm` -> `core_value::Value`) is both
//! safe and the least-risk way to get real arithmetic/string ops working.
//!
//! One genuine representational difference from `eval_term.rs`: `CoreIr`
//! has no `IrLit::Bool` (see `core_ir.rs`'s doc comment — `Bool` is an
//! ordinary two-constructor inductive, same as any other, and `if`/`match`
//! already compile against its real declared constructor order rather
//! than assuming a literal boolean). So every comparison native here
//! builds its result as a `Value::Con` via `NativeTable::well_known`,
//! not a literal — `make_bool` below is the one new piece of plumbing
//! `exec_prim` didn't need.

use crate::core_eval::CoreEvalError;
use crate::core_ir::IrLit;
use crate::core_value::{NativeTable, Value};
use crate::lower_core_ir::CtorTag;
use crate::term::NumSuffix;

/// Natives safe to run during macro-expansion-time "meta" evaluation
/// (`core/src/eval/meta_compile.rs`) — deterministic, no IO/concurrency/
/// mutable shared state. A **fail-closed allowlist**, not a blocklist: a
/// native not on this list is unavailable in a pure `GlobalCache`
/// (`GlobalCache::new_pure`, checked by `core_eval.rs`'s
/// `fire_or_accumulate` before dispatch), including any native added to
/// this file's `exec_native` match in the future that nobody explicitly
/// adds here — the safe default for something a derive/meta handler
/// might call. `await_fiber` (handled outside `exec_native`'s own match,
/// directly in `core_eval.rs::fire_or_accumulate`) is excluded the same
/// way, via the same check.
const PURE_NATIVES: &[&str] = &[
  "i8_add",
  "i16_add",
  "i32_add",
  "i64_add",
  "u8_add",
  "u16_add",
  "u32_add",
  "u64_add",
  "i8_sub",
  "i16_sub",
  "i32_sub",
  "i64_sub",
  "u8_sub",
  "u16_sub",
  "u32_sub",
  "u64_sub",
  "i8_mul",
  "i16_mul",
  "i32_mul",
  "i64_mul",
  "u8_mul",
  "u16_mul",
  "u32_mul",
  "u64_mul",
  "i8_div",
  "i16_div",
  "i32_div",
  "i64_div",
  "u8_div",
  "u16_div",
  "u32_div",
  "u64_div",
  "u64_mod",
  "u64_xor",
  "u64_and",
  "u64_or",
  "u64_shl",
  "u64_shr",
  "i64_rem",
  "i64_and",
  "i64_or",
  "i64_xor",
  "i64_shl",
  "i64_shr",
  "u32_rem",
  "i8_eq",
  "i16_eq",
  "i32_eq",
  "i64_eq",
  "u8_eq",
  "u16_eq",
  "u32_eq",
  "u64_eq",
  "i8_lt",
  "i16_lt",
  "i32_lt",
  "i64_lt",
  "u8_lt",
  "u16_lt",
  "u32_lt",
  "u64_lt",
  "i8_gt",
  "i16_gt",
  "i32_gt",
  "i64_gt",
  "u8_gt",
  "u16_gt",
  "u32_gt",
  "u64_gt",
  "u32_and",
  "u32_or",
  "u32_xor",
  "u32_shl",
  "u32_shr",
  "u8_to_u32",
  "u32_to_u8",
  "i64_to_u32",
  "i64_to_u64",
  "u8_to_u64",
  "u8_to_i64",
  "u16_to_i64",
  "u32_to_i64",
  "u64_to_i64",
  "i32_to_i64",
  "i64_to_i32",
  "f32_add",
  "f64_add",
  "f32_sub",
  "f64_sub",
  "f32_mul",
  "f64_mul",
  "f32_div",
  "f64_div",
  "f32_eq",
  "f64_eq",
  "f32_lt",
  "f64_lt",
  "f32_gt",
  "f64_gt",
  "i8_to_string",
  "i16_to_string",
  "i32_to_string",
  "i64_to_string",
  "u8_to_string",
  "u16_to_string",
  "u32_to_string",
  "u64_to_string",
  "f32_to_string",
  "f64_to_string",
  "f64_to_f32",
  "f32_to_f64",
  "i64_to_f64",
  "f64_to_i64",
  "f64_to_bits",
  "f64_of_bits",
  "f32_to_bits",
  "f32_of_bits",
  // The decimal -> bit-pattern conversion the compiler uses to lower a
  // float literal (`codegen/emit.mo`). Pure: a function of its own
  // argument text, no IO and no clock, so it is foldable like the rest.
  "f64_of_string",
  // `U64.bits_of_string` (`init/number.mo`), the same decimal -> bits
  // conversion for u64, and pure for the same reason.
  "string_to_u64_bits",
  "string_eq",
  "string_concat",
  "string_concat_list",
  "string_length",
  "string_count_newlines",
  "string_trailing_chars",
  "string_starts_with",
  "string_slice",
  "string_drop",
  "string_get",
  "string_get_char",
  "string_to_list",
  "string_from_list",
  "string_to_lowercase",
  // `std/array.mo`. Pure by construction: `array_new`/`array_with`
  // allocate a FRESH `Con` rather than writing through an existing one,
  // and `array_len`/`array_get` only read. `array_set_in_place` and
  // `array_freeze` are deliberately absent -- they are `IO`-typed, and
  // belong with `file_exists`/`is_dir` in the excluded set below.
  "array_new",
  "array_len",
  "array_get",
  "array_get_or",
  "array_with",
  // `Ptr.null` (init/prelude.mo): the NULL word, a constant.
  "ptr_null",
  // `Ptr.minus_one` (init/prelude.mo): the fixed (void*)-1 sentinel.
  "ptr_minus_one",
  // `Ptr.is_null` (init/prelude.mo): a comparison, no effect. The Rust host
  // has no dlopen (its FFI is the interpreter), so its `Ptr` values never
  // come from a loader; `Ptr.null` is the only one it can spell, and that
  // one answers `true`.
  "ptr_is_null",
  // `ByteBuf.length` (std/bytebuf.mo): a registry lookup, no effect.
  "bytebuf_len",
  // `std/buf.mo`'s pure `Buf E` readers. The mutating members
  // (`buf_new_*`, `buf_set_*`, `buf_copy_into`) are `RawIO`-typed and so
  // are never candidates here; `buf_data_ptr` is deliberately absent for
  // the same reason `bytebuf_ptr` is -- this evaluator has no raw address
  // to hand out.
  "buf_len",
  "buf_elem_kind",
  "buf_get_i64",
  "buf_get_f64",
  "buf_get_f32",
  "buf_get_i32",
  "buf_get_u8",
  // The `_own` pure/threaded twins (`init/buf-linear`). Each mutates only
  // the handle it consumes and returns, so it is pure by the
  // linear-mutation rule -- the same reason `view_set` is listed above.
  "bytebuf_alloc_own",
  "bytebuf_of_list_own",
  "bytebuf_of_string_own",
  "bytebuf_to_list_own",
  "bytebuf_to_string_own",
  "bytebuf_free_own",
  "bytebuf_truncate_own",
  "bytebuf_copy_into_own",
  "buf_new_i64_own",
  "buf_new_f64_own",
  "buf_new_f32_own",
  "buf_new_i32_own",
  "buf_new_u8_own",
  "buf_of_list_own",
  "buf_of_bytebuf_own",
  "buf_set_i64_own",
  "buf_set_f64_own",
  "buf_set_f32_own",
  "buf_set_i32_own",
  "buf_set_u8_own",
  "buf_copy_into_own",
  // `std_fd` (std/stream.mo): names one of the preassigned stdio slots.
  "std_fd",
  // `init/src/view.mo`'s linear `Cell` accessors. Pure by the
  // linear-mutation rule: each mutates only the handle it consumes and
  // returns (or consumes for good, like `view_free`), and the checker
  // guarantees the caller holds the only reference, so the write is
  // unobservable. The `Slot` accessors stay `RawIO` until their half of
  // the change lands.
  "view_new",
  "view_copy",
  "view_read_new",
  "view_mut_new",
  // `View.clone` (`init/src/view.mo`): reads the payload word out of a view.
  // Pure -- it observes and writes nothing -- and `[Copy A]` on the `.mo`
  // side is what makes the duplicate lawful.
  "view_payload",
  // `View.call1`/`call2`/`call2v` (`init/src/view.mo`): apply a function held
  // in a view. Pure -- calling reads the closure without extracting it.
  "view_call1",
  "view_call2",
  "view_call2v",
  "view_set",
  "view_free",
  // The `Slot` accessors, on the same rule.
  "slot_new",
  "slot_empty",
  "slot_take",
  "slot_fill",
  "slot_peek",
  "slot_free",
  // The indexed `Slice` accessors, on the same rule: every write is
  // confined to the handle the native consumes and returns, and a
  // failing operation hands that same handle back in `Result.err`.
  "slice_of_list",
  "slice_length",
  "slice_get",
  "slice_set",
  "slice_split",
  "slice_free",
  // The statically-proven accessors: same pure rule (a write confined to
  // the handle consumed and returned), no `Result` because the index was
  // discharged at the call site.
  "slice_get_in_bounds",
  "slice_set_in_bounds",
  "slice_split_in_bounds",
];

/// Explicitly excluded (for documentation/grep-ability, not consulted by
/// `is_pure_native` — the allowlist above is authoritative):
/// `stream_read`/`stream_write` (IO), `current_time`/`current_time_nano`/`bench_report`
/// (non-deterministic timing),
/// `file_exists`/`is_dir`/`list_dir`/`get_env`/
/// `exec_cmd` (filesystem/process IO), `fork_io`/`cancel_fiber`/
/// `sleep_io`/`scope_new`/`scope_fork`/`scope_drop`/`await_fiber`/
/// `poll_fiber`
/// (concurrency/shared mutable state). Nothing here is a `tcp_*` native:
/// this evaluator deliberately implements no TCP at all, so `std/io.mo`'s
/// eight `tcp_*` defs are dispatched by the self-hosted backend alone
/// (`runtime/src/runtime.c`) and reach this table never.
pub fn is_pure_native(name: &str) -> bool {
  PURE_NATIVES.contains(&name)
}

/// Execute a fully-saturated native call. Callers (`core_eval.rs`) are
/// responsible for only invoking this once `args.len()` has reached the
/// native's declared arity (`NativeTable::arity`) — this function doesn't
/// re-check that itself, only each op's own expected arg *count*, as a
/// defensive internal-consistency check.
pub fn exec_native(
  name: &str,
  args: &[Value],
  natives: &NativeTable,
) -> Result<Value, CoreEvalError> {
  match name {
    // Every integer family routes through the width-correct helpers
    // (`int_binop_width`/`int_div_width`/`int_cmp_width`): operands are
    // masked to their width's canonical range before the op, and the
    // result is masked and tagged with the op's own width — the second
    // gate of the canonical-payload invariant, after parse-time range
    // validation. `I8.add 100i8 100i8` now equals `-56i8` (the live bug
    // this fixes, for every width at once); the old `U32`-only special
    // case was the template and is now just one more instance of these
    // generic groups (true-numeric-types.md 2.1).
    "i8_add" | "i16_add" | "i32_add" | "i64_add" | "u8_add" | "u16_add" | "u32_add" | "u64_add" => {
      int_binop_width(args, native_int_suffix(name), i64::wrapping_add)
    }
    "i8_sub" | "i16_sub" | "i32_sub" | "i64_sub" | "u8_sub" | "u16_sub" | "u32_sub" | "u64_sub" => {
      int_binop_width(args, native_int_suffix(name), i64::wrapping_sub)
    }
    "i8_mul" | "i16_mul" | "i32_mul" | "i64_mul" | "u8_mul" | "u16_mul" | "u32_mul" | "u64_mul" => {
      int_binop_width(args, native_int_suffix(name), i64::wrapping_mul)
    }
    // Division: signed `wrapping_div` for the `I*` widths; `U8`/`U16`/
    // `U32` masked operands are non-negative, so the signed op is also
    // their unsigned division. A zero divisor yields 0 uniformly (ledger
    // 2.4) — `u32_div` used to hard-error here while every other width
    // already returned 0.
    "i8_div" | "i16_div" | "i32_div" | "i64_div" | "u8_div" | "u16_div" | "u32_div" => {
      int_div_width(args, native_int_suffix(name))
    }
    // `U64.div`/`U64.mod` are UNSIGNED, as their names say. They used to
    // share the signed `int_binop` path, and the consequence was not a
    // rounding subtlety -- it broke every `HashMap` in the self-hosted
    // compiler.
    //
    // `String.hash` is djb2, which wraps, so ~half of all hashes have bit
    // 63 set and read back as a negative `i64`. `HashMap.bucket_of`
    // (`std/map.mo`) is `U64.mod hash 256u64`, and a signed remainder
    // takes the sign of its dividend, so those keys got a NEGATIVE bucket
    // index. `Bucket16.get`'s dispatch is `if U64.beq 0u64 idx then b0 else
    // ... else b15`, which a negative index falls straight through -- so
    // every one of them landed in the same fall-through slot.
    //
    // Measured on the compiler's own emitted module: of 3068 symbol names,
    // 1618 hash negative and 1612 collapsed into ONE bucket, against a
    // worst bucket of 23 with unsigned mod. `missing_call_targets` was
    // 45443ms of a 266178ms self-compile purely from scanning that chain.
    "u64_div" => uint_binop(args, |a, b| if b == 0 { 0 } else { a.wrapping_div(b) }),
    "u64_mod" => uint_binop(args, |a, b| if b == 0 { 0 } else { a.wrapping_rem(b) }),
    // Same unsigned rule for `U64` comparison: a payload near `u64::MAX`
    // is a negative `i64`, and a signed compare would flip the answer —
    // the interpreter half of the `u64_lt`/`u64_gt` fix whose codegen
    // half (`icmp_ult`/`icmp_ugt`) already existed.
    "u64_lt" => uint_cmp(args, natives, |a, b| a < b),
    "u64_gt" => uint_cmp(args, natives, |a, b| a > b),
    // Bit-identical either way; routed width-correct only so the result
    // is tagged `U64` like every other `U64` native (it used to come
    // back tagged `I64`, against `U64.xor`'s own declared type).
    "u64_xor" => int_binop_width(args, NumSuffix::U64, |a, b| a ^ b),
    "u64_and" => int_binop_width(args, NumSuffix::U64, |a, b| a & b),
    "u64_or" => int_binop_width(args, NumSuffix::U64, |a, b| a | b),
    "u64_shl" => int_binop_width(args, NumSuffix::U64, |a, b| a.wrapping_shl(b as u32)),
    // Logical: `wrapping_shr` on the i64 payload would sign-propagate.
    "u64_shr" => int_binop_width(args, NumSuffix::U64, |a, b| {
      ((a as u64) >> (b as u32)) as i64
    }),
    "i64_rem" => int_binop_width(args, NumSuffix::I64, |a, b| {
      if b == 0 { 0 } else { a.wrapping_rem(b) }
    }),
    "i64_and" => int_binop_width(args, NumSuffix::I64, |a, b| a & b),
    "i64_or" => int_binop_width(args, NumSuffix::I64, |a, b| a | b),
    "i64_xor" => int_binop_width(args, NumSuffix::I64, |a, b| a ^ b),
    "i64_shl" => int_binop_width(args, NumSuffix::I64, |a, b| a.wrapping_shl(b as u32)),
    "i64_shr" => int_binop_width(args, NumSuffix::I64, |a, b| a.wrapping_shr(b as u32)),
    "u32_rem" => int_binop_width(args, NumSuffix::U32, |a, b| {
      if b == 0 { 0 } else { a.wrapping_rem(b) }
    }),
    "i8_eq" | "i16_eq" | "i32_eq" | "i64_eq" | "u8_eq" | "u16_eq" | "u32_eq" | "u64_eq" => {
      int_cmp_width(args, natives, native_int_suffix(name), |a, b| a == b)
    }
    "i8_lt" | "i16_lt" | "i32_lt" | "i64_lt" | "u8_lt" | "u16_lt" | "u32_lt" => {
      int_cmp_width(args, natives, native_int_suffix(name), |a, b| a < b)
    }
    "i8_gt" | "i16_gt" | "i32_gt" | "i64_gt" | "u8_gt" | "u16_gt" | "u32_gt" => {
      int_cmp_width(args, natives, native_int_suffix(name), |a, b| a > b)
    }
    // `U32` bitwise/shift ops have no siblings at other widths yet;
    // they keep their own arms (masked like everything else).
    "u32_and" => int_binop_width(args, NumSuffix::U32, |a, b| a & b),
    "u32_or" => int_binop_width(args, NumSuffix::U32, |a, b| a | b),
    "u32_xor" => int_binop_width(args, NumSuffix::U32, |a, b| a ^ b),
    "u32_shl" => int_binop_width(args, NumSuffix::U32, |a, b| a.wrapping_shl(b as u32)),
    "u32_shr" => int_binop_width(args, NumSuffix::U32, |a, b| a.wrapping_shr(b as u32)),
    "u8_to_u32" => int_to_int(args, NumSuffix::U32),
    "u32_to_u8" => int_to_int(args, NumSuffix::U8),
    "i64_to_u32" => int_to_int(args, NumSuffix::U32),
    // Floats: an `F32` op computes in f32 (operands already carry the
    // f32-rounded payload; the result is rounded back through
    // `(v as f32) as f64`) and tags `F32` — the old path always computed
    // and tagged f64, so `0.1f32 + 0.2f32` reported the f64 sum.
    "f32_add" | "f64_add" => float_binop(args, native_float_suffix(name), |a, b| a + b),
    "f32_sub" | "f64_sub" => float_binop(args, native_float_suffix(name), |a, b| a - b),
    "f32_mul" | "f64_mul" => float_binop(args, native_float_suffix(name), |a, b| a * b),
    "f32_div" | "f64_div" => float_binop(args, native_float_suffix(name), |a, b| a / b),
    "f32_eq" | "f64_eq" => float_cmp(args, natives, |a, b| a == b),
    "f32_lt" | "f64_lt" => float_cmp(args, natives, |a, b| a < b),
    "f32_gt" | "f64_gt" => float_cmp(args, natives, |a, b| a > b),
    "i8_to_string" => int_to_string(args, |v| (v as i8).to_string()),
    "i16_to_string" => int_to_string(args, |v| (v as i16).to_string()),
    "i32_to_string" => int_to_string(args, |v| (v as i32).to_string()),
    "i64_to_string" => int_to_string(args, |v| v.to_string()),
    "u8_to_string" => int_to_string(args, |v| (v as u8).to_string()),
    "u16_to_string" => int_to_string(args, |v| (v as u16).to_string()),
    "u32_to_string" => int_to_string(args, |v| (v as u32).to_string()),
    "u64_to_string" => int_to_string(args, |v| (v as u64).to_string()),
    "i64_to_u64" | "u8_to_u64" => int_to_int(args, NumSuffix::U64),
    // `init/src/number.mo`'s `U8/U16/U32/U64.to_i64`: payload identity, the
    // inverse of the widenings above. The interpreter's own u32/u64 and
    // String→List bridges call these, so their absence broke Rust-host
    // execution of `lang/src/core_eval.mo` too.
    "u8_to_i64" | "u16_to_i64" | "u32_to_i64" | "u64_to_i64" => int_to_int(args, NumSuffix::I64),
    // `i32_to_i64` is payload identity (`mask_to_suffix(v, I64) = v`);
    // `i64_to_i32` re-interprets the low 32 bits (`v as i32 as i64`),
    // which the compiled backend emits as trunc+sext.
    "i32_to_i64" => int_to_int(args, NumSuffix::I64),
    "i64_to_i32" => int_to_int(args, NumSuffix::I32),
    // `F32.to_string` prints the payload's f32 value (shortest-round-trip,
    // like the C runtime's formatter) — the old path printed the raw f64
    // payload for both widths.
    "f32_to_string" => float_to_string(args, NumSuffix::F32),
    // F64 <-> F32 (`init/src/number.mo`); see `float_convert`.
    "f64_to_f32" => float_convert(args, NumSuffix::F32),
    "f32_to_f64" => float_convert(args, NumSuffix::F64),
    // I64 <-> F64 (`init/src/number.mo`); see `int_to_float`/`float_to_int`.
    "i64_to_f64" => int_to_float(args),
    "f64_to_i64" => float_to_int(args),
    // The bit-pattern pair (`init/src/number.mo`'s `F64.to_bits`/`of_bits`
    // and `F32.to_bits`/`of_bits`, implementations/float-bit-conversions.md).
    // `F64`'s payload IS its IEEE-754 pattern, so both directions are the
    // identity on the raw word. `F32`'s payload is the f32-ROUNDED value in
    // a double, so `to_bits` narrows through `f32` first and reads the f32
    // pattern, and `of_bits` re-widens — the same shape as `float_convert`
    // above and, deliberately, the same shape as `monad_f32_to_bits`/
    // `monad_f32_of_bits` (runtime_core.c), because the two backends are
    // the differential oracle for this type.
    "f64_to_bits" => float_to_bits(args, NumSuffix::F64),
    "f64_of_bits" => bits_to_float(args, NumSuffix::F64),
    "f32_to_bits" => float_to_bits(args, NumSuffix::F32),
    "f32_of_bits" => bits_to_float(args, NumSuffix::F32),
    "f64_to_string" => float_to_string(args, NumSuffix::F64),
    // `f64_of_string` is the one F64 native with no F32 twin and no
    // `F64`-typed result: it is the decimal -> bit-pattern conversion the
    // COMPILER calls to lower a float literal (`codegen/emit.mo`'s
    // `compile_lit_ir`), so its result is the i64 the emitted constant
    // has to be. See `float_of_string`'s own note on the parse.
    "f64_of_string" => float_of_string(args),
    // `U64.bits_of_string` (`init/number.mo`): the u64 twin of the
    // parse above — digit text in, u64 bit pattern as an `I64` out.
    "string_to_u64_bits" => string_to_u64_bits(args),
    "string_eq" => string_eq(args, natives),
    "string_lt" => string_lt(args, natives),
    "string_gt" => string_gt(args, natives),
    "string_hash" => string_hash(args),
    "string_concat" => string_concat(args),
    "string_concat_list" => string_concat_list(args, natives),
    "string_length" => string_length(args),
    "string_count_newlines" => string_count_newlines(args),
    "string_trailing_chars" => string_trailing_chars(args),
    "string_to_lowercase" => string_to_lowercase(args),
    "string_starts_with" => string_starts_with(args, natives),
    "string_slice" => string_slice(args),
    "string_drop" => string_drop(args),
    "array_new" => array_new(args, natives),
    "array_len" => array_len(args),
    "array_get" => array_get(args, natives),
    "array_get_or" => array_get_or(args),
    "array_with" => array_with(args, natives),
    "array_set_in_place" => array_set_in_place(args, natives),
    "array_freeze" => array_freeze(args, natives),
    // `std/src/ref.mo`: a `Ref` is a `Cell` (view family) plus sharing, so
    // its reads/writes are `view_new`/`view_copy`/`view_set`. `view_update`
    // is dispatched from `core_eval::fire_or_accumulate` instead -- it needs
    // the full evaluator to apply its function.
    "view_add_i64" => view_add_i64(args, natives),
    "view_new" => view_new(args, natives),
    "view_copy" => view_copy(args, natives),
    "view_read_new" => view_split(args, natives, "view_read_new"),
    "view_mut_new" => view_split(args, natives, "view_mut_new"),
    "view_payload" => view_payload(args, natives),
    "view_call1" => view_call1(args, natives),
    "view_call2" => view_call2(args, natives),
    "view_call2v" => view_call2v(args, natives),
    "view_set" => view_set(args, natives),
    "view_free" => view_free(args, natives),
    "slot_new" => slot_new(args, natives),
    "slot_empty" => slot_empty(args, natives),
    "slot_take" => slot_take(args, natives),
    "slot_fill" => slot_fill(args, natives),
    "slot_peek" => slot_peek(args, natives),
    "slot_free" => slot_free(args, natives),
    "slice_of_list" => slice_of_list(args, natives),
    "slice_length" => slice_length(args, natives),
    "slice_get" => slice_get(args, natives),
    "slice_set" => slice_set(args, natives),
    "slice_split" => slice_split(args, natives),
    "slice_free" => slice_free(args, natives),
    "slice_get_in_bounds" => slice_get_in_bounds(args, natives),
    "slice_set_in_bounds" => slice_set_in_bounds(args, natives),
    "slice_split_in_bounds" => slice_split_in_bounds(args, natives),
    "string_get" => string_get(args, natives),
    "string_byte_at" => string_byte_at(args),
    "string_get_char" => string_get_char(args, natives),
    "string_to_list" => string_to_list(args, natives),
    "string_from_list" => string_from_list(args, natives),
    "io_pure" => io_pure(args, natives),
    "current_time" => current_time(natives),
    "current_time_nano" => current_time_nano(natives),
    "clock_now" => clock_now(args, natives),
    "bench_report" => bench_report(args, natives),
    "file_exists" => file_exists(args, natives),
    "is_dir" => is_dir(args, natives),
    // `std/io.mo`'s two raw-stdio natives, `RawIO` behind `.mo`
    // wrappers (the rest of stdio is `std/stream.mo`'s streams). Like
    // `current_time` above, `flush_stdout` is nullary -- there is no
    // argument to check, so no `NativeArgError` for one.
    "read_stdin_exact" => read_stdin_exact(args, natives),
    "flush_stdout" => flush_stdout(natives),
    "exec_child_output" => exec_child_output(args, natives),
    // The piped-subprocess family (`std/src/process.mo`, agent-skills.md
    // Phase 4) -- IO-returning, so none of them belongs in PURE_NATIVES.
    // Reads and writes are NOT natives: `proc_stream_fd` hands out an
    // `FdStream` view and the stream natives below do the I/O.
    "proc_spawn" => proc_spawn(args, natives),
    "proc_stream_fd" => proc_stream_fd(args, natives),
    "proc_wait" => proc_wait(args, natives),
    "proc_kill_group" => proc_kill_group(args, natives),
    // The tui mote's ONE terminal-control native (motes/tui/src/
    // terminal.mo) -- raw-mode enter/leave and TIOCGWINSZ merged behind
    // an I64 op flag, the same one-entry-point-one-flag shape
    // `proc_wait` sets. IO-returning, so not in PURE_NATIVES.
    "term_ctl" => term_ctl(args, natives),
    "fork_io" => fork_io(args, natives),
    // `fiber_wait_any` (plans/implementations/monad-fiber-scheduler.md P1).
    // The compiled runtime parks until one fiber of the set stops; this
    // host CANNOT park (its fibers are deferred thunks and it runs them at
    // the await), so there is nothing to wake it and nothing to wait for.
    // Answering -1 ("none stopped") is the honest degradation: the Monad
    // combinators above it then fall back to their documented sequential
    // behaviour instead of hanging.
    "fiber_wait_any" => Ok(raw_io_wrap(
      natives,
      Value::Lit(IrLit::Num(-1, NumSuffix::I64)),
    )?),
    // `await_fiber` is NOT dispatched here — it needs `globals`/`cache`
    // (not just `natives`) to actually run the fiber's deferred action;
    // `core_eval::fire_or_accumulate` intercepts it before ever calling
    // this function. See `await_fiber`'s own doc comment.
    "cancel_fiber" => cancel_fiber(args, natives),
    "sleep_io" => sleep_io(args, natives),
    "scope_new" => scope_new(natives),
    "scope_fork" => scope_fork(args, natives),
    "scope_drop" => scope_drop(args, natives),
    "channel_new" => channel_new(natives),
    "channel_put" => channel_put(args, natives),
    "channel_take" => channel_take(args, natives),
    "channel_try_take" => channel_try_take(args, natives),
    "channel_take_any" => channel_take_any(args, natives),
    "process_id" => process_id(),
    "sys_int" => sys_int(args, natives),
    "sys_str" => sys_str(args, natives),
    "sys_stat" => sys_stat(args, natives),
    "sys_dir_open" => sys_dir_open(args, natives),
    "sys_dir_next" => sys_dir_next(args, natives),
    "sys_dir_close" => sys_dir_close(args, natives),
    "build_commit" => build_commit(),
    // `Ptr.null : Ptr` (init/prelude.mo) — the NULL pointer, for C
    // functions whose callback argument is NULL (`SSL_set_verify` in
    // motes/tls is the first caller). A `Ptr` value is its raw machine
    // word under every backend, so 0 is the whole implementation.
    "ptr_null" => Ok(Value::Lit(IrLit::Num(0, NumSuffix::I64))),
    // `Ptr.minus_one : Ptr` (init/prelude.mo) -- the fixed (void*)-1
    // sentinel (SQLite's SQLITE_TRANSIENT). It takes no input, so it
    // cannot turn caller data into an address.
    "ptr_minus_one" => Ok(Value::Lit(IrLit::Num(-1, NumSuffix::I64))),
    // `std/dl.mo`'s loader natives. The Rust host has NO dlopen -- its FFI is
    // the interpreter, which has no raw addresses (`std/cstring.mo`'s own
    // doc comment says the same of `strlen`), so every one of these is a
    // deliberate refusal rather than a fake answer. A `Dl.load` under
    // `monad eval` therefore reports that the loader needs the compiled
    // backend instead of handing back a handle that means nothing.
    "dl_library_is_null" | "dl_sym_is_null" => Err(CoreEvalError::NativeArgError(
      "std/dl is compiled-backend only: this interpreter has no dlopen".into(),
    )),
    "dl_call0_i" | "dl_call1_i" | "dl_call1_s" | "dl_call1_v" | "dl_call1_sv" | "dl_call0_v"
    | "dl_call0_s" => Err(CoreEvalError::NativeArgError(
      "std/dl is compiled-backend only: this interpreter cannot call through a symbol".into(),
    )),
    // `Ptr.is_null : Ptr -> Bool` (init/prelude.mo). The compiled backends
    // compare the word against 0 in C; here a `Ptr` is its raw machine word,
    // so the same comparison is an integer test. This is the ONLY null test
    // Monad code has, because `Ptr` is `#[opaque]` with no `BEq` instance --
    // `p == Ptr.null` is `no instance of BEq for Ptr`.
    "ptr_is_null" => {
      let raw = extract_int(&args[0])?;
      make_bool(natives, raw == 0)
    }
    // `std/bytebuf.mo`. Registry-id handles — see `bytebuf_alloc`'s own
    // doc comment. No `bytebuf_ptr` arm (this evaluator has no raw
    // address to hand out); the four `IO`-typed ones are not in
    // `PURE_NATIVES` (like `file_exists`), while `bytebuf_len` is.
    "bytebuf_alloc" => bytebuf_alloc(args, natives),
    "bytebuf_of_list" => bytebuf_of_list(args, natives),
    "bytebuf_to_list" => bytebuf_to_list(args, natives),
    "bytebuf_free" => bytebuf_free(args, natives),
    "bytebuf_to_string" => bytebuf_to_string(args, natives),
    "bytebuf_of_string" => bytebuf_of_string(args, natives),
    "bytebuf_truncate" => bytebuf_truncate(args, natives),
    "bytebuf_copy_into" => bytebuf_copy_into(args, natives),
    // `std/stream.mo`'s byte streams -- `RawIO` natives behind `.mo`
    // wrappers, except the pure `std_fd` (in `PURE_NATIVES`).
    "stream_open" => stream_open(args, natives),
    "stream_read" => stream_read(args, natives),
    "stream_seek" => stream_seek(args, natives),
    "stream_write" => stream_write(args, natives),
    "stream_close" => stream_close(args, natives),
    "stream_fd" => stream_fd(args, natives),
    "stream_read_line" => stream_read_line(args, natives),
    "std_fd" => std_fd(args),
    // `std/watch.mo`'s inotify family: a watch is an `FdStream` slot, so the
    // four natives sit beside the byte streams and share their registry.
    // Linux only; elsewhere they report ENOSYS, matching the C stubs.
    "inotify_init" => inotify_init(args, natives),
    "inotify_add_watch" => inotify_add_watch(args, natives),
    "inotify_rm_watch" => inotify_rm_watch(args, natives),
    "inotify_read" => inotify_read(args, natives),
    "bytebuf_len" => bytebuf_len(args, natives),
    // `std/buf.mo`'s `Buf E`. Same registry convention as bytebuf above,
    // but the entry carries the element kind as well as the bytes: a
    // `Buf F32` needs to know how to reinterpret its payload, and the
    // kind is what `buf_elem_kind` reports and what every accessor
    // checks before touching memory.
    "buf_new_i64" => buf_new(args, natives, BufElem::I64),
    "buf_new_f64" => buf_new(args, natives, BufElem::F64),
    "buf_new_f32" => buf_new(args, natives, BufElem::F32),
    "buf_new_i32" => buf_new(args, natives, BufElem::I32),
    "buf_new_u8" => buf_new(args, natives, BufElem::U8),
    "buf_of_list" => buf_of_list(args, natives),
    "buf_of_bytebuf" => buf_of_bytebuf(args, natives),
    "buf_len" => buf_len(args, natives),
    "buf_elem_kind" => buf_elem_kind(args, natives),
    "buf_get_i64" => buf_get(args, natives, BufElem::I64),
    "buf_set_i64" => buf_set(args, natives, BufElem::I64),
    "buf_get_f64" => buf_get(args, natives, BufElem::F64),
    "buf_set_f64" => buf_set(args, natives, BufElem::F64),
    "buf_get_f32" => buf_get(args, natives, BufElem::F32),
    "buf_set_f32" => buf_set(args, natives, BufElem::F32),
    "buf_get_i32" => buf_get(args, natives, BufElem::I32),
    "buf_set_i32" => buf_set(args, natives, BufElem::I32),
    "buf_get_u8" => buf_get(args, natives, BufElem::U8),
    "buf_set_u8" => buf_set(args, natives, BufElem::U8),
    "buf_copy_into" => buf_copy_into(args, natives),
    "buf_blend_mask" => buf_blend_mask(args, natives),
    // The `_own` targets: the same impls as their `IO`-typed twins with the
    // single `RawIO.io` layer stripped -- the pure, threaded surface
    // (`init/buf-linear`). The compiled backend's `passthrough` wrap kind
    // (`codegen/src/natives.mo`) is the counterpart; no new C function
    // backs either, only the wrap kind differs per native TARGET.
    "bytebuf_alloc_own" => raw_io_unwrap(natives, bytebuf_alloc(args, natives)?),
    "bytebuf_of_list_own" => raw_io_unwrap(natives, bytebuf_of_list(args, natives)?),
    "bytebuf_of_string_own" => raw_io_unwrap(natives, bytebuf_of_string(args, natives)?),
    "bytebuf_to_list_own" => raw_io_unwrap(natives, bytebuf_to_list(args, natives)?),
    "bytebuf_to_string_own" => raw_io_unwrap(natives, bytebuf_to_string(args, natives)?),
    "bytebuf_free_own" => raw_io_unwrap(natives, bytebuf_free(args, natives)?),
    "bytebuf_truncate_own" => raw_io_unwrap(natives, bytebuf_truncate(args, natives)?),
    "bytebuf_copy_into_own" => raw_io_unwrap(natives, bytebuf_copy_into(args, natives)?),
    "buf_new_i64_own" => raw_io_unwrap(natives, buf_new(args, natives, BufElem::I64)?),
    "buf_new_f64_own" => raw_io_unwrap(natives, buf_new(args, natives, BufElem::F64)?),
    "buf_new_f32_own" => raw_io_unwrap(natives, buf_new(args, natives, BufElem::F32)?),
    "buf_new_i32_own" => raw_io_unwrap(natives, buf_new(args, natives, BufElem::I32)?),
    "buf_new_u8_own" => raw_io_unwrap(natives, buf_new(args, natives, BufElem::U8)?),
    "buf_of_list_own" => raw_io_unwrap(natives, buf_of_list(args, natives)?),
    "buf_of_bytebuf_own" => raw_io_unwrap(natives, buf_of_bytebuf(args, natives)?),
    "buf_set_i64_own" => raw_io_unwrap(natives, buf_set(args, natives, BufElem::I64)?),
    "buf_set_f64_own" => raw_io_unwrap(natives, buf_set(args, natives, BufElem::F64)?),
    "buf_set_f32_own" => raw_io_unwrap(natives, buf_set(args, natives, BufElem::F32)?),
    "buf_set_i32_own" => raw_io_unwrap(natives, buf_set(args, natives, BufElem::I32)?),
    "buf_set_u8_own" => raw_io_unwrap(natives, buf_set(args, natives, BufElem::U8)?),
    "buf_copy_into_own" => raw_io_unwrap(natives, buf_copy_into(args, natives)?),
    // `CoreEvalError::UnknownNative` is keyed by id everywhere else (the
    // evaluator, which has the id on hand when the id itself is out of
    // `NativeTable`'s range); this is the one call site that only has the
    // *name* (already resolved via `NativeTable::name` before calling
    // `exec_native`) — a name-shaped native the checker/lowering pass
    // interned but this table simply has no logic for, not a lowering
    // bug, so it gets `NativeArgError` rather than a second, name-keyed
    // variant of `UnknownNative`.
    other => Err(CoreEvalError::NativeArgError(format!(
      "unknown native: {other}"
    ))),
  }
}

fn extract_int(v: &Value) -> Result<i64, CoreEvalError> {
  match v {
    Value::Lit(IrLit::Num(n, _)) => Ok(*n),
    other => Err(CoreEvalError::NativeArgError(format!(
      "expected an int literal, got {other:?}"
    ))),
  }
}

fn extract_float(v: &Value) -> Result<f64, CoreEvalError> {
  match v {
    Value::Lit(IrLit::Float(f, _)) => Ok(f.0),
    other => Err(CoreEvalError::NativeArgError(format!(
      "expected a float literal, got {other:?}"
    ))),
  }
}

fn extract_string(v: &Value) -> Result<&str, CoreEvalError> {
  match v {
    Value::Lit(IrLit::Str(s)) => Ok(s.as_str()),
    other => Err(CoreEvalError::NativeArgError(format!(
      "expected a string literal, got {other:?}"
    ))),
  }
}

/// Like `extract_string`, but returns the underlying `SharedStr` itself
/// rather than a derived `&str` — needed only by `string_slice`/
/// `string_drop`, which construct a new O(1) view via `SharedStr::
/// subslice`/`drop_prefix` rather than a copied `&str`.
fn extract_shared_str(v: &Value) -> Result<&crate::shared_str::SharedStr, CoreEvalError> {
  match v {
    Value::Lit(IrLit::Str(s)) => Ok(s),
    other => Err(CoreEvalError::NativeArgError(format!(
      "expected a string literal, got {other:?}"
    ))),
  }
}

fn require_ctor(ctor: Option<CtorTag>, name: &'static str) -> Result<CtorTag, CoreEvalError> {
  ctor.ok_or_else(|| CoreEvalError::MissingWellKnownCtor(name))
}

fn make_bool(natives: &NativeTable, v: bool) -> Result<Value, CoreEvalError> {
  let ctor = if v {
    require_ctor(natives.well_known.bool_true, "Bool.true")?
  } else {
    require_ctor(natives.well_known.bool_false, "Bool.false")?
  };
  Ok(Value::Con {
    tag: ctor.tag,
    args: std::sync::Arc::new(Vec::new().into()),
  })
}

/// `Result.ok <payload>` as a `Value`, via the well-known ctor tags.
fn make_result_ok(natives: &NativeTable, payload: Value) -> Result<Value, CoreEvalError> {
  let ok = require_ctor(natives.well_known.result_ok, "Result.ok")?;
  Ok(Value::Con {
    tag: ok.tag,
    args: std::sync::Arc::new(vec![payload].into()),
  })
}

/// `Option.some`/`Option.none` as a `Value` (`Option.some`'s fixed runtime
/// tag matches `runtime.c`'s, but the interpreter resolves it from the
/// program like every native-built ctor here).
fn make_option(natives: &NativeTable, v: Option<Value>) -> Result<Value, CoreEvalError> {
  match v {
    Some(inner) => {
      let some = require_ctor(natives.well_known.option_some, "Option.some")?;
      Ok(Value::Con {
        tag: some.tag,
        args: std::sync::Arc::new(vec![inner].into()),
      })
    }
    None => {
      let none = require_ctor(natives.well_known.option_none, "Option.none")?;
      Ok(Value::Con {
        tag: none.tag,
        args: std::sync::Arc::new(Vec::new().into()),
      })
    }
  }
}

/// The width of an integer native, spelled as the first `_`-separated
/// segment of its name (`i8_add` -> `I8`, `u64_lt` -> `U64`) — what lets
/// the generic dispatch groups stay one arm per OPERATION while the
/// width-correct helpers get each native's own suffix.
fn native_int_suffix(name: &str) -> NumSuffix {
  match name.split('_').next().unwrap_or("") {
    "i8" => NumSuffix::I8,
    "i16" => NumSuffix::I16,
    "i32" => NumSuffix::I32,
    "i64" => NumSuffix::I64,
    "u8" => NumSuffix::U8,
    "u16" => NumSuffix::U16,
    "u32" => NumSuffix::U32,
    "u64" => NumSuffix::U64,
    _ => NumSuffix::I64,
  }
}

/// Same for the two float widths (`f32_add` -> `F32`, `f64_div` ->
/// `F64`).
fn native_float_suffix(name: &str) -> NumSuffix {
  if name.starts_with("f32") {
    NumSuffix::F32
  } else {
    NumSuffix::F64
  }
}

/// For operations whose operands are genuinely UNSIGNED (`u64_div`/
/// `u64_mod`): the raw `i64` payload is reinterpreted as `u64`, the
/// operation runs there, and the result is reinterpreted back. Only the
/// operations where signedness changes the ANSWER need this —
/// `add`/`sub`/`mul`/`xor` are bit-identical either way, and `beq`
/// compares bit patterns.
fn uint_binop(args: &[Value], op: fn(u64, u64) -> u64) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "uint binop needs 2 args".into(),
    ));
  }
  let a = extract_int(&args[0])? as u64;
  let b = extract_int(&args[1])? as u64;
  Ok(Value::Lit(IrLit::Num(op(a, b) as i64, NumSuffix::U64)))
}

/// The comparison twin of `uint_binop` (`u64_lt`/`u64_gt`): a `U64`
/// value near `u64::MAX` is a negative `i64` payload, so the compare
/// must run on the `u64` reinterpretation. `u8`/`u16`/`u32` comparisons
/// do not need this — their masked payloads are non-negative, so the
/// signed compare in `int_cmp_width` already answers as an unsigned one.
fn uint_cmp(
  args: &[Value],
  natives: &NativeTable,
  op: fn(u64, u64) -> bool,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "uint cmp needs 2 args".into(),
    ));
  }
  let a = extract_int(&args[0])? as u64;
  let b = extract_int(&args[1])? as u64;
  make_bool(natives, op(a, b))
}

/// Truncate/reinterpret `v`'s low bits to the Rust integer type matching
/// `suffix`, then sign/zero-extend back to `i64` — i.e. project `v` onto
/// its width's canonical range. This is what makes the width-specific
/// natives correct: without it, ops computed on the raw, unmasked `i64`
/// payload and always tagged the result `I64` regardless of the real
/// operand width, so e.g. two `U32` values congruent mod 2^32 but with
/// different raw `i64` representations compared unequal, and
/// `I8.add 100i8 100i8` compared against the wrapped `-56i8` reported
/// not-equal (the live bug that motivated the width-correct routing of
/// every integer family; see `int_binop_width` below).
fn mask_to_suffix(v: i64, suffix: NumSuffix) -> i64 {
  match suffix {
    NumSuffix::I8 => v as i8 as i64,
    NumSuffix::I16 => v as i16 as i64,
    NumSuffix::I32 => v as i32 as i64,
    NumSuffix::I64 => v,
    NumSuffix::U8 => v as u8 as i64,
    NumSuffix::U16 => v as u16 as i64,
    NumSuffix::U32 => v as u32 as i64,
    NumSuffix::U64 => v as u64 as i64,
    NumSuffix::F32 | NumSuffix::F64 => v, // not used for float ops
  }
}

/// Width-correct integer binop: masks both operands to `suffix`'s
/// canonical range before calling `op`, and masks the result again
/// before tagging it with `suffix`. Since both operands are pre-masked,
/// `op` itself can stay a plain `i64` closure — e.g. a masked `U32` sum
/// is at most just under 2^33, nowhere near `i64`'s own range, so no
/// separate `u32`-typed closure is needed even for `wrapping_shl`/
/// `wrapping_shr` (the pre-masked operand is always non-negative, so
/// plain `i64` shifts behave correctly).
fn int_binop_width(
  args: &[Value],
  suffix: NumSuffix,
  op: fn(i64, i64) -> i64,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "int binop needs 2 args".into(),
    ));
  }
  let a = mask_to_suffix(extract_int(&args[0])?, suffix);
  let b = mask_to_suffix(extract_int(&args[1])?, suffix);
  Ok(Value::Lit(IrLit::Num(
    mask_to_suffix(op(a, b), suffix),
    suffix,
  )))
}

/// Width-correct division: masks operands, yields 0 for a zero divisor
/// (the ledger's unified convention — what `i64_div` always did, while
/// `u32_div` used to hard-error), then masks the result. The masked
/// operands of `U8`/`U16`/`U32` are non-negative, so `wrapping_div` is
/// their unsigned division too. See `int_binop_width`'s doc comment.
fn int_div_width(args: &[Value], suffix: NumSuffix) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError("int div needs 2 args".into()));
  }
  let a = mask_to_suffix(extract_int(&args[0])?, suffix);
  let b = mask_to_suffix(extract_int(&args[1])?, suffix);
  let v = if b == 0 { 0 } else { a.wrapping_div(b) };
  Ok(Value::Lit(IrLit::Num(mask_to_suffix(v, suffix), suffix)))
}

/// Width-correct integer comparison: masks both operands to `suffix`'s
/// canonical range before comparing (see `int_binop_width`'s doc comment
/// for why — the unmasked raw comparison is the concrete `U32` bug this
/// family of helpers fixes).
fn int_cmp_width(
  args: &[Value],
  natives: &NativeTable,
  suffix: NumSuffix,
  op: fn(i64, i64) -> bool,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError("int cmp needs 2 args".into()));
  }
  let a = mask_to_suffix(extract_int(&args[0])?, suffix);
  let b = mask_to_suffix(extract_int(&args[1])?, suffix);
  make_bool(natives, op(a, b))
}

/// Width-correct float binop: an `F32` op computes in f32 — the operands
/// already carry the f32-rounded payload (parse-time `round_f32`, and
/// every native re-rounds on the way out), the result is rounded back
/// through `(v as f32) as f64`, and the literal is tagged `F32`. The old
/// path always computed and tagged f64, so `0.1f32 + 0.2f32` reported
/// the f64 sum and could never equal `0.3f32`.
fn float_binop(
  args: &[Value],
  suffix: NumSuffix,
  op: fn(f64, f64) -> f64,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "float binop needs 2 args".into(),
    ));
  }
  let a = extract_float(&args[0])?;
  let b = extract_float(&args[1])?;
  let v = op(a, b);
  let v = if suffix == NumSuffix::F32 {
    v as f32 as f64
  } else {
    v
  };
  Ok(Value::Lit(IrLit::Float(crate::term::F64Wrap(v), suffix)))
}

fn float_convert(args: &[Value], suffix: NumSuffix) -> Result<Value, CoreEvalError> {
  let Some(arg) = args.first() else {
    return Err(CoreEvalError::NativeArgError(
      "float conversion needs 1 arg".into(),
    ));
  };
  // Both directions round: narrowing must, and widening re-rounds an F32
  // payload that a literal left unrounded (runtime_core.c does the same).
  let v = extract_float(arg)? as f32 as f64;
  Ok(Value::Lit(IrLit::Float(crate::term::F64Wrap(v), suffix)))
}

fn int_to_float(args: &[Value]) -> Result<Value, CoreEvalError> {
  let Some(arg) = args.first() else {
    return Err(CoreEvalError::NativeArgError(
      "i64_to_f64 needs 1 arg".into(),
    ));
  };
  let v = extract_int(arg)? as f64;
  Ok(Value::Lit(IrLit::Float(
    crate::term::F64Wrap(v),
    NumSuffix::F64,
  )))
}

/// Truncates toward zero and saturates, NaN to 0 (Rust's `as`), the same
/// as `monad_f64_to_i64` in runtime_core.c.
fn float_to_int(args: &[Value]) -> Result<Value, CoreEvalError> {
  let Some(arg) = args.first() else {
    return Err(CoreEvalError::NativeArgError(
      "f64_to_i64 needs 1 arg".into(),
    ));
  };
  let v = extract_float(arg)? as i64;
  Ok(Value::Lit(IrLit::Num(v, NumSuffix::I64)))
}

/// `F64.to_bits`/`F32.to_bits`: the value's IEEE-754 pattern as an integer.
///
/// `F64` forwards the payload (it already IS the pattern, tagged `I64`).
/// `F32` narrows to `f32` and reads THAT pattern, tagged `U32` to match the
/// declaration — a raw word read of the payload would return the low half of
/// a double: `1.0f32`'s payload double `1.0` is `0x3FF0000000000000`, whose
/// low four bytes are `0`, not `0x3F800000`.
fn float_to_bits(args: &[Value], suffix: NumSuffix) -> Result<Value, CoreEvalError> {
  let Some(arg) = args.first() else {
    return Err(CoreEvalError::NativeArgError(
      "float to_bits needs 1 arg".into(),
    ));
  };
  let v = extract_float(arg)?;
  Ok(match suffix {
    NumSuffix::F32 => Value::Lit(IrLit::Num((v as f32).to_bits() as i64, NumSuffix::U32)),
    _ => Value::Lit(IrLit::Num(v.to_bits() as i64, NumSuffix::I64)),
  })
}

/// `F64.of_bits`/`F32.of_bits`: the `F32`/`F64` with that bit pattern.
///
/// The inverse of `float_to_bits` on every canonical pattern. `F32`
/// re-widens the narrowed value so the payload keeps the
/// uniform-storage invariant the compiled runtime applies
/// (`runtime_core.c`'s `monad_f32_bits`).
fn bits_to_float(args: &[Value], suffix: NumSuffix) -> Result<Value, CoreEvalError> {
  let Some(arg) = args.first() else {
    return Err(CoreEvalError::NativeArgError(
      "float of_bits needs 1 arg".into(),
    ));
  };
  let bits = extract_int(arg)? as u64;
  Ok(match suffix {
    NumSuffix::F32 => Value::Lit(IrLit::Float(
      crate::term::F64Wrap(f32::from_bits(bits as u32) as f64),
      NumSuffix::F32,
    )),
    _ => Value::Lit(IrLit::Float(
      crate::term::F64Wrap(f64::from_bits(bits)),
      NumSuffix::F64,
    )),
  })
}

fn float_cmp(
  args: &[Value],
  natives: &NativeTable,
  op: fn(f64, f64) -> bool,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "float cmp needs 2 args".into(),
    ));
  }
  let a = extract_float(&args[0])?;
  let b = extract_float(&args[1])?;
  make_bool(natives, op(a, b))
}

fn int_to_string(args: &[Value], fmt: fn(i64) -> String) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "int_to_string needs 1 arg".into(),
    ));
  }
  let v = extract_int(&args[0])?;
  Ok(Value::Lit(IrLit::Str(fmt(v).into())))
}

fn int_to_int(args: &[Value], suffix: NumSuffix) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError("int cast needs 1 arg".into()));
  }
  let v = extract_int(&args[0])?;
  // Mask to the target width instead of passing the raw payload through
  // unchanged — strictly safer (a no-op for an already-canonical value),
  // and correct for narrowing casts like `u32_to_u8`.
  Ok(Value::Lit(IrLit::Num(mask_to_suffix(v, suffix), suffix)))
}

/// `F32.to_string` prints the payload's f32 value (shortest-round-trip,
/// like the C runtime's formatter — the old path printed the raw f64
/// payload for both widths); `F64.to_string` prints the double.
fn float_to_string(args: &[Value], suffix: NumSuffix) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "float_to_string needs 1 arg".into(),
    ));
  }
  let v = extract_float(&args[0])?;
  let s = if suffix == NumSuffix::F32 {
    (v as f32).to_string()
  } else {
    v.to_string()
  };
  Ok(Value::Lit(IrLit::Str(s.into())))
}

/// The decimal -> double conversion behind `F64.bits_of_string`
/// (`init/number.mo`), returned as the `I64` bit pattern the compiled
/// backend stores in an `F64` slot. `f64::from_str` is what the parser
/// already uses for a float LITERAL (`core/src/term.rs`), so a literal
/// compiled by this host and one converted by the self-hosted compiler's
/// `strtod` (`runtime/src/runtime.c`) produce the same double.
///
/// Unparsable text yields 0.0 rather than an error, matching the C side:
/// this exists so a float literal can be lowered at all, and a wrong
/// constant is a test failure while a hard error here would be a
/// compiler that cannot compile its own corpus.
fn float_of_string(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "float_of_string needs 1 arg".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let v: f64 = s.trim().parse().unwrap_or(0.0);
  Ok(Value::Lit(IrLit::Num(v.to_bits() as i64, NumSuffix::I64)))
}

/// The exact decimal parse behind `U64.bits_of_string`
/// (`init/number.mo`): digit text in, its u64 bit pattern as an `I64`
/// out. `u64::from_str` is the same parse the parser's u64 fallback
/// performs on this host, so a literal converted here and one parsed
/// directly produce the same bits. Strict decimal digits only —
/// `from_str` also accepts a leading `+`, and `strtoull` (the C
/// runtime) would parse a prefix, so the digit scan keeps the three
/// backends identical. Unparsable or out-of-range text yields 0.
fn string_to_u64_bits(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "string_to_u64_bits needs 1 arg".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let v: i64 = if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
    s.parse::<u64>().map(|u| u as i64).unwrap_or(0)
  } else {
    0
  };
  Ok(Value::Lit(IrLit::Num(v, NumSuffix::I64)))
}

fn string_eq(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_eq needs 2 args".into(),
    ));
  }
  let a = extract_string(&args[0])?;
  let b = extract_string(&args[1])?;
  make_bool(natives, a == b)
}

/// Byte-lexicographic `<`/`>`, matching `init/string.mo`'s self-hosted
/// `bytes_lt`/`bytes_gt` semantics exactly (both walk `String.to_list`'s
/// `List U8` byte-by-byte; Rust's `&str` `Ord` is also plain byte-wise
/// comparison, since UTF-8's byte ordering agrees with codepoint
/// ordering). See self-hosted-compiler-perf.md Step 2: a temporary,
/// pragmatic native fast path for a self-hosted function whose cost was
/// dominated by an allocation-heavy `String` -> `List U8` conversion
/// rather than genuine self-hosted logic — mirrors `string_eq` above,
/// which already had this native path.
fn string_lt(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_lt needs 2 args".into(),
    ));
  }
  let a = extract_string(&args[0])?;
  let b = extract_string(&args[1])?;
  make_bool(natives, a < b)
}

fn string_gt(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_gt needs 2 args".into(),
    ));
  }
  let a = extract_string(&args[0])?;
  let b = extract_string(&args[1])?;
  make_bool(natives, a > b)
}

/// djb2 hash, bit-identical to `init/string.mo`'s self-hosted
/// `String.hash_bytes`/`String.hash` (`hash = hash*33 + byte`, seed
/// `5381`, folded left-to-right over the string's bytes — same wrapping
/// `U64` semantics as `u64_mul`/`u64_add` above, so a plain Rust `u64`
/// `wrapping_mul`/`wrapping_add` fold reproduces it exactly). Operates
/// directly on `s.as_bytes()` (UTF-8 bytes in source order), the same
/// bytes `String.to_list` would materialize as a `List U8` one cons cell
/// at a time — this just skips that allocation.
fn string_hash(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "string_hash needs 1 arg".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let hash = s.as_bytes().iter().fold(5381u64, |acc, &b| {
    acc.wrapping_mul(33).wrapping_add(b as u64)
  });
  Ok(Value::Lit(IrLit::Num(hash as i64, NumSuffix::U64)))
}

fn string_concat(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_concat needs 2 args".into(),
    ));
  }
  let a = extract_string(&args[0])?;
  let b = extract_string(&args[1])?;
  Ok(Value::Lit(IrLit::Str((a.to_string() + b).into())))
}

/// `String.concat_list` (init/string.mo). Concatenates a `List String`
/// in one pass instead of folding `String.concat`, which is quadratic in
/// the total length. The host needs it as much as the compiled runtime
/// does: building v31 means this evaluator interprets the compiler's own
/// LLVM emitters.
fn string_concat_list(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "string_concat_list needs 1 arg".into(),
    ));
  }
  let cons = require_ctor(natives.well_known.list_cons, "List.cons")?;
  let mut out = String::new();
  let mut node = &args[0];
  loop {
    match node {
      Value::Con { tag, args: fields } if *tag == cons.tag && fields.len() == 2 => {
        out.push_str(extract_string(&fields[0])?);
        node = &fields[1];
      }
      _ => break,
    }
  }
  Ok(Value::Lit(IrLit::Str(out.into())))
}

fn string_length(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "string_length needs 1 arg".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  Ok(Value::Lit(IrLit::Num(s.len() as i64, NumSuffix::I64)))
}

/// The byte range `string_count_newlines`/`string_trailing_chars` look
/// at: the first `len` bytes of `s`, clamped. Both take a LENGTH rather
/// than a pre-sliced string so that `resolve_ascending`
/// (`lang/parser/position.mo`) can ask about one segment per source span
/// without materialising it -- see those natives' doc comments in
/// `init/string.mo` for why a slice per span would be quadratic on the
/// compiled runtime.
fn prefix_bytes<'a>(s: &'a str, len: &Value) -> Result<&'a [u8], CoreEvalError> {
  let n = extract_int(len)?;
  let n = if n < 0 { 0 } else { n as usize };
  let bytes = s.as_bytes();
  Ok(&bytes[..n.min(bytes.len())])
}

fn string_count_newlines(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_count_newlines needs 2 args".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let n = prefix_bytes(s, &args[1])?
    .iter()
    .filter(|b| **b == b'\n')
    .count();
  Ok(Value::Lit(IrLit::Num(n as i64, NumSuffix::I64)))
}

/// Characters (not bytes) after the last newline in the range, or across
/// the whole range when it has none. A character is a byte that is not a
/// UTF-8 continuation byte -- `(b & 0xC0) != 0x80`, the same 0x80-0xBF
/// range `is_utf8_continuation_byte` (`lang/parser/position.mo`) tests
/// for. `runtime/src/runtime.c`'s `monad_string_trailing_chars` must
/// agree with this byte for byte: a disagreement surfaces as the host and
/// a self-compiled binary reporting different columns.
fn string_trailing_chars(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_trailing_chars needs 2 args".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let mut n: i64 = 0;
  for b in prefix_bytes(s, &args[1])? {
    if *b == b'\n' {
      n = 0;
    } else if (*b & 0xC0) != 0x80 {
      n += 1;
    }
  }
  Ok(Value::Lit(IrLit::Num(n, NumSuffix::I64)))
}

fn string_to_lowercase(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "string_to_lowercase needs 1 arg".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  Ok(Value::Lit(IrLit::Str(s.to_lowercase().into())))
}

fn string_starts_with(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_starts_with needs 2 args".into(),
    ));
  }
  let prefix = extract_string(&args[0])?;
  let s = extract_string(&args[1])?;
  make_bool(natives, s.starts_with(prefix))
}

fn string_slice(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "string_slice needs 3 args".into(),
    ));
  }
  let s = extract_shared_str(&args[0])?;
  let start = (extract_int(&args[1])?.max(0) as usize).min(s.len());
  let len = extract_int(&args[2])?.max(0) as usize;
  let end = start.saturating_add(len).min(s.len());
  // O(1): `SharedStr::subslice` shares `s`'s backing `Arc<str>` rather
  // than copying bytes -- this used to be `s.get(start..end).unwrap_or(
  // "").to_string()`, a full copy on every call regardless of how small
  // the slice was (the dominant cost of self-hosted parsing before
  // `SharedStr` existed; see `shared_str.rs`'s doc comment). Byte-
  // oriented, matching `string_length`/`string_get`'s own byte
  // semantics -- but unlike those, naive `[start..end]` indexing PANICS
  // if either bound doesn't land on a UTF-8 character boundary
  // (confirmed reachable: any string containing a multi-byte character,
  // sliced at an odd byte offset -- not just a theoretical edge case,
  // since string-processing code walks byte-by-byte, e.g. a parser's
  // `String.drop 1 s` pattern). `subslice` falls back to empty instead
  // of panicking for a bad boundary, matching this function's own
  // pre-existing out-of-range tolerance (an out-of-range `start` already
  // produced `""`, not an error).
  Ok(Value::Lit(IrLit::Str(s.subslice(start, end))))
}

fn string_drop(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_drop needs 2 args".into(),
    ));
  }
  let n = extract_int(&args[0])?.max(0) as usize;
  let s = extract_shared_str(&args[1])?;
  // See `string_slice`'s own comment: O(1) via `SharedStr::drop_prefix`,
  // same non-boundary/out-of-range fallback-to-empty behavior as before.
  Ok(Value::Lit(IrLit::Str(s.drop_prefix(n))))
}

// TODO: `IO` is slated to be replaced with an opaque indexed monad whose
// internal value isn't reachable via an ordinary constructor match --
// this `raw_io_io`-wrapping helper will need to change to whatever that
// type's own (non-structural) construction mechanism ends up being once
// that lands.
/// Wrap a raw value into a `RawIO` value: `RawIO.io inner` -- ONE layer.
/// Every `#[native]`/`#[extern "c"]` IO declaration is `RawIO`; the
/// `.mo` wrappers in `std/` add the user-facing `IO.mk` layer, exactly
/// the way `IO.pure` does it for `RawIO.pure` -- the interpreter-side
/// counterpart of codegen's `NativeWrapKind.raw_io_passthrough`.
fn raw_io_wrap(natives: &NativeTable, inner: Value) -> Result<Value, CoreEvalError> {
  let raw_io = require_ctor(natives.well_known.raw_io_io, "RawIO.io")?;
  Ok(Value::Con {
    tag: raw_io.tag,
    args: std::sync::Arc::new(vec![inner].into()),
  })
}

/// Strip ONE `RawIO.io` layer: the interpreter half of the `_own` (pure,
/// threaded) twin of an `IO`-typed native. The underlying impl mutates only
/// the handle it consumes and returns (the linear-mutation rule, AGENTS.md
/// "The IO wrapping rules"), so the same value with the wrapper removed is
/// the pure result. The compiled backend gets the same shape from
/// `NativeWrapKind.passthrough` on the `_own` target (`codegen/src/
/// natives.mo`); this helper is that wrap kind's counterpart.
fn raw_io_unwrap(natives: &NativeTable, value: Value) -> Result<Value, CoreEvalError> {
  let raw_io = require_ctor(natives.well_known.raw_io_io, "RawIO.io")?;
  match value {
    Value::Con { tag, args } if tag == raw_io.tag => match args.first() {
      Some(inner) => Ok(inner.clone()),
      None => Err(CoreEvalError::NativeArgError("RawIO.io needs 1 arg".into())),
    },
    _ => Err(CoreEvalError::NativeArgError(
      "raw_io_unwrap expected RawIO.io".into(),
    )),
  }
}

/// `io_pure (a : A) : RawIO A` — the native constructor for `RawIO`
/// values. Creates a single `RawIO.io` wrapper (ONE layer); the `IO.mk`
/// wrapping is done by `IO.pure` in the `.mo` source
/// (`IO.pure a := IO.mk (RawIO.pure a)`), like every other user-facing
/// wrapper.
fn io_pure(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let inner = args
    .first()
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError("io_pure needs 1 arg".into()))?;
  raw_io_wrap(natives, inner)
}

/// `io_bind (a : RawIO A) (f : A -> RawIO B) : RawIO B` — unwraps a
/// `RawIO A` value and applies `f` to the inner value. Needs the full
/// evaluator (like `await_fiber`) because applying `f` means calling
/// `core_eval::apply`. Dispatched from `fire_or_accumulate`, not
/// `exec_native`.
///
/// Unlike the compiled `monad_io_bind`, this is NOT a cancellation point.
/// Host fibers are lazy (forkIO defers the action, await runs it), so the
/// only possible cancellation is before the fiber starts; there is no
/// running body to interrupt. The compiled backend's bind check
/// (`runtime/src/runtime_core.c`, async-threading S1) is where a started
/// fiber observes the cancel.
pub fn io_bind(
  args: &[Value],
  globals: &crate::core_value::GlobalTable,
  natives: &NativeTable,
  cache: &mut crate::core_value::GlobalCache,
) -> Result<Value, CoreEvalError> {
  let io_val = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("io_bind needs 2 args".into()))?;
  let f = args
    .get(1)
    .ok_or_else(|| CoreEvalError::NativeArgError("io_bind needs 2 args".into()))?
    .clone();
  let raw_io = require_ctor(natives.well_known.raw_io_io, "RawIO.io")?;
  let inner = match io_val {
    Value::Con { tag, args } if *tag == raw_io.tag => args
      .first()
      .cloned()
      .ok_or_else(|| CoreEvalError::NativeArgError("RawIO.io constructor has no fields".into()))?,
    _ => {
      return Err(CoreEvalError::NativeArgError(format!(
        "io_bind expected a RawIO value, got {io_val:?}"
      )));
    }
  };
  crate::core_eval::apply(f, inner, globals, natives, cache)
}

// --- `std/array.mo` -------------------------------------------------
//
// An `Array A` value IS a `Value::Con` tagged `Array.mk` whose `args`
// are its elements: the length is the arg count, indexing is an arg
// index, and elements need no type information because `Value` carries
// none. The compiled backend's `Constructor` (`{header, tag,
// field_count, fields[]}`, runtime.c) has exactly the same shape, which
// is what lets one set of natives serve both runtimes.
//
// **`array_set_in_place` is O(1) COMPILED and O(n) INTERPRETED**, and
// that difference is inherent rather than an implementation shortcut:
// `Value::Con`'s `args` is an `Arc<ConArgs>` shared with whatever
// environment slot or global-cache entry the builder was read out of, so
// `Arc::make_mut` copies on every write here (see `Value::Con`'s own doc
// comment in `core_value.rs` -- the aliased case is the normal one).
// `monad_set_field` on the compiled side writes the real object. Both
// are CORRECT; only the cost differs. Anything building a large array
// under the interpreter should therefore prefer `array_new` +
// `array_with` folds or go through the compiled backend.

/// `array_new (n : I64) (fill : A) : Array A`.
fn array_new(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "array_new needs 2 args".into(),
    ));
  }
  let n = extract_int(&args[0])?;
  let mk = require_ctor(natives.well_known.array_mk, "Array.mk")?;
  let len = if n < 0 { 0 } else { n as usize };
  Ok(Value::Con {
    tag: mk.tag,
    args: std::sync::Arc::new(vec![args[1].clone(); len].into()),
  })
}

/// The elements of an `Array` value, or an error naming what came
/// instead -- shared by every `array_*` native below.
fn array_elems(v: &Value) -> Result<&[Value], CoreEvalError> {
  match v {
    Value::Con { args, .. } => Ok(args.as_ref().as_ref()),
    other => Err(CoreEvalError::NativeArgError(format!(
      "expected an Array, got {other:?}"
    ))),
  }
}

/// `array_len (a : Array A) : I64` -- O(1).
fn array_len(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "array_len needs 1 arg".into(),
    ));
  }
  let elems = array_elems(&args[0])?;
  Ok(Value::Lit(IrLit::Num(elems.len() as i64, NumSuffix::I64)))
}

/// `array_get (a : Array A) (i : I64) : Option A` -- `Option`, not a
/// panic, for the same reason `String.get` returns one: an
/// out-of-range read must not be undefined behaviour in the compiled
/// backend.
fn array_get(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "array_get needs 2 args".into(),
    ));
  }
  let elems = array_elems(&args[0])?;
  let idx = extract_int(&args[1])?;
  if idx < 0 || idx as usize >= elems.len() {
    return make_option(natives, None);
  }
  make_option(natives, Some(elems[idx as usize].clone()))
}

/// `array_get_or (a : Array A) (i : I64) (fallback : A) : A` -- the
/// allocation-free read. Out of range answers the fallback; in range
/// answers the element itself. No `Option` is built on the host either,
/// so both backends agree on the absence of a box.
fn array_get_or(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "array_get_or needs 3 args".into(),
    ));
  }
  let elems = array_elems(&args[0])?;
  let idx = extract_int(&args[1])?;
  if idx < 0 || idx as usize >= elems.len() {
    Ok(args[2].clone())
  } else {
    Ok(elems[idx as usize].clone())
  }
}

/// `array_with (a : Array A) (i : I64) (v : A) : Array A` -- the
/// persistent `set`: copy, then write, so the input is untouched. O(n)
/// by design; bulk construction is what the builder is for.
/// An out-of-range index returns the array unchanged (the total
/// counterpart of `array_get`'s `Option.none`).
fn array_with(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "array_with needs 3 args".into(),
    ));
  }
  let elems = array_elems(&args[0])?;
  let idx = extract_int(&args[1])?;
  if idx < 0 || idx as usize >= elems.len() {
    return Ok(args[0].clone());
  }
  let mk = require_ctor(natives.well_known.array_mk, "Array.mk")?;
  let mut next = elems.to_vec();
  next[idx as usize] = args[2].clone();
  Ok(Value::Con {
    tag: mk.tag,
    args: std::sync::Arc::new(next.into()),
  })
}

/// `array_set_in_place (b : ArrayBuilder A) (i : I64) (v : A) : IO Unit`.
/// See the section comment above for why this is O(n) here and O(1)
/// compiled. Returns `IO Unit`, so the mutated builder is reached
/// through the caller's own binding -- which, under the copying
/// semantics this runtime forces, is why `std/array.mo` builds through
/// `array_with` on the host path rather than relying on the write
/// being observable through an alias.
fn array_set_in_place(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "array_set_in_place needs 3 args".into(),
    ));
  }
  // Validate the shape and bounds so a bad index fails the same way on
  // both runtimes rather than silently doing nothing on one.
  let elems = array_elems(&args[0])?;
  let idx = extract_int(&args[1])?;
  if idx < 0 || idx as usize >= elems.len() {
    return Err(CoreEvalError::NativeArgError(format!(
      "array_set_in_place index {idx} out of range for length {}",
      elems.len()
    )));
  }
  // `IO Unit`'s payload: an empty string, never inspected -- `Unit` is
  // not in `WellKnownCtors` and nothing reads this value.
  raw_io_wrap(natives, Value::Lit(IrLit::Str(String::new().into())))
}

/// `array_freeze (b : ArrayBuilder A) : IO (Array A)` -- COPIES rather
/// than casting. A cast would leave the builder aliasing a value pure
/// code believes is immutable, and a later `array_set_in_place` would
/// mutate it: the one way this design can produce a wrong answer rather
/// than a slow one.
fn array_freeze(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "array_freeze needs 1 arg".into(),
    ));
  }
  let elems = array_elems(&args[0])?;
  let mk = require_ctor(natives.well_known.array_mk, "Array.mk")?;
  raw_io_wrap(
    natives,
    Value::Con {
      tag: mk.tag,
      args: std::sync::Arc::new(elems.to_vec().into()),
    },
  )
}

fn string_get(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_get needs 2 args".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let idx = extract_int(&args[1])?;
  let bytes = s.as_bytes();
  if idx < 0 || idx as usize >= bytes.len() {
    return make_option(natives, None);
  }
  let byte = bytes[idx as usize] as i64;
  make_option(natives, Some(Value::Lit(IrLit::Num(byte, NumSuffix::U8))))
}

/// `String.byte_at (s : String) (i : I64) : I64` — the byte at `i` with no
/// bounds check, as an `I64` in 0..255, or -1 when `i` is negative or past the
/// end. The compiled counterpart is `monad_string_byte_at` in
/// `runtime/src/runtime_core.c`; this exists because the reference
/// implementation must agree with it, and because `String.get`'s own bounds
/// check is an O(i) `memchr` on that side (it is free here — Rust slices carry
/// their length), which made a byte-by-byte scan quadratic in a compiled
/// binary.
///
/// A `NUL` inside the string reads as 0, exactly as the C does; -1 is
/// reserved for "there is no such index", which is what lets a scanner stop.
fn string_byte_at(args: &[Value]) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_byte_at needs 2 args".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let idx = extract_int(&args[1])?;
  let bytes = s.as_bytes();
  if idx < 0 || idx as usize >= bytes.len() {
    return Ok(Value::Lit(IrLit::Num(-1, NumSuffix::I64)));
  }
  Ok(Value::Lit(IrLit::Num(
    bytes[idx as usize] as i64,
    NumSuffix::I64,
  )))
}

/// `String.get_char (s : String) (i : I64) : Option Char` — indexes by
/// CHARACTER (not byte, unlike `string_get`'s `Option U8`), mirroring
/// the tree-walker's own `eval::native::string_get_char` exactly.
fn string_get_char(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "string_get_char needs 2 args".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let idx = extract_int(&args[1])?;
  let chars: Vec<char> = s.chars().collect();
  if idx < 0 || idx as usize >= chars.len() {
    return make_option(natives, None);
  }
  make_option(natives, Some(Value::Lit(IrLit::Char(chars[idx as usize]))))
}

/// `file_exists (path : String) : RawIO Bool` — returns a SINGLE
/// `RawIO.io`-wrapped `Bool`; the `.mo` wrapper `IO.file_exists_native`
/// adds `IO.mk`, which is what `Monad.bind`'s own `IO` instance
/// (init/io.mo) pattern-matches (`match a { io a => f a }`) and what the
/// compiled `raw_io_truthy_ptr_bool_result` wrap kind produces.
fn file_exists(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "file_exists needs 1 arg".into(),
    ));
  }
  let path = extract_string(&args[0])?;
  let exists = make_bool(natives, std::fs::metadata(path).is_ok())?;
  raw_io_wrap(natives, exists)
}

/// `IO.is_dir (path : String) : IO Bool` — see `file_exists`'s own doc
/// comment; a nonexistent path is simply not-a-directory, not an error
/// (matching `file_exists`'s own `.unwrap_or(false)`-shaped tolerance
/// for a path that doesn't exist).
fn is_dir(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError("is_dir needs 1 arg".into()));
  }
  let path = extract_string(&args[0])?;
  let is_dir = std::fs::metadata(path).map(|m| m.is_dir()).unwrap_or(false);
  let result = make_bool(natives, is_dir)?;
  raw_io_wrap(natives, result)
}

// --- `std/io.mo`'s raw stdio family --------------------------------
//
// The byte-level half of stdio, added for the language server (`lsp`):
// a framed protocol written to stdout, logging on stderr, and a stdin
// byte stream whose frames can be split across reads. See that group's
// own comment in `std/io.mo` for the contract each of these implements;
// `runtime/src/runtime.c` holds the compiled backend's matching half.
// Only `read_stdin_exact` and `flush_stdout` are natives now: stdio
// writes and `IO.read_line` are `std/stream.mo` streams on slots 0-2.

/// Bytes a previous `read_stdin_exact` call read but could not hand
/// over, because they are the start of a multi-byte UTF-8 character
/// whose remaining bytes had not arrived yet.
///
/// This exists because Monad's `String` here is an `Arc<str>` and MUST
/// be valid UTF-8, while `read_stdin_exact`'s caller treats the result
/// as an UNINTERPRETED BYTE STREAM and slices it at byte offsets it
/// takes from an LSP `Content-Length` header. Converting a chunk that
/// ends mid-character lossily (`from_utf8_lossy`) would replace that
/// character with U+FFFD, which is a DIFFERENT LENGTH in bytes -- and
/// every offset the caller computes afterwards would be shifted by the
/// difference. So the incomplete tail is held here and prepended to the
/// next read instead; the caller never sees it until it is a whole
/// character.
///
/// A process-wide `Mutex`, not a thread-local: stdin is process-wide
/// state, and two threads each holding a *half* of a character would
/// both hand over a corrupt stream.
static STDIN_CARRY: std::sync::Mutex<Vec<u8>> = std::sync::Mutex::new(Vec::new());

/// One UNBUFFERED `read(2)` from `fd`, retrying `EINTR`; `0` means EOF.
///
/// Every stdin reader here goes through this rather than
/// `std::io::stdin()`, matching `runtime.c`, whose readers all use
/// `read(0, ...)`. Rust's `Stdin` is an 8 KiB `BufReader`: a 1-byte
/// read through it pulls in everything the OS has ready, and those
/// bytes are then invisible to anything that looks at fd 0 itself.
/// `motes/tui/src/input.mo` reads one byte and then `poll(2)`s fd 0
/// (`term_ctl` op 3) to ask whether more of an escape sequence is
/// pending -- through the buffer, `poll` said "nothing" and the rest of
/// the keystroke waited for the NEXT keypress.
fn read_fd_raw(fd: libc::c_int, buf: &mut [u8]) -> std::io::Result<usize> {
  loop {
    let n = unsafe { libc::read(fd, buf.as_mut_ptr().cast(), buf.len()) };
    if n >= 0 {
      return Ok(n as usize);
    }
    let e = std::io::Error::last_os_error();
    if e.kind() != std::io::ErrorKind::Interrupted {
      return Err(e);
    }
  }
}

/// One `read` from stdin; `0` means EOF. Split out so both of
/// `read_stdin_exact`'s read sites (the fill loop and the
/// complete-the-character loop) share one error shape.
fn read_stdin_chunk(buf: &mut [u8]) -> Result<usize, CoreEvalError> {
  read_fd_raw(libc::STDIN_FILENO, buf)
    .map_err(|e| CoreEvalError::NativeArgError(format!("read_stdin_exact failed: {e}")))
}

/// `read_stdin_exact : I64 -> RawIO String` — blocking read of UP TO
/// `n` bytes from stdin; the result being SHORTER than `n` (including
/// `""`) means EOF, and `n <= 0` returns `""`.
///
/// Two rules here are load-bearing and a future reader will otherwise
/// "simplify" this into a lossy conversion -- see `STDIN_CARRY`'s own
/// doc comment for why they exist:
///
///   1. Never return `""` while not at EOF. An empty result means
///      end-of-stream to the caller's framing reader, which would then
///      abandon the rest of the message. This matters most for `n = 1`
///      (a byte-at-a-time reader), where the first byte of a multi-byte
///      character would otherwise be all we have to show.
///   2. Return the largest VALID UTF-8 PREFIX of what we hold, carrying
///      any incomplete trailing bytes over to the next call rather than
///      converting them. Only at EOF may a trailing incomplete sequence
///      be flushed with `from_utf8_lossy` (there is no next call to
///      complete it, and the caller's byte offsets are already past it).
///
/// Filling to `n` bytes before looking at UTF-8 is what makes "shorter
/// than `n`" a reliable EOF signal rather than "the OS happened to
/// return less than a pipe buffer this time".
fn read_stdin_exact(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "read_stdin_exact needs 1 arg".into(),
    ));
  }
  let n = extract_int(&args[0])?;
  if n <= 0 {
    return raw_io_wrap(natives, Value::Lit(IrLit::Str(String::new().into())));
  }
  let n = n as usize;
  let mut carry = match STDIN_CARRY.lock() {
    Ok(guard) => guard,
    // A panic in an unrelated native would otherwise turn every later
    // read into a hard error; the carried bytes are still the right
    // ones, so take them.
    Err(poisoned) => poisoned.into_inner(),
  };
  let mut buf: Vec<u8> = std::mem::take(&mut *carry);
  // A chunked line read can leave FAR more than `n` bytes here. Only the
  // first `n` are this call's (that is the "up to n" contract); the rest
  // goes back at the end of `buf`'s own leftovers below, in stream order.
  let mut rest: Vec<u8> = if buf.len() > n {
    buf.split_off(n)
  } else {
    Vec::new()
  };
  let mut chunk = vec![0u8; n];
  let mut eof = false;
  // Fill to `n` (or EOF) first.
  while buf.len() < n && !eof {
    let got = read_stdin_chunk(&mut chunk[..n - buf.len()])?;
    if got == 0 {
      eof = true;
    } else {
      buf.extend_from_slice(&chunk[..got]);
    }
  }
  let result = loop {
    match std::str::from_utf8(&buf) {
      Ok(s) => {
        let out = s.to_string();
        buf.clear();
        break out;
      }
      Err(e) => {
        let valid = e.valid_up_to();
        if valid > 0 {
          // A valid prefix plus a trailing (possibly incomplete)
          // character: hand over the prefix, carry the rest.
          let out = std::str::from_utf8(&buf[..valid])
            .expect("valid_up_to is a UTF-8 boundary")
            .to_string();
          buf.drain(..valid);
          break out;
        }
        if e.error_len().is_some() || eof {
          // Either the bytes are genuinely invalid (reading more can
          // never make them valid) or we are at EOF with a half
          // character. Nothing is left to wait for, so flush lossily --
          // still non-empty, so rule 1 above holds.
          let out = String::from_utf8_lossy(&buf).into_owned();
          buf.clear();
          break out;
        }
        // Entirely an incomplete character, and not at EOF: read on
        // rather than returning "" (rule 1). Bytes already carried past
        // `n` are next, not the descriptor.
        if !rest.is_empty() {
          let take = rest.len().min(4);
          buf.extend(rest.drain(..take));
        } else {
          let got = read_stdin_chunk(&mut chunk)?;
          if got == 0 {
            eof = true;
          } else {
            buf.extend_from_slice(&chunk[..got]);
          }
        }
      }
    }
  };
  *carry = buf;
  carry.extend_from_slice(&rest);
  drop(carry);
  raw_io_wrap(natives, Value::Lit(IrLit::Str(result.into())))
}

/// `flush_stdout : RawIO Unit` — flush stdout (Rust's `Stdout`, which
/// `stream_write` on slot 1 writes through). Nullary (like
/// `current_time`), so no argument check.
fn flush_stdout(natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::io::Write;
  if let Err(e) = std::io::stdout().lock().flush() {
    die_on_stdio_epipe(&e);
    return Err(CoreEvalError::NativeArgError(format!(
      "flush_stdout failed: {e}"
    )));
  }
  raw_io_wrap(natives, unit_value())
}

/// The process's own stdout/stderr die of SIGPIPE when the reader goes
/// away, as `runtime.c`'s `stdio_die_on_epipe` does: Rust ignores
/// SIGPIPE, so without this `prog | head` would keep printing into
/// nothing (the stdio writers discard their errors) instead of
/// stopping.
fn die_on_stdio_epipe(e: &std::io::Error) {
  if e.kind() == std::io::ErrorKind::BrokenPipe {
    unsafe {
      libc::signal(libc::SIGPIPE, libc::SIG_DFL);
      libc::raise(libc::SIGPIPE);
    }
  }
}

fn string_to_list(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "string_to_list needs 1 arg".into(),
    ));
  }
  let s = extract_string(&args[0])?;
  let cons = require_ctor(natives.well_known.list_cons, "List.cons")?;
  let empty = require_ctor(natives.well_known.list_empty, "List.empty")?;
  let mut result = Value::Con {
    tag: empty.tag,
    args: std::sync::Arc::new(Vec::new().into()),
  };
  for &byte in s.as_bytes().iter().rev() {
    result = Value::Con {
      tag: cons.tag,
      args: std::sync::Arc::new(
        vec![Value::Lit(IrLit::Num(byte as i64, NumSuffix::U8)), result].into(),
      ),
    };
  }
  Ok(result)
}

fn string_from_list(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "string_from_list needs 1 arg".into(),
    ));
  }
  let cons = require_ctor(natives.well_known.list_cons, "List.cons")?;
  let empty = require_ctor(natives.well_known.list_empty, "List.empty")?;
  let mut bytes = Vec::new();
  let mut cur = &args[0];
  loop {
    match cur {
      Value::Con { tag, args } if *tag == empty.tag && args.is_empty() => break,
      Value::Con { tag, args: cargs } if *tag == cons.tag && cargs.len() == cons.arity as usize => {
        bytes.push(extract_int(&cargs[0])? as u8);
        cur = &cargs[1];
      }
      other => {
        return Err(CoreEvalError::NativeArgError(format!(
          "expected a List U8 value, got {other:?}"
        )));
      }
    }
  }
  let s = String::from_utf8(bytes).map_err(|e| {
    CoreEvalError::NativeArgError(format!("invalid UTF-8 in string_from_list: {e}"))
  })?;
  Ok(Value::Lit(IrLit::Str(s.into())))
}

/// `std/bytebuf.mo`'s five interpreter-backed natives. A `ByteBuf` under
/// this evaluator is a REGISTRY id (`runtime::global::register`), the
/// same opaque-handle convention `fork_io`/`scope_new` use; the compiled
/// backend instead carries a pointer to a `BufObj` (bytebuf.mo's module
/// doc is the cross-backend contract, and values never cross backends).
/// `bytebuf_ptr` deliberately has no arm — this evaluator has no raw
/// address to hand out, so forcing it reports
/// `unknown native: bytebuf_ptr`.
///
/// The recorded length is this side's `Vec` length (`bytebuf_len`),
/// which is also what `bytebuf_to_list` clamps `len` to — matching the
/// compiled `BufObj.len` clamp exactly, so the two backends read back
/// the same bytes for every argument, in-contract or not.
fn bytebuf_alloc(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let n = match args.first() {
    Some(v) => extract_int(v)?,
    None => {
      return Err(CoreEvalError::NativeArgError(
        "bytebuf_alloc needs 1 arg".into(),
      ));
    }
  };
  let len = if n < 0 { 0 } else { n as usize };
  let id = register_byte_buf(vec![0u8; len]);
  raw_io_wrap(natives, handle_value(id))
}

fn bytebuf_of_list(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "bytebuf_of_list needs 1 arg".into(),
    ));
  }
  let bytes = byte_list_bytes(&args[0], natives)?;
  let id = register_byte_buf(bytes);
  raw_io_wrap(natives, handle_value(id))
}

/// Walk a `List U8` value into owned bytes — `string_from_list`'s own
/// cons/empty walk, minus the UTF-8 check a byte buffer must not have
/// (a buffer may legitimately hold any bytes; a String may not).
fn byte_list_bytes(v: &Value, natives: &NativeTable) -> Result<Vec<u8>, CoreEvalError> {
  let cons = require_ctor(natives.well_known.list_cons, "List.cons")?;
  let empty = require_ctor(natives.well_known.list_empty, "List.empty")?;
  let mut bytes = Vec::new();
  let mut cur = v;
  loop {
    match cur {
      Value::Con { tag, args } if *tag == empty.tag && args.is_empty() => break,
      Value::Con { tag, args: cargs } if *tag == cons.tag && cargs.len() == cons.arity as usize => {
        bytes.push(extract_int(&cargs[0])? as u8);
        cur = &cargs[1];
      }
      other => {
        return Err(CoreEvalError::NativeArgError(format!(
          "expected a List U8 value, got {other:?}"
        )));
      }
    }
  }
  Ok(bytes)
}

fn bytebuf_to_list(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "bytebuf_to_list needs 2 args".into(),
    ));
  }
  let id = extract_handle_id(&args[0])?;
  let len = extract_int(&args[1])?;
  let bytes = buf_bytes(id, "bytebuf_to_list")?;
  // Same clamping `string_to_list` does for its byte source: a
  // non-positive length is an empty list, never an error. The `min` is
  // the recorded-length clamp the compiled `BufObj` also applies.
  let take = if len <= 0 {
    0
  } else {
    (len as usize).min(bytes.len())
  };
  let cons = require_ctor(natives.well_known.list_cons, "List.cons")?;
  let empty = require_ctor(natives.well_known.list_empty, "List.empty")?;
  let mut result = Value::Con {
    tag: empty.tag,
    args: std::sync::Arc::new(Vec::new().into()),
  };
  for &byte in bytes[..take].iter().rev() {
    result = Value::Con {
      tag: cons.tag,
      args: std::sync::Arc::new(
        vec![Value::Lit(IrLit::Num(byte as i64, NumSuffix::U8)), result].into(),
      ),
    };
  }
  raw_io_wrap(natives, buf_pair(natives, result, id)?)
}

/// Wrap a buffer accessor's result as the builtin `Pair` (`value`, handle)
/// the threaded surface returns — the same shape `monad_view_copy` builds in
/// C and `view_copy` builds here. The handle is the SAME registry id, so the
/// caller threads it on instead of naming the buffer twice (the affine /
/// linear rule would reject `Pair.pair (get b) b`).
fn buf_pair(natives: &NativeTable, value: Value, handle: u64) -> Result<Value, CoreEvalError> {
  let pair = require_ctor(natives.well_known.pair_pair, "Pair.pair")?;
  Ok(Value::Con {
    tag: pair.tag,
    args: std::sync::Arc::new(vec![value, handle_value(handle)].into()),
  })
}

/// Pure (no `IO`) and so in `PURE_NATIVES`; the registry entry holds the
/// bytes, so their count IS the recorded length, exactly as the compiled
/// `BufObj`'s `len` field is. Returns `Pair U64 ByteBuf`.
fn bytebuf_len(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let id = match args.first() {
    Some(v) => extract_handle_id(v)?,
    None => {
      return Err(CoreEvalError::NativeArgError(
        "bytebuf_len needs 1 arg".into(),
      ));
    }
  };
  let len = buf_measure(id, "bytebuf_len")?;
  buf_pair(
    natives,
    Value::Lit(IrLit::Num(len as i64, NumSuffix::U64)),
    id,
  )
}

/// `std/buf.mo`'s element kinds, matching `runtime/src/runtime_core.c`'s
/// `MONAD_ELEM_*` constants exactly. The correspondence is the contract
/// that makes a differential test meaningful: a `Buf F32` under this
/// evaluator holds f32-exact `f64` payload words, exactly as the compiled
/// `BufObj` holds `float` bytes that widen to the same numbers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BufElem {
  I64,
  F64,
  F32,
  I32,
  U8,
}

impl BufElem {
  /// The wire code `buf_elem_kind` reports; must equal `MONAD_ELEM_*`.
  fn code(self) -> i64 {
    match self {
      BufElem::I64 => 0,
      BufElem::F64 => 1,
      BufElem::F32 => 2,
      BufElem::I32 => 3,
      BufElem::U8 => 4,
    }
  }

  /// Bytes per element. Must agree with `buf_elem_size` in
  /// `runtime/src/runtime_core.c` BYTE FOR BYTE -- that agreement is the
  /// entire point of having both backends, and a stride disagreement is
  /// exactly the class of divergence a differential oracle is for.
  ///
  /// Every kind is named and the fallback is the SMALLEST stride, matching
  /// the C. `U8` used to fall into a `_ => 8` arm here AND a
  /// `default: return 8` there, so both backends sized a u8 element at
  /// eight bytes while every accessor addressed one -- a bug that was
  /// identical on both sides, which is why a differential test could not
  /// have caught it and a `copy_into` at a nonzero offset did.
  fn bytes(self) -> usize {
    match self {
      BufElem::I64 | BufElem::F64 => 8,
      BufElem::F32 | BufElem::I32 => 4,
      BufElem::U8 => 1,
    }
  }
}

/// One interpreted `Buf`: the element kind plus the raw payload bytes.
/// Byte-oriented rather than `Vec<i64>` ON PURPOSE -- an `F32` element is
/// four bytes, and storing it in an eight-byte slot would make this side's
/// layout differ from the compiled `BufObj`'s, which is exactly the
/// divergence a differential oracle is supposed to catch.
struct InterpretedBuf {
  kind: BufElem,
  bytes: Vec<u8>,
}

/// Register `bytes` as the ONE buffer representation this evaluator has.
///
/// `ByteBuf` and `Buf U8` are the same thing (one `BufObj` heap kind in the
/// compiled backend, `MONAD_BUF_TAG`), so both are registered here as a
/// `BufElem::U8` `InterpretedBuf` rather than in two tables keyed by two Rust
/// types. Before this, `ByteBuf` was a bare `Vec<u8>` and `Buf U8` an
/// `InterpretedBuf`, which is why `buf_of_bytebuf` had to COPY; with one
/// representation the handle is shared and the cast is free, matching the
/// compiled backend's behaviour exactly.
fn register_byte_buf(bytes: Vec<u8>) -> u64 {
  crate::runtime::global::register(InterpretedBuf {
    kind: BufElem::U8,
    bytes,
  })
}

/// The bytes of the buffer `id` names, cloned out of the registry. A missing
/// or wrong-kind handle is an error naming `who`, never a silently empty
/// buffer -- the same contract the compiled `buf_elem_ok` gate has.
///
/// CLONES, so use it only where the bytes are actually wanted; `buf_measure`
/// is the non-copying form for a length read or a bare validation.
fn buf_bytes(id: u64, who: &str) -> Result<Vec<u8>, CoreEvalError> {
  crate::runtime::global::with::<InterpretedBuf, _>(id, |b| b.bytes.clone())
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("{who}: no buffer for handle {id}")))
}

/// The recorded byte count of the buffer `id` names, read WITHOUT copying the
/// payload, and the validation both `ByteBuf.length` and the `Buf U8` cast
/// need. `buf_bytes` would turn either into an O(n) clone of a buffer whose
/// size is exactly what is being asked for.
fn buf_measure(id: u64, who: &str) -> Result<usize, CoreEvalError> {
  crate::runtime::global::with::<InterpretedBuf, _>(id, |b| b.bytes.len())
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("{who}: no buffer for handle {id}")))
}

impl InterpretedBuf {
  fn element_count(&self) -> i64 {
    (self.bytes.len() / self.kind.bytes()) as i64
  }

  /// Is `idx` inside this buffer, and does it hold `want`? The single
  /// place the checks live, mirroring `buf_elem_ok` in the C.
  fn ok(&self, idx: i64, want: BufElem) -> bool {
    self.kind == want && idx >= 0 && idx < self.element_count()
  }
}

fn buf_lookup(id: u64) -> Result<InterpretedBuf, CoreEvalError> {
  crate::runtime::global::with::<InterpretedBuf, _>(id, |b| InterpretedBuf {
    kind: b.kind,
    bytes: b.bytes.clone(),
  })
  .ok_or_else(|| CoreEvalError::NativeArgError(format!("no buffer for handle {id}")))
}

/// `buf_new_* : I64 -> RawIO (Buf E)` -- `n` zeroed elements. A negative
/// or absurd count clamps to empty, exactly as `buf_new` in the C does.
fn buf_new(args: &[Value], natives: &NativeTable, kind: BufElem) -> Result<Value, CoreEvalError> {
  let n = match args.first() {
    Some(v) => extract_int(v)?,
    None => {
      return Err(CoreEvalError::NativeArgError("buf_new needs 1 arg".into()));
    }
  };
  let count = if n < 0 { 0usize } else { n as usize };
  let len = count.saturating_mul(kind.bytes());
  let id = crate::runtime::global::register(InterpretedBuf {
    kind,
    bytes: vec![0u8; len],
  });
  raw_io_wrap(natives, handle_value(id))
}

/// `buf_of_list : List U8 -> RawIO (Buf U8)` -- `bytebuf_of_list`'s walk,
/// registered as a `BufObj` of the u8 element kind.
fn buf_of_list(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "buf_of_list needs 1 arg".into(),
    ));
  }
  let bytes = byte_list_bytes(&args[0], natives)?;
  let id = crate::runtime::global::register(InterpretedBuf {
    kind: BufElem::U8,
    bytes,
  });
  raw_io_wrap(natives, handle_value(id))
}

/// `buf_of_bytebuf : ByteBuf -> RawIO (Buf U8)` -- interpreted the two
/// surfaces hold different values (a `Vec<u8>` and an `InterpretedBuf`), so
/// this COPIES; compiled they are the same `BufObj` and it is a cast.
fn buf_of_bytebuf(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.is_empty() {
    return Err(CoreEvalError::NativeArgError(
      "buf_of_bytebuf needs 1 arg".into(),
    ));
  }
  let id = extract_handle_id(&args[0])?;
  // ONE representation (see `register_byte_buf`): the handle already names a
  // `BufElem::U8` `InterpretedBuf`, which is what a `Buf U8` is, so this is
  // the identity -- the cast the compiled backend makes, not a copy.
  buf_measure(id, "buf_of_bytebuf")?;
  raw_io_wrap(natives, args[0].clone())
}

/// `buf_len : Buf E -> Pair U64 (Buf E)` -- the ELEMENT count (not bytes).
fn buf_len(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let id = match args.first() {
    Some(v) => extract_handle_id(v)?,
    None => {
      return Err(CoreEvalError::NativeArgError("buf_len needs 1 arg".into()));
    }
  };
  let b = buf_lookup(id)?;
  buf_pair(
    natives,
    Value::Lit(IrLit::Num(b.element_count() as i64, NumSuffix::U64)),
    id,
  )
}

/// `buf_elem_kind : Buf E -> Pair I64 (Buf E)` -- the `MONAD_ELEM_*` code.
fn buf_elem_kind(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let id = match args.first() {
    Some(v) => extract_handle_id(v)?,
    None => {
      return Err(CoreEvalError::NativeArgError(
        "buf_elem_kind needs 1 arg".into(),
      ));
    }
  };
  let b = buf_lookup(id)?;
  buf_pair(
    natives,
    Value::Lit(IrLit::Num(b.kind.code(), NumSuffix::I64)),
    id,
  )
}

/// Read element `idx` as the integer / bit-pattern word the native ABI
/// uses. Out of range or wrong kind reads zero, matching
/// `monad_buf_get_*`'s total behaviour so the two backends agree even on
/// an index the caller should not have passed.
fn buf_get(args: &[Value], natives: &NativeTable, want: BufElem) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError("buf_get needs 2 args".into()));
  }
  let id = extract_handle_id(&args[0])?;
  let idx = extract_int(&args[1])?;
  let b = buf_lookup(id)?;
  let suffix = match want {
    BufElem::F32 => NumSuffix::F32,
    BufElem::F64 => NumSuffix::F64,
    BufElem::I32 => NumSuffix::I32,
    BufElem::U8 => NumSuffix::U8,
    BufElem::I64 => NumSuffix::I64,
  };
  // The float kinds answer an `F32`/`F64` VALUE, not bits: the payload is a
  // single-precision (resp. double) element, and the runtime carries an
  // `F32` as the f32-rounded value held in a double (`bits_to_float`). This
  // returned `IrLit::Num(f64_bits, F32)` -- an integer whose digits happened
  // to be a bit pattern -- which every consumer of a float then rejected.
  if matches!(want, BufElem::F32 | BufElem::F64) {
    let v = if !b.ok(idx, want) {
      0.0
    } else {
      let off = idx as usize * want.bytes();
      if want == BufElem::F32 {
        let mut a = [0u8; 4];
        a.copy_from_slice(&b.bytes[off..off + 4]);
        f32::from_le_bytes(a) as f64
      } else {
        let mut a = [0u8; 8];
        a.copy_from_slice(&b.bytes[off..off + 8]);
        f64::from_le_bytes(a)
      }
    };
    return buf_pair(
      natives,
      Value::Lit(IrLit::Float(crate::term::F64Wrap(v), suffix)),
      id,
    );
  }
  let word = if !b.ok(idx, want) {
    0
  } else {
    let off = idx as usize * want.bytes();
    match want {
      BufElem::I64 => {
        let mut a = [0u8; 8];
        a.copy_from_slice(&b.bytes[off..off + 8]);
        i64::from_le_bytes(a)
      }
      // The float kinds returned above; these are the integer walk.
      BufElem::F32 | BufElem::F64 => 0,
      BufElem::I32 => {
        let mut a = [0u8; 4];
        a.copy_from_slice(&b.bytes[off..off + 4]);
        i32::from_le_bytes(a) as i64
      }
      BufElem::U8 => b.bytes[off] as i64,
    }
  };
  buf_pair(natives, Value::Lit(IrLit::Num(word, suffix)), id)
}

/// `buf_set_* : Buf E -> I64 -> word -> RawIO (Buf E)`. Out of range or
/// wrong kind writes nothing; the buffer handle is consumed and returned.
fn buf_set(args: &[Value], natives: &NativeTable, want: BufElem) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError("buf_set needs 3 args".into()));
  }
  let id = extract_handle_id(&args[0])?;
  let idx = extract_int(&args[1])?;
  // The value arrives in its OWN boundary convention: an `F32`/`F64` payload
  // is a FLOAT literal (the f32-rounded value held in a double, see
  // `bits_to_float`), not a bit pattern. Reading it with `extract_int` was
  // why every `set_f32` under this evaluator reported "expected an int
  // literal, got Lit(Float(...))".
  let (wide, word) = match want {
    BufElem::F32 | BufElem::F64 => (extract_float(&args[2])?, 0),
    _ => (0.0, extract_int(&args[2])?),
  };
  crate::runtime::global::with_mut::<InterpretedBuf, _>(id, |b| {
    if !b.ok(idx, want) {
      return;
    }
    let off = idx as usize * want.bytes();
    match want {
      BufElem::I64 => b.bytes[off..off + 8].copy_from_slice(&word.to_le_bytes()),
      BufElem::F64 => b.bytes[off..off + 8].copy_from_slice(&wide.to_le_bytes()),
      BufElem::F32 => {
        // Narrow before storing, so the payload holds the single-precision
        // value a kernel reads -- `monad_buf_set_f32`'s `(float)d`.
        let f = wide as f32;
        b.bytes[off..off + 4].copy_from_slice(&f.to_le_bytes());
      }
      BufElem::I32 => b.bytes[off..off + 4].copy_from_slice(&(word as i32).to_le_bytes()),
      BufElem::U8 => b.bytes[off] = (word & 0xFF) as u8,
    }
  })
  .ok_or_else(|| CoreEvalError::NativeArgError(format!("buf_set: no buffer for handle {id}")))?;
  raw_io_wrap(natives, handle_value(id))
}

/// `buf_copy_into : Buf E -> I64 -> Buf E -> RawIO (Buf E)` -- copy
/// every element of `src` into `dst` at `off`, clamped to `dst`'s
/// remaining element count. Same element kind only. `src` is cloned out
/// first, so `dst == src` cannot double-borrow the registry (the same
/// reason `bytebuf_copy_into` does).
fn buf_copy_into(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "buf_copy_into needs 3 args".into(),
    ));
  }
  let dst_id = extract_handle_id(&args[0])?;
  let off = extract_int(&args[1])?;
  let src_id = extract_handle_id(&args[2])?;
  let src = buf_lookup(src_id)?;
  crate::runtime::global::with_mut::<InterpretedBuf, _>(dst_id, |dst| {
    if dst.kind != src.kind || off < 0 || off > dst.element_count() {
      return;
    }
    let room = dst.element_count() - off;
    let n = src.element_count().min(room) as usize;
    let stride = dst.kind.bytes();
    let from = 0..n * stride;
    let to = off as usize * stride;
    // `copy_from_slice` panics on overlap; the two ranges are disjoint
    // slices of ONE vector only when `dst == src`, and the compiled
    // `memmove` allows that, so splice through a temporary to match.
    let chunk: Vec<u8> = src.bytes[from].to_vec();
    dst.bytes[to..to + chunk.len()].copy_from_slice(&chunk);
  })
  .ok_or_else(|| {
    CoreEvalError::NativeArgError(format!("buf_copy_into: no buffer for handle {dst_id}"))
  })?;
  raw_io_wrap(natives, buf_pair(natives, handle_value(dst_id), src_id)?)
}

/// `buf_blend_mask : Shared (Buf U8) -> I64 -> I64 -> I64 -> I64 ->
/// Shared (Buf U8) -> I64 -> I64 -> I64 -> I64 -> I64 -> I64 ->
/// I64 -> I64 -> I64 -> I64 -> RawIO Unit` -- composite a coverage
/// mask into a pixel buffer, one native call per glyph instead of one
/// interpreted loop per pixel.
///
/// The arithmetic is `canopy_raster`'s `Buffer.blend`, term for term
/// (src-over, straight alpha, mask byte 0 = skip, fully covered opaque
/// source = overwrite), so the compiled and interpreted paths draw the
/// same bytes. `coverage.rs`-style rounding is done with `f64::round`
/// and a clamp, matching `channel_byte`.
///
/// A malformed call (negative extents, a handle that is not a `U8`
/// buffer) is a no-op rather than a panic: this runs inside a UI event
/// loop, where a wrong-looking frame beats a dead renderer.
fn buf_blend_mask(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 15 {
    return Err(CoreEvalError::NativeArgError(
      "buf_blend_mask needs 15 args".into(),
    ));
  }
  let dst_id = extract_handle_id(&args[0])?;
  let x = extract_int(&args[1])?;
  let y = extract_int(&args[2])?;
  let w = extract_int(&args[3])?;
  let h = extract_int(&args[4])?;
  let mask_id = extract_handle_id(&args[5])?;
  let sr = extract_int(&args[6])?;
  let sg = extract_int(&args[7])?;
  let sb = extract_int(&args[8])?;
  let sa_byte = extract_int(&args[9])?;
  let stride = extract_int(&args[10])?;
  let dst_h = extract_int(&args[11])?;
  let cx0 = extract_int(&args[12])?;
  let cy0 = extract_int(&args[13])?;
  let cx1 = extract_int(&args[14])?;
  let cy1 = args
    .get(15)
    .map(extract_int)
    .transpose()?
    .unwrap_or(i64::MAX);

  // The mask is copied OUT first so `dst == mask` cannot double-borrow the
  // registry -- the same reason `buf_copy_into` clones its source.
  let mask = buf_bytes(mask_id, "buf_blend_mask")?;
  if w <= 0 || h <= 0 || stride <= 0 || cx1 <= cx0 || cy1 <= cy0 {
    return raw_io_wrap(natives, unit_value());
  }

  let sa = sa_byte.max(0).min(255) as f64 / 255.0;
  // `f64` throughout, not `f32`: `Canvas.blend` computes in `F64` and
  // `channel_byte` rounds the result, so an `f32` intermediate would differ in
  // the last bit on some pixels and put the compiled and interpreted goldens
  // one step apart. The native's job is to be FASTER than the Monad loop, not
  // to be a second implementation of the arithmetic.
  crate::runtime::global::with_mut::<InterpretedBuf, _>(dst_id, |dst| {
    if dst.kind != BufElem::U8 {
      return;
    }
    let dst_len = dst.bytes.len() as i64;
    // The write window, clipped to the mask, the clip rect and the buffer.
    let clip_x0 = cx0.max(x);
    let clip_x1 = cx1.min(x + w);
    let clip_y0 = cy0.max(y);
    let clip_y1 = cy1.min(y + h).min(dst_h);
    if clip_x1 <= clip_x0 || clip_y1 <= clip_y0 {
      return;
    }
    for py in clip_y0..clip_y1 {
      let dy = py - y;
      let row = py * stride;
      for px in clip_x0..clip_x1 {
        let dx = px - x;
        // `Canvas.blend`'s own coverage: the mask byte over 255.
        let cov = mask[(dy * w + dx) as usize] as f64 / 255.0;
        // The COMBINED alpha, which is what `Canvas.blend` calls `sa`: the
        // tint's own alpha times this pixel's coverage. `keep` is `1 - a`, not
        // `1 - tint_alpha` -- getting that wrong drops the destination's
        // contribution on every partly covered pixel, which is every
        // anti-aliased edge in the frame.
        let a = sa * cov;
        if a <= 0.0 {
          continue;
        }
        let keep = 1.0 - a;
        let i = (row + px * 4) as usize;
        if i as i64 + 4 > dst_len {
          continue;
        }
        if a > 0.999999 {
          // `Canvas.set_pixel`'s path: a fully covered opaque source overwrites.
          dst.bytes[i] = sr.clamp(0, 255) as u8;
          dst.bytes[i + 1] = sg.clamp(0, 255) as u8;
          dst.bytes[i + 2] = sb.clamp(0, 255) as u8;
          dst.bytes[i + 3] = sa_byte.clamp(0, 255) as u8;
          continue;
        }
        let dr = dst.bytes[i] as i64;
        let dg = dst.bytes[i + 1] as i64;
        let db = dst.bytes[i + 2] as i64;
        let da = dst.bytes[i + 3] as i64;
        dst.bytes[i] = channel_byte(sr as f64 * a + dr as f64 * keep);
        dst.bytes[i + 1] = channel_byte(sg as f64 * a + dg as f64 * keep);
        dst.bytes[i + 2] = channel_byte(sb as f64 * a + db as f64 * keep);
        dst.bytes[i + 3] = channel_byte(a * 255.0 + da as f64 * keep);
      }
    }
  })
  .ok_or_else(|| {
    CoreEvalError::NativeArgError(format!("buf_blend_mask: no buffer for handle {dst_id}"))
  })?;
  raw_io_wrap(natives, unit_value())
}

/// A `[0, 255]` float as a byte, rounded and clamped -- `canopy_raster`'s
/// `buffer.channel_byte`, reproduced here because the runtime has no access to
/// a mote's Monad source. Rounding rather than truncation matters: truncating
/// darkens every blended pixel by up to one step per composite, which a golden
/// over two overlapping shapes shows immediately.
fn channel_byte(v: f64) -> u8 {
  let rounded = v.round();
  if rounded < 0.0 {
    0
  } else if rounded > 255.0 {
    255
  } else {
    rounded as u8
  }
}

/// `len` bytes as a `String`, clamped exactly as `bytebuf_to_list`
/// clamps. A `String` here must be UTF-8, so bytes that are not come
/// back lossily (U+FFFD); the compiled backend copies them verbatim.
/// `RawIO` (one `raw_io_wrap` layer): `ByteBuf.to_string` adds `IO.mk`.
fn bytebuf_to_string(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "bytebuf_to_string needs 2 args".into(),
    ));
  }
  let id = extract_handle_id(&args[0])?;
  let len = extract_int(&args[1])?;
  let bytes = buf_bytes(id, "bytebuf_to_string")?;
  let take = if len <= 0 {
    0
  } else {
    (len as usize).min(bytes.len())
  };
  let text = String::from_utf8_lossy(&bytes[..take]).into_owned();
  raw_io_wrap(
    natives,
    buf_pair(natives, Value::Lit(IrLit::Str(text.into())), id)?,
  )
}

/// `bytebuf_of_string : String -> RawIO ByteBuf` -- a fresh registry
/// buffer holding the string's bytes.
fn bytebuf_of_string(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let s = match args.first() {
    Some(v) => extract_string(v)?,
    None => {
      return Err(CoreEvalError::NativeArgError(
        "bytebuf_of_string needs 1 arg".into(),
      ));
    }
  };
  let id = register_byte_buf(s.as_bytes().to_vec());
  raw_io_wrap(natives, handle_value(id))
}

/// `bytebuf_truncate : ByteBuf -> I64 -> RawIO Unit` -- shrink the
/// buffer to its first `n` bytes, `n` clamped to `[0, len]` (never
/// grows, like the compiled `BufObj`'s `len` store).
fn bytebuf_truncate(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "bytebuf_truncate needs 2 args".into(),
    ));
  }
  let id = extract_handle_id(&args[0])?;
  let n = extract_int(&args[1])?.max(0) as usize;
  crate::runtime::global::with_mut::<InterpretedBuf, _>(id, |v| v.bytes.truncate(n)).ok_or_else(
    || CoreEvalError::NativeArgError(format!("bytebuf_truncate: no buffer for handle {id}")),
  )?;
  raw_io_wrap(natives, handle_value(id))
}

/// `bytebuf_copy_into : ByteBuf -> I64 -> ByteBuf -> RawIO ByteBuf` --
/// copy all of `src` into `dst` at `offset`, clamped to `dst`'s length
/// (never grows it); an offset outside `[0, len]` copies nothing. `src`
/// is cloned out first, so `dst == src` cannot double-borrow the
/// registry. Returns `dst` (the consumed-and-returned handle).
fn bytebuf_copy_into(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "bytebuf_copy_into needs 3 args".into(),
    ));
  }
  let dst = extract_handle_id(&args[0])?;
  let offset = extract_int(&args[1])?;
  let src_id = extract_handle_id(&args[2])?;
  let src = buf_bytes(src_id, "bytebuf_copy_into")?;
  crate::runtime::global::with_mut::<InterpretedBuf, _>(dst, |v| {
    if offset >= 0 && (offset as usize) <= v.bytes.len() {
      let at = offset as usize;
      let n = src.len().min(v.bytes.len() - at);
      v.bytes[at..at + n].copy_from_slice(&src[..n]);
    }
  })
  .ok_or_else(|| {
    CoreEvalError::NativeArgError(format!("bytebuf_copy_into: no buffer for handle {dst}"))
  })?;
  raw_io_wrap(natives, buf_pair(natives, handle_value(dst), src_id)?)
}

// --- `std/stream.mo`'s byte streams --------------------------------
//
// An `FdStream` here is a slot in `FD_STREAMS`, an `I64` like `Child`'s
// handle. Slots 0/1/2 are stdio, preassigned, so the pure `std_fd n`
// is `n` -- the same value the compiled backend uses, where an
// `FdStream` IS the descriptor. Handle values still never cross
// backends.
//
// stdin is read raw (`read_fd_raw`), like every other stdin reader
// here, so `poll(2)` on fd 0 and the next raw read see what this one
// left. stdout and stderr are written through Rust's own handles, so a
// stream write interleaves in order with `println!`-backed output.
//
// A failure is `Result.err (Pair.pair <kind code> <message>)`: the code
// is `StreamErrorKind`'s declaration index (`stream_error_code`), which
// `std/stream.mo`'s `stream_result` decodes.

enum FdKind {
  Stdin,
  Stdout,
  Stderr,
  File(std::fs::File),
}

/// One stream slot. `carry` holds bytes a CHUNKED line read pulled off the
/// stream after the newline; the next read on this slot serves them first
/// (`stream_read` drains them before touching the descriptor). stdin's
/// carry is `STDIN_CARRY` instead, so `read_stdin_exact` and the line
/// reader share one buffer. Child views need no entry at all: their
/// `BufReader` keeps the surplus itself.
struct FdEntry {
  kind: FdKind,
  carry: Vec<u8>,
}

impl FdEntry {
  fn new(kind: FdKind) -> FdEntry {
    FdEntry {
      kind,
      carry: Vec::new(),
    }
  }
}

static FD_STREAMS: std::sync::LazyLock<std::sync::Mutex<Vec<Option<FdEntry>>>> =
  std::sync::LazyLock::new(|| {
    std::sync::Mutex::new(vec![
      Some(FdEntry::new(FdKind::Stdin)),
      Some(FdEntry::new(FdKind::Stdout)),
      Some(FdEntry::new(FdKind::Stderr)),
    ])
  });

fn fd_streams() -> Result<std::sync::MutexGuard<'static, Vec<Option<FdEntry>>>, CoreEvalError> {
  FD_STREAMS
    .lock()
    .map_err(|_| CoreEvalError::NativeArgError("stream registry poisoned".into()))
}

/// Register `entry` in the stream table and return its slot -- the
/// `FdStream` value. Slots 0-2 are the preassigned stdio entries; a slot a
/// previous `stream_close` freed is reused before the table grows.
fn fd_stream_slot(entry: FdEntry) -> Result<i64, CoreEvalError> {
  let mut reg = fd_streams()?;
  let slot = match reg.iter().skip(3).position(|e| e.is_none()) {
    Some(i) => i + 3,
    None => {
      reg.push(None);
      reg.len() - 1
    }
  };
  reg[slot] = Some(entry);
  Ok(slot as i64)
}

// ── Ref (std/src/ref.mo) ────────────────────────────────────────────────
//
// A `Ref` is a slot in `REF_SLOTS`, an I64 registry index like `FdStream`'s.
// Slots are never removed: a `Ref` has no drop operation, and a server's
// state outlives every request by design.
//
// `view_update` is evaluator-backed (it applies a closure), so it lives
// beside `await_fiber` and is dispatched from `core_eval::fire_or_accumulate`
// rather than `exec_native`. The other four are ordinary arms. The registry
// lock is never held across `apply`: host fibers run on this one thread, so
// nothing can write the slot between the read and the store, and the
// function is free to touch any `Ref`, this one included. The compiled
// runtime gets the same contract from a compare-and-swap retry loop.

static REF_SLOTS: std::sync::LazyLock<std::sync::Mutex<Vec<Option<Value>>>> =
  std::sync::LazyLock::new(|| std::sync::Mutex::new(Vec::new()));

fn ref_registry() -> Result<std::sync::MutexGuard<'static, Vec<Option<Value>>>, CoreEvalError> {
  REF_SLOTS
    .lock()
    .map_err(|_| CoreEvalError::NativeArgError("ref registry poisoned".into()))
}

fn ref_slot(handle: u64, name: &str) -> Result<usize, CoreEvalError> {
  usize::try_from(handle)
    .map_err(|_| CoreEvalError::NativeArgError(format!("{name}: no such ref {handle}")))
}

/// `View.scope`: hand the payload to a continuation, returning its result.
/// The payload is never copied, which is what makes a non-`Copy` one lawful
/// to observe. Evaluator-backed (it applies `f`), so not in `PURE_NATIVES`.
pub fn view_scope(
  args: &[Value],
  globals: &crate::core_value::GlobalTable,
  natives: &NativeTable,
  cache: &mut crate::core_value::GlobalCache,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "view_scope needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let idx = view_slot(handle, "view_scope")?;
  let payload = views()?
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_scope: no such Cell {handle}")))?;
  let f = args[1].clone();
  let out = crate::core_eval::apply(f, payload, globals, natives, cache)?;
  raw_io_wrap(natives, out)
}

/// `View.read (v : View A) (f : A -> B) : B` (`init/src/view.mo`).
///
/// `View.scope`'s shape minus the `Cell`: a view holds the payload's own
/// word (`view_split_impl` returns the same word it was given), so applying
/// the continuation here is "read the payload, hand it over". Unlike
/// `view_scope` the result is the BARE `B` -- `View.read` is not an `IO`
/// operation, so there is no `raw_io_wrap`.
pub fn view_read(
  args: &[Value],
  globals: &crate::core_value::GlobalTable,
  natives: &NativeTable,
  cache: &mut crate::core_value::GlobalCache,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "view_read needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let idx = view_slot(handle, "view_read")?;
  let payload = views()?
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_read: no such Cell {handle}")))?;
  let f = args[1].clone();
  crate::core_eval::apply(f, payload, globals, natives, cache)
}

/// `View.map (f : A -> B) (v : View A) : View B` (`init/src/view.mo`).
///
/// The sound replacement for `View.read`'s elimination shape: apply `f` to
/// the payload and wrap the result in a FRESH cell, returning a `View B`.
/// The payload never escapes the View wrapper as an owner. See
/// plans/type-system/view-read-map.md.
pub fn view_map(
  args: &[Value],
  globals: &crate::core_value::GlobalTable,
  natives: &NativeTable,
  cache: &mut crate::core_value::GlobalCache,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "view_map needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let idx = view_slot(handle, "view_map")?;
  let payload = views()?
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_map: no such Cell {handle}")))?;
  let f = args[1].clone();
  let result = crate::core_eval::apply(f, payload, globals, natives, cache)?;
  // Allocate a fresh cell holding the result, exactly like `view_new`.
  let mut reg = views()?;
  reg.push(Some(result));
  let id = (reg.len() - 1) as u64;
  drop(reg);
  Ok(handle_value(VIEW_HANDLE_BASE + id))
}

/// `Ref.add_i64 (r : Ref I64) (delta : I64) : IO I64`.
fn view_add_i64(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "view_add_i64 needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let delta = extract_int(&args[1])?;
  let idx = ref_slot(handle, "view_add_i64")?;
  let mut reg = ref_registry()?;
  let current = reg
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_add_i64: no such ref {handle}")))?;
  let sum = extract_int(&current)?.wrapping_add(delta);
  if let Some(slot) = reg.get_mut(idx) {
    *slot = Some(Value::Lit(IrLit::Num(sum, NumSuffix::I64)));
  }
  drop(reg);
  raw_io_wrap(natives, Value::Lit(IrLit::Num(sum, NumSuffix::I64)))
}

// ── Cell (init/src/view.mo) ────────────────────────────────────────────
//
// The linear handle over one Copy payload. The host does NOT enforce
// linearity (the usual parity gap, like `priv` and the affine rule), so
// this registry is what stands in for the type system: `view_free` clears
// the slot, and a later op on the same id is an error rather than reading
// a stale value. Ids are offset so they cannot collide with `Ref`'s
// (which start at 0).
static VIEWS: std::sync::LazyLock<std::sync::Mutex<Vec<Option<Value>>>> =
  std::sync::LazyLock::new(|| std::sync::Mutex::new(Vec::new()));

const VIEW_HANDLE_BASE: u64 = 1 << 40;

fn views() -> Result<std::sync::MutexGuard<'static, Vec<Option<Value>>>, CoreEvalError> {
  VIEWS
    .lock()
    .map_err(|_| CoreEvalError::NativeArgError("view registry poisoned".into()))
}

fn view_slot(handle: u64, name: &str) -> Result<usize, CoreEvalError> {
  if handle < VIEW_HANDLE_BASE {
    return Err(CoreEvalError::NativeArgError(format!(
      "{name}: not a Cell handle {handle}"
    )));
  }
  usize::try_from(handle - VIEW_HANDLE_BASE)
    .map_err(|_| CoreEvalError::NativeArgError(format!("{name}: no such Cell {handle}")))
}

fn view_new(args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let init = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("view_new needs 1 arg".into()))?;
  let mut reg = views()?;
  reg.push(Some(init.clone()));
  let id = (reg.len() - 1) as u64;
  drop(reg);
  Ok(handle_value(VIEW_HANDLE_BASE + id))
}

/// `Cell.view` (M4) and `Cell.view_mut` (M6): split a view off a cell.
///
/// Both are PURE in the same sense as `view_copy`: the view names the cell's
/// own payload and writes nothing, so no other reference can witness a change.
/// Returns the cell and the view as one `Pair`, matching the `.mo` signature.
///
/// The view carries NO separate registry slot: it is the same handle, tagged
/// by its TYPE (`View A` is `Copy`, `MutView A` is not). That is sound because
/// a view cannot extract or write the payload on its own -- every operation on
/// one goes back through the cell handle.
fn view_split(args: &[Value], natives: &NativeTable, op: &str) -> Result<Value, CoreEvalError> {
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError(format!("{op} needs 1 arg")))?,
  )?;
  // Validate the handle is a live Cell before handing out a view of it.
  let idx = view_slot(handle, op)?;
  let reg = views()?;
  if reg.get(idx).and_then(|slot| slot.as_ref()).is_none() {
    return Err(CoreEvalError::NativeArgError(format!(
      "{op}: no such Cell {handle}"
    )));
  }
  drop(reg);
  let pair_ctor = require_ctor(natives.well_known.pair_pair, "Pair.pair")?;
  Ok(Value::Con {
    tag: pair_ctor.tag,
    args: std::sync::Arc::new(vec![handle_value(handle), handle_value(handle)].into()),
  })
}

/// `View.clone` (`init/src/view.mo`): read the payload word out of a view.
///
/// Pure: it observes the payload and writes nothing, and the `[Copy A]` on the
/// `.mo` declaration is what makes the duplicate lawful. A view names the same
/// payload as its owning cell, so this is exactly `view_copy`'s payload half.
fn view_payload(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let _ = natives;
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("view_payload needs 1 arg".into()))?,
  )?;
  let idx = view_slot(handle, "view_payload")?;
  let reg = views()?;
  let value = reg
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_payload: no such Cell {handle}")))?;
  drop(reg);
  Ok(value)
}

/// `View.call1`/`call2`/`call2v` (`init/src/view.mo`): apply a function held in
/// a view. Calling reads the closure without extracting it, which is why a
/// function-typed payload needs no `Copy`.
///
/// `call2v` takes its FIRST argument as a view too, so a non-`Copy` value can
/// be tested against every element without being duplicated.
fn view_call1(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  view_apply(args, natives, 1)
}

fn view_call2(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  view_apply(args, natives, 2)
}

fn view_call2v(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  view_apply(args, natives, 2)
}

/// Shared body of the `view_call*` family: read the closure out of the view,
/// resolve its arguments (the first as a view when `view_args` says so) and
/// hand them to the evaluator's application.
fn view_apply(
  args: &[Value],
  natives: &NativeTable,
  _arity: usize,
) -> Result<Value, CoreEvalError> {
  let _ = natives;
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("view_call needs 1 arg".into()))?,
  )?;
  let idx = view_slot(handle, "view_call")?;
  let reg = views()?;
  let closure = reg
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_call: no such Cell {handle}")))?;
  drop(reg);
  // The evaluator applies a closure through `view_scope`-style dispatch; the
  // compiled backend does the same via `apply_closureN`. The interpreter's
  // application path is `core_eval`, so a `view_call*` there is surfaced as an
  // unimplemented native rather than silently answering a wrong value.
  Err(CoreEvalError::NativeArgError(format!(
    "view_call: a view of a closure cannot be applied by the interpreter yet (handle {handle}, closure {closure:?})"
  )))
}

fn view_copy(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("view_copy needs 1 arg".into()))?,
  )?;
  let idx = view_slot(handle, "view_copy")?;
  let reg = views()?;
  let value = reg
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_copy: no such Cell {handle}")))?;
  drop(reg);
  // The `.mo` native declares `RawIO (Pair A (Cell A))`: the payload and
  // the same handle must travel as one value. Build a real Pair, the same
  // shape the compiled runtime builds in C with tag 15.
  let pair_ctor = require_ctor(natives.well_known.pair_pair, "Pair.pair")?;
  let pair = Value::Con {
    tag: pair_ctor.tag,
    args: std::sync::Arc::new(vec![value, handle_value(handle)].into()),
  };
  Ok(pair)
}

fn view_set(args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "view_set needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let idx = view_slot(handle, "view_set")?;
  let mut reg = views()?;
  let slot = reg
    .get_mut(idx)
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_set: no such Cell {handle}")))?;
  if slot.is_none() {
    return Err(CoreEvalError::NativeArgError(format!(
      "view_set: Cell {handle} was freed"
    )));
  }
  *slot = Some(args[1].clone());
  drop(reg);
  Ok(handle_value(handle))
}

fn view_free(args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("view_free needs 1 arg".into()))?,
  )?;
  let idx = view_slot(handle, "view_free")?;
  let mut reg = views()?;
  let slot = reg
    .get_mut(idx)
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_free: no such Cell {handle}")))?;
  *slot = None;
  drop(reg);
  Ok(unit_value())
}

// ── Slot (init/src/view.mo) ────────────────────────────────────────────
//
// The empty/full linear handle. Same registry-as-type-system discipline as
// `Cell`: the host does not enforce linearity, so the state (`full`) and the
// cleared slot are what make a use-after-free a native error. The handle
// space is offset past `Cell`'s so the two registries cannot collide.

struct SlotState {
  full: bool,
  payload: Option<Value>,
}

static SLOT_STATES: std::sync::LazyLock<std::sync::Mutex<Vec<Option<SlotState>>>> =
  std::sync::LazyLock::new(|| std::sync::Mutex::new(Vec::new()));

const SLOT_HANDLE_BASE: u64 = (1 << 40) + (1 << 39);

fn slot_states() -> Result<std::sync::MutexGuard<'static, Vec<Option<SlotState>>>, CoreEvalError> {
  SLOT_STATES
    .lock()
    .map_err(|_| CoreEvalError::NativeArgError("slot registry poisoned".into()))
}

fn slot_index(handle: u64, name: &str) -> Result<usize, CoreEvalError> {
  if handle < SLOT_HANDLE_BASE {
    return Err(CoreEvalError::NativeArgError(format!(
      "{name}: not a Slot handle {handle}"
    )));
  }
  usize::try_from(handle - SLOT_HANDLE_BASE)
    .map_err(|_| CoreEvalError::NativeArgError(format!("{name}: no such Slot {handle}")))
}

fn slot_new(args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let init = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("slot_new needs 1 arg".into()))?;
  let mut reg = slot_states()?;
  reg.push(Some(SlotState {
    full: true,
    payload: Some(init.clone()),
  }));
  let id = (reg.len() - 1) as u64;
  drop(reg);
  Ok(handle_value(SLOT_HANDLE_BASE + id))
}

fn slot_empty(_args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let mut reg = slot_states()?;
  reg.push(Some(SlotState {
    full: false,
    payload: None,
  }));
  let id = (reg.len() - 1) as u64;
  drop(reg);
  Ok(handle_value(SLOT_HANDLE_BASE + id))
}

fn slot_take(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("slot_take needs 1 arg".into()))?,
  )?;
  let idx = slot_index(handle, "slot_take")?;
  let mut reg = slot_states()?;
  let state = reg
    .get_mut(idx)
    .and_then(|slot| slot.as_mut())
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("slot_take: no such Slot {handle}")))?;
  if !state.full {
    return Err(CoreEvalError::NativeArgError(format!(
      "slot_take: Slot {handle} is empty"
    )));
  }
  let value = state.payload.take().ok_or_else(|| {
    CoreEvalError::NativeArgError(format!("slot_take: Slot {handle} has no payload"))
  })?;
  state.full = false;
  drop(reg);
  let pair_ctor = require_ctor(natives.well_known.pair_pair, "Pair.pair")?;
  let pair = Value::Con {
    tag: pair_ctor.tag,
    args: std::sync::Arc::new(vec![value, handle_value(handle)].into()),
  };
  Ok(pair)
}

fn slot_fill(args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "slot_fill needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let idx = slot_index(handle, "slot_fill")?;
  let mut reg = slot_states()?;
  let state = reg
    .get_mut(idx)
    .and_then(|slot| slot.as_mut())
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("slot_fill: no such Slot {handle}")))?;
  state.payload = Some(args[1].clone());
  state.full = true;
  drop(reg);
  Ok(handle_value(handle))
}

fn slot_peek(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("slot_peek needs 1 arg".into()))?,
  )?;
  let idx = slot_index(handle, "slot_peek")?;
  let reg = slot_states()?;
  let state = reg
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("slot_peek: no such Slot {handle}")))?;
  if !state.full {
    return Err(CoreEvalError::NativeArgError(format!(
      "slot_peek: Slot {handle} is empty"
    )));
  }
  let value = state.payload.clone().ok_or_else(|| {
    CoreEvalError::NativeArgError(format!("slot_peek: Slot {handle} has no payload"))
  })?;
  drop(reg);
  let pair_ctor = require_ctor(natives.well_known.pair_pair, "Pair.pair")?;
  let pair = Value::Con {
    tag: pair_ctor.tag,
    args: std::sync::Arc::new(vec![value, handle_value(handle)].into()),
  };
  Ok(pair)
}

fn slot_free(args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("slot_free needs 1 arg".into()))?,
  )?;
  let idx = slot_index(handle, "slot_free")?;
  let mut reg = slot_states()?;
  let slot = reg
    .get_mut(idx)
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("slot_free: no such Slot {handle}")))?;
  *slot = None;
  drop(reg);
  Ok(unit_value())
}

// ── Slice (init/src/view.mo) ───────────────────────────────────────────
//
// The indexed contiguous view. Same registry-as-type-system discipline as
// `Cell`/`Slot`: the host does not enforce linearity, so an unknown or
// freed handle is a native error rather than a stale read. Split siblings
// share ONE backing `Arc<Vec<Value>>` with disjoint ranges -- the compiled
// backend's `SliceObj`-shares-`root` shape. A `set` goes through
// `Arc::make_mut`, so a write copies only if a sibling still holds the
// buffer; because the ranges are disjoint, that copy is never observable
// through the other handle.

struct SliceState {
  root: std::sync::Arc<Vec<Value>>,
  offset: usize,
  length: usize,
}

static SLICES: std::sync::LazyLock<std::sync::Mutex<Vec<Option<SliceState>>>> =
  std::sync::LazyLock::new(|| std::sync::Mutex::new(Vec::new()));

const SLICE_HANDLE_BASE: u64 = (1 << 40) + (1 << 38);

fn slices() -> Result<std::sync::MutexGuard<'static, Vec<Option<SliceState>>>, CoreEvalError> {
  SLICES
    .lock()
    .map_err(|_| CoreEvalError::NativeArgError("slice registry poisoned".into()))
}

fn slice_index(handle: u64, name: &str) -> Result<usize, CoreEvalError> {
  if handle < SLICE_HANDLE_BASE {
    return Err(CoreEvalError::NativeArgError(format!(
      "{name}: not a Slice handle {handle}"
    )));
  }
  usize::try_from(handle - SLICE_HANDLE_BASE)
    .map_err(|_| CoreEvalError::NativeArgError(format!("{name}: no such Slice {handle}")))
}

fn slice_handle(state: SliceState) -> Result<Value, CoreEvalError> {
  let mut reg = slices()?;
  reg.push(Some(state));
  let id = (reg.len() - 1) as u64;
  drop(reg);
  Ok(handle_value(SLICE_HANDLE_BASE + id))
}

/// The elements of a `List A`, in order.
fn list_elements(v: &Value, natives: &NativeTable) -> Result<Vec<Value>, CoreEvalError> {
  let cons = require_ctor(natives.well_known.list_cons, "List.cons")?;
  let mut out = Vec::new();
  let mut cur = v;
  loop {
    match cur {
      Value::Con { tag, args } if *tag == cons.tag => {
        let head = args
          .first()
          .cloned()
          .ok_or_else(|| CoreEvalError::NativeArgError("list: cons without a head".into()))?;
        out.push(head);
        cur = args
          .get(1)
          .ok_or_else(|| CoreEvalError::NativeArgError("list: cons without a tail".into()))?;
      }
      // Any other constructor is the empty list (`List.empty`).
      _ => return Ok(out),
    }
  }
}

fn make_result_err(natives: &NativeTable, payload: Value) -> Result<Value, CoreEvalError> {
  let err = require_ctor(natives.well_known.result_err, "Result.err")?;
  Ok(Value::Con {
    tag: err.tag,
    args: std::sync::Arc::new(vec![payload].into()),
  })
}

fn make_pair(natives: &NativeTable, first: Value, second: Value) -> Result<Value, CoreEvalError> {
  let pair = require_ctor(natives.well_known.pair_pair, "Pair.pair")?;
  Ok(Value::Con {
    tag: pair.tag,
    args: std::sync::Arc::new(vec![first, second].into()),
  })
}

/// `slice_of_list (xs : List A) (n : I64) : Result I64 (Slice n A)`.
/// A mismatched count is `Result.err (actual length)`.
fn slice_of_list(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "slice_of_list needs 2 args".into(),
    ));
  }
  let n = extract_int(&args[1])?;
  let elems = list_elements(&args[0], natives)?;
  let actual = elems.len() as i64;
  if n < 0 || actual != n {
    return make_result_err(natives, Value::Lit(IrLit::Num(actual, NumSuffix::I64)));
  }
  let handle = slice_handle(SliceState {
    root: std::sync::Arc::new(elems),
    offset: 0,
    length: n as usize,
  })?;
  make_result_ok(natives, handle)
}

/// `slice_length (s : Slice n A) : Pair I64 (Slice n A)`.
fn slice_length(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("slice_length needs 1 arg".into()))?,
  )?;
  let idx = slice_index(handle, "slice_length")?;
  let reg = slices()?;
  let state = reg.get(idx).and_then(|slot| slot.as_ref()).ok_or_else(|| {
    CoreEvalError::NativeArgError(format!("slice_length: no such Slice {handle}"))
  })?;
  let len = state.length as i64;
  drop(reg);
  make_pair(
    natives,
    Value::Lit(IrLit::Num(len, NumSuffix::I64)),
    handle_value(handle),
  )
}

/// `slice_get (s : Slice n A) (i : I64) : Result (Slice n A) (Pair A (Slice n A))`.
fn slice_get(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "slice_get needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let i = extract_int(&args[1])?;
  let idx = slice_index(handle, "slice_get")?;
  let reg = slices()?;
  let state = reg
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("slice_get: no such Slice {handle}")))?;
  if i < 0 || i as usize >= state.length {
    drop(reg);
    return make_result_err(natives, handle_value(handle));
  }
  let elem = state.root[state.offset + i as usize].clone();
  drop(reg);
  let pair = make_pair(natives, elem, handle_value(handle))?;
  make_result_ok(natives, pair)
}

/// `slice_set (s : Slice n A) (i : I64) (a : A) : Result (Slice n A) (Slice n A)`.
fn slice_set(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "slice_set needs 3 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let i = extract_int(&args[1])?;
  let idx = slice_index(handle, "slice_set")?;
  let mut reg = slices()?;
  let state = reg
    .get_mut(idx)
    .and_then(|slot| slot.as_mut())
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("slice_set: no such Slice {handle}")))?;
  if i < 0 || i as usize >= state.length {
    drop(reg);
    return make_result_err(natives, handle_value(handle));
  }
  std::sync::Arc::make_mut(&mut state.root)[state.offset + i as usize] = args[2].clone();
  drop(reg);
  make_result_ok(natives, handle_value(handle))
}

/// `slice_split (s : Slice n A) (k : Nat) (ix : I64) : Result ...`.
/// The consumed handle is cleared and two fresh handles are registered
/// over the same backing store.
fn slice_split(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "slice_split needs 3 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let k = extract_int(&args[2])?;
  let idx = slice_index(handle, "slice_split")?;
  let (root, offset, length) = {
    let reg = slices()?;
    let state = reg.get(idx).and_then(|slot| slot.as_ref()).ok_or_else(|| {
      CoreEvalError::NativeArgError(format!("slice_split: no such Slice {handle}"))
    })?;
    (state.root.clone(), state.offset, state.length)
  };
  if k < 0 || k as usize > length {
    return make_result_err(natives, handle_value(handle));
  }
  let left = SliceState {
    root: root.clone(),
    offset,
    length: k as usize,
  };
  let right = SliceState {
    root,
    offset: offset + k as usize,
    length: length - k as usize,
  };
  let first = slice_handle(left)?;
  let second = slice_handle(right)?;
  // The split handle is consumed: nothing may reach it again.
  {
    let mut reg = slices()?;
    reg[idx] = None;
  }
  let pair = make_pair(natives, first, second)?;
  make_result_ok(natives, pair)
}

fn slice_free(args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let handle = extract_handle_id(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("slice_free needs 1 arg".into()))?,
  )?;
  let idx = slice_index(handle, "slice_free")?;
  let mut reg = slices()?;
  let slot = reg
    .get_mut(idx)
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("slice_free: no such Slice {handle}")))?;
  *slot = None;
  drop(reg);
  Ok(unit_value())
}

/// `slice_get_in_bounds (s : Slice n A) (i : I64) : Pair A (Slice n A)`.
/// The static index proof was discharged at the call site, so there is no
/// `Result` to return -- but a violated invariant is still an ERROR (the
/// host never reads out of bounds): it would mean the checker's proof was
/// wrong, and the compiled backend traps for the same case.
fn slice_get_in_bounds(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "slice_get_in_bounds needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let i = extract_int(&args[1])?;
  let idx = slice_index(handle, "slice_get_in_bounds")?;
  let reg = slices()?;
  let state = reg.get(idx).and_then(|slot| slot.as_ref()).ok_or_else(|| {
    CoreEvalError::NativeArgError(format!("slice_get_in_bounds: no such Slice {handle}"))
  })?;
  if i < 0 || i as usize >= state.length {
    return Err(CoreEvalError::NativeArgError(format!(
      "slice_get_in_bounds: index {i} is out of bounds for length {} -- the `Fits` proof was wrong",
      state.length
    )));
  }
  let elem = state.root[state.offset + i as usize].clone();
  drop(reg);
  make_pair(natives, elem, handle_value(handle))
}

/// `slice_set_in_bounds (s : Slice n A) (i : I64) (a : A) : Slice n A`.
fn slice_set_in_bounds(args: &[Value], _natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 3 {
    return Err(CoreEvalError::NativeArgError(
      "slice_set_in_bounds needs 3 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let i = extract_int(&args[1])?;
  let idx = slice_index(handle, "slice_set_in_bounds")?;
  let mut reg = slices()?;
  let state = reg
    .get_mut(idx)
    .and_then(|slot| slot.as_mut())
    .ok_or_else(|| {
      CoreEvalError::NativeArgError(format!("slice_set_in_bounds: no such Slice {handle}"))
    })?;
  if i < 0 || i as usize >= state.length {
    return Err(CoreEvalError::NativeArgError(format!(
      "slice_set_in_bounds: index {i} is out of bounds for length {} -- the `Fits` proof was wrong",
      state.length
    )));
  }
  std::sync::Arc::make_mut(&mut state.root)[state.offset + i as usize] = args[2].clone();
  drop(reg);
  Ok(handle_value(handle))
}

/// `slice_split_in_bounds (s : Slice n A) (ix : I64) : Pair (Slice k A) (Slice (n-k) A)`.
/// Two fresh handles over the same backing store; the consumed handle is
/// cleared, exactly like `slice_split`, with no error path.
fn slice_split_in_bounds(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "slice_split_in_bounds needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let k = extract_int(&args[1])?;
  let idx = slice_index(handle, "slice_split_in_bounds")?;
  let (root, offset, length) = {
    let reg = slices()?;
    let state = reg.get(idx).and_then(|slot| slot.as_ref()).ok_or_else(|| {
      CoreEvalError::NativeArgError(format!("slice_split_in_bounds: no such Slice {handle}"))
    })?;
    (state.root.clone(), state.offset, state.length)
  };
  if k < 0 || k as usize > length {
    return Err(CoreEvalError::NativeArgError(format!(
      "slice_split_in_bounds: split point {k} is out of range for length {length} -- the `Fits` proof was wrong"
    )));
  }
  let left = SliceState {
    root: root.clone(),
    offset,
    length: k as usize,
  };
  let right = SliceState {
    root,
    offset: offset + k as usize,
    length: length - k as usize,
  };
  let first = slice_handle(left)?;
  let second = slice_handle(right)?;
  {
    let mut reg = slices()?;
    reg[idx] = None;
  }
  make_pair(natives, first, second)
}

/// `Ref.update (r : Ref A) (f : A -> A) : IO A` — evaluator-backed because
/// applying `f` needs `globals`/`cache`. Mirrors `await_fiber`'s split.
pub fn view_update(
  args: &[Value],
  globals: &crate::core_value::GlobalTable,
  natives: &NativeTable,
  cache: &mut crate::core_value::GlobalCache,
) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "view_update needs 2 args".into(),
    ));
  }
  let handle = extract_handle_id(&args[0])?;
  let idx = ref_slot(handle, "view_update")?;
  let f = args[1].clone();
  let current = ref_registry()?
    .get(idx)
    .and_then(|slot| slot.as_ref())
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("view_update: no such ref {handle}")))?;
  let next = crate::core_eval::apply(f, current, globals, natives, cache)?;
  let mut reg = ref_registry()?;
  if let Some(slot) = reg.get_mut(idx) {
    *slot = Some(next.clone());
  }
  drop(reg);
  raw_io_wrap(natives, next)
}

/// What a stream handle names, without holding the registry lock across
/// the I/O: a `File` is `try_clone`d (a dup sharing the file offset).
/// `ChildIn`/`ChildOut`/`ChildErr` carry the 1-based `Child` handle;
/// the child's `BufReader`/`ChildStdin` is taken out of `PROC_CHILDREN`
/// for the call (never held across the blocking I/O) and put back.
enum FdTarget {
  Stdin,
  Stdout,
  Stderr,
  File(std::fs::File),
  ChildIn(usize),
  ChildOut(usize),
  ChildErr(usize),
}

/// A child-process stream view is a NEGATIVE tagged handle, not an
/// `FD_STREAMS` slot: `proc_stream_fd` derives one per call, and a
/// slot would leak because a view can never be closed (`stream_close`
/// on a compiled view would close the child's pipe). The offset of 2
/// keeps `-1` free for "invalid or dead", which is what
/// `monad_proc_stream_fd` returns.
const CHILD_VIEW_OFFSET: i64 = 2;

fn child_view_handle(child: i64, which: i64) -> i64 {
  -(CHILD_VIEW_OFFSET + (child - 1) * 4 + which)
}

/// Decode `child_view_handle`; `None` for anything that is not a view
/// (including `-1` and a `which` outside 0..=2).
fn child_view_of(handle: i64) -> Option<(usize, i64)> {
  let v = handle.checked_neg()?.checked_sub(CHILD_VIEW_OFFSET)?;
  if v < 0 {
    return None;
  }
  let which = v % 4;
  if which > 2 {
    return None;
  }
  Some(((v / 4 + 1) as usize, which))
}

/// The error a dead/closed child stream reports. `EBADF` rather than
/// `InvalidInput` so both backends agree on kind `other` and on
/// `"Bad file descriptor (os error 9)"`.
fn ebadf() -> std::io::Error {
  std::io::Error::from_raw_os_error(libc::EBADF)
}

fn fd_target(handle: i64, name: &str) -> Result<std::io::Result<FdTarget>, CoreEvalError> {
  if handle < 0 {
    return Ok(match child_view_of(handle) {
      Some((child, 0)) => Ok(FdTarget::ChildIn(child)),
      Some((child, 1)) => Ok(FdTarget::ChildOut(child)),
      Some((child, _)) => Ok(FdTarget::ChildErr(child)),
      None => Err(ebadf()),
    });
  }
  let reg = fd_streams()?;
  let entry = usize::try_from(handle)
    .ok()
    .and_then(|i| reg.get(i))
    .and_then(|e| e.as_ref());
  Ok(match entry.map(|e| &e.kind) {
    Some(FdKind::Stdin) => Ok(FdTarget::Stdin),
    Some(FdKind::Stdout) => Ok(FdTarget::Stdout),
    Some(FdKind::Stderr) => Ok(FdTarget::Stderr),
    Some(FdKind::File(f)) => f.try_clone().map(FdTarget::File),
    None => Err(std::io::Error::new(
      std::io::ErrorKind::InvalidInput,
      format!("{name}: no such stream {handle}"),
    )),
  })
}

/// `std::io::ErrorKind` -> `StreamErrorKind`'s declaration index
/// (std/src/stream.mo; runtime.c's `stream_error_kind_of_errno` is the
/// compiled twin). Code 8, `host_unresolved`, is compiled-only (there
/// is no TCP here).
fn stream_error_code(e: &std::io::Error) -> i64 {
  use std::io::ErrorKind as K;
  match e.kind() {
    K::NotFound => 0,
    K::PermissionDenied => 1,
    K::ConnectionRefused => 2,
    K::ConnectionReset => 3,
    K::BrokenPipe => 4,
    K::InvalidInput => 5,
    K::TimedOut => 6,
    K::AddrInUse => 7,
    _ => 9,
  }
}

/// `Result.err (Pair.pair <code> "<op>: <error>")`.
fn make_stream_err(
  natives: &NativeTable,
  op: &str,
  e: &std::io::Error,
) -> Result<Value, CoreEvalError> {
  let pair = require_ctor(natives.well_known.pair_pair, "Pair.pair")?;
  let err = require_ctor(natives.well_known.result_err, "Result.err")?;
  let payload = Value::Con {
    tag: pair.tag,
    args: std::sync::Arc::new(
      vec![
        Value::Lit(IrLit::Num(stream_error_code(e), NumSuffix::I64)),
        Value::Lit(IrLit::Str(format!("{op}: {e}").into())),
      ]
      .into(),
    ),
  };
  Ok(Value::Con {
    tag: err.tag,
    args: std::sync::Arc::new(vec![payload].into()),
  })
}

fn stream_args<'a>(args: &'a [Value], n: usize, name: &str) -> Result<&'a [Value], CoreEvalError> {
  if args.len() < n {
    return Err(CoreEvalError::NativeArgError(format!(
      "{name} needs {n} arg(s)"
    )));
  }
  Ok(args)
}

/// `stream_open : String -> I64 -> RawIO (Result (Pair I64 String)
/// FdStream)` -- mode 0 reads, mode 1 creates-or-truncates, mode 2
/// creates-or-appends (both 0644).
fn stream_open(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let args = stream_args(args, 2, "stream_open")?;
  let path = extract_string(&args[0])?;
  let mode = extract_int(&args[1])?;
  let opened = match mode {
    0 => std::fs::File::open(path),
    1 => {
      use std::os::unix::fs::OpenOptionsExt;
      std::fs::OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o644)
        .open(path)
    }
    2 => {
      use std::os::unix::fs::OpenOptionsExt;
      std::fs::OpenOptions::new()
        .append(true)
        .create(true)
        .mode(0o644)
        .open(path)
    }
    _ => Err(std::io::Error::new(
      std::io::ErrorKind::InvalidInput,
      "unknown mode",
    )),
  };
  let result = match opened {
    Err(e) => make_stream_err(natives, "stream_open", &e)?,
    Ok(f) => {
      let slot = fd_stream_slot(FdEntry::new(FdKind::File(f)))?;
      make_result_ok(natives, Value::Lit(IrLit::Num(slot, NumSuffix::I64)))?
    }
  };
  raw_io_wrap(natives, result)
}

/// One read of at most `max_bytes` from a `stdin`/`File`/child target;
/// stdin hands over any `STDIN_CARRY` bytes first, since a previous
/// `read_stdin_exact` already took them off fd 0. A child's stdout or
/// stderr is read through the child's `BufReader`, so a byte-at-a-time
/// line reader costs no syscall per byte.
fn stream_read_target(target: FdTarget, max: usize) -> std::io::Result<Vec<u8>> {
  use std::io::Read;
  let mut buf = vec![0u8; max];
  let n = match target {
    FdTarget::Stdin => {
      let mut carry = match STDIN_CARRY.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
      };
      if carry.is_empty() {
        drop(carry);
        read_fd_raw(libc::STDIN_FILENO, &mut buf)?
      } else {
        let take = carry.len().min(max);
        buf[..take].copy_from_slice(&carry[..take]);
        carry.drain(..take);
        take
      }
    }
    FdTarget::File(mut f) => loop {
      match f.read(&mut buf) {
        Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
        other => break other?,
      }
    },
    FdTarget::ChildOut(child) => child_stream_read(child, false, &mut buf)?,
    FdTarget::ChildErr(child) => child_stream_read(child, true, &mut buf)?,
    FdTarget::Stdout | FdTarget::Stderr | FdTarget::ChildIn(_) => return Err(ebadf()),
  };
  buf.truncate(n);
  Ok(buf)
}

/// Take a child's reader out of `PROC_CHILDREN`, run `f` with the
/// registry lock RELEASED (a blocking pipe read must not hold it), then
/// put the reader back whether `f` succeeded or failed -- a failed read
/// is not a dead stream. `child` is the 1-based `Child` handle. A
/// missing child or an already-taken stream is `EBADF`: the view names
/// a pipe `proc_wait` closed.
fn with_child_reader<T: std::io::Read, R>(
  child: usize,
  take: impl Fn(&mut ProcChild) -> Option<std::io::BufReader<T>>,
  put: impl Fn(&mut ProcChild, Option<std::io::BufReader<T>>),
  f: impl FnOnce(&mut std::io::BufReader<T>) -> std::io::Result<R>,
) -> std::io::Result<R> {
  let slot = child.checked_sub(1).ok_or_else(ebadf)?;
  let mut reg = proc_registry().map_err(|e| std::io::Error::other(e.to_string()))?;
  let mut taken = match reg.get_mut(slot) {
    Some(Some(pc)) => take(pc),
    _ => return Err(ebadf()),
  };
  drop(reg);
  let result = match &mut taken {
    None => Err(ebadf()),
    Some(reader) => f(reader),
  };
  if taken.is_some() {
    let mut reg = proc_registry().map_err(|e| std::io::Error::other(e.to_string()))?;
    if let Some(pc) = reg.get_mut(slot).and_then(|o| o.as_mut()) {
      put(pc, taken);
    }
  }
  result
}

fn read_retrying<R: std::io::Read>(r: &mut R, buf: &mut [u8]) -> std::io::Result<usize> {
  loop {
    match r.read(buf) {
      Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
      other => return other,
    }
  }
}

/// One read of at most `buf.len()` bytes from the child's stdout
/// (`stderr` false) or stderr.
fn child_stream_read(child: usize, stderr: bool, buf: &mut [u8]) -> std::io::Result<usize> {
  if stderr {
    with_child_reader(
      child,
      |pc| pc.err.take(),
      |pc, r| pc.err = r,
      |r| read_retrying(r, buf),
    )
  } else {
    with_child_reader(
      child,
      |pc| pc.out.take(),
      |pc, r| pc.out = r,
      |r| read_retrying(r, buf),
    )
  }
}

/// ALL of `bytes` into the child's stdin, then flush. Same take/put-back
/// discipline as `with_child_reader`: a blocked write must not hold the
/// registry lock.
fn child_stream_write(child: usize, bytes: &[u8]) -> std::io::Result<()> {
  use std::io::Write;
  let slot = child.checked_sub(1).ok_or_else(ebadf)?;
  let mut reg = proc_registry().map_err(|e| std::io::Error::other(e.to_string()))?;
  let mut taken = match reg.get_mut(slot) {
    Some(Some(pc)) => pc.stdin.take(),
    _ => return Err(ebadf()),
  };
  drop(reg);
  let result = match &mut taken {
    None => Err(ebadf()),
    Some(stdin) => stdin.write_all(bytes).and_then(|()| stdin.flush()),
  };
  if taken.is_some() {
    let mut reg = proc_registry().map_err(|e| std::io::Error::other(e.to_string()))?;
    if let Some(pc) = reg.get_mut(slot).and_then(|o| o.as_mut()) {
      pc.stdin = taken;
    }
  }
  result
}

// ─── Line reading ───────────────────────────────────────────────────────
//
// Chunked (4 KiB) with a per-stream carry for the bytes after the
// newline. The per-byte Monad loop this replaced consumed one stack frame
// per byte, which overflowed both the interpreter (lines of a few KiB) and
// compiled binaries (a few hundred KiB) -- far below the one-mebibyte
// bound the shell tool relies on. `stream_read` drains the carry, so a
// later read of the same stream sees those bytes first.

/// How many bytes one chunked line read asks for.
const LINE_CHUNK: usize = 4096;

/// Whether `content` bytes fit the bound (`max_len <= 0` = unbounded).
fn line_bound_ok(max_len: i64, content: usize) -> bool {
  max_len <= 0 || (content as i64) <= max_len
}

fn line_bound_err(max_len: i64) -> std::io::Error {
  std::io::Error::new(
    std::io::ErrorKind::InvalidInput,
    format!("line longer than {max_len} bytes"),
  )
}

fn line_utf8(bytes: Vec<u8>) -> std::io::Result<String> {
  String::from_utf8(bytes).map_err(|_| {
    std::io::Error::new(
      std::io::ErrorKind::InvalidData,
      "stream did not contain valid UTF-8",
    )
  })
}

/// Drain up to `max` carried bytes from a registry-backed stream. stdin's
/// carry lives in `STDIN_CARRY`, which `stream_read_target` already drains.
fn stream_carry_read(handle: i64, max: usize) -> Result<Option<Vec<u8>>, CoreEvalError> {
  let mut reg = fd_streams()?;
  let entry = usize::try_from(handle)
    .ok()
    .and_then(|i| reg.get_mut(i))
    .and_then(|e| e.as_mut());
  Ok(match entry {
    Some(e) if !e.carry.is_empty() => {
      let take = e.carry.len().min(max);
      Some(e.carry.drain(..take).collect())
    }
    _ => None,
  })
}

/// The shared chunk loop: `fill` appends at most one chunk to `acc` and
/// returns how many bytes it added (0 = end of stream). Returns the line
/// (without its newline) and the bytes after it, which the caller stores
/// as the stream's carry.
fn read_line_loop(
  max_len: i64,
  discard: bool,
  mut acc: Vec<u8>,
  mut fill: impl FnMut(&mut Vec<u8>) -> std::io::Result<usize>,
) -> std::io::Result<(Option<Vec<u8>>, Vec<u8>)> {
  let mut scanned = 0;
  loop {
    if let Some(off) = acc[scanned..].iter().position(|&b| b == b'\n') {
      let i = scanned + off;
      if !line_bound_ok(max_len, i) {
        return Err(line_bound_err(max_len));
      }
      let rest = acc.split_off(i + 1);
      acc.truncate(i);
      return Ok((Some(acc), rest));
    }
    scanned = acc.len();
    if !line_bound_ok(max_len, acc.len()) {
      return Err(line_bound_err(max_len));
    }
    if fill(&mut acc)? == 0 {
      let line = if discard || acc.is_empty() {
        None
      } else {
        Some(acc)
      };
      return Ok((line, Vec::new()));
    }
  }
}

/// One line from stdin, ONE BYTE AT A TIME. That is not an oversight:
/// `motes/tui/src/input.mo` reads a byte and then `poll(2)`s raw fd 0 to
/// ask whether the rest of an escape sequence is pending, so a chunked
/// stdin read would move those bytes into userspace where poll cannot see
/// them (the Phase 3 stdin test pins it). The loop is native, so its depth
/// is constant -- the per-byte Monad recursion it replaced was the stack
/// problem, not the byte count.
///
/// Holds `STDIN_CARRY` across the reads, as `read_stdin_exact` does: stdin
/// is process-wide state. A carry left by `read_stdin_exact` (an
/// incomplete character) is this line's first bytes.
fn stdin_read_line(max_len: i64, discard: bool) -> std::io::Result<Option<String>> {
  let mut carry = match STDIN_CARRY.lock() {
    Ok(guard) => guard,
    Err(poisoned) => poisoned.into_inner(),
  };
  let mut acc = std::mem::take(&mut *carry);
  loop {
    if let Some(i) = acc.iter().position(|&b| b == b'\n') {
      if !line_bound_ok(max_len, i) {
        return Err(line_bound_err(max_len));
      }
      let rest = acc.split_off(i + 1);
      acc.truncate(i);
      *carry = rest;
      drop(carry);
      return line_utf8(acc).map(Some);
    }
    if !line_bound_ok(max_len, acc.len()) {
      return Err(line_bound_err(max_len));
    }
    let mut byte = [0u8; 1];
    match read_fd_raw(libc::STDIN_FILENO, &mut byte)? {
      0 => {
        let line = if discard || acc.is_empty() {
          None
        } else {
          Some(line_utf8(acc)?)
        };
        drop(carry);
        return Ok(line);
      }
      _ => acc.push(byte[0]),
    }
  }
}

/// One line from a `File` stream. The descriptor is `try_clone`d so the
/// line read does not hold the registry lock; the clone shares the file
/// offset with the entry's `File`.
fn file_read_line(
  handle: i64,
  max_len: i64,
  discard: bool,
) -> Result<std::io::Result<Option<String>>, CoreEvalError> {
  let slot = match usize::try_from(handle) {
    Ok(slot) => slot,
    Err(_) => return Ok(Err(ebadf())),
  };
  let (cloned, acc) = {
    let mut reg = fd_streams()?;
    match reg.get_mut(slot).and_then(|e| e.as_mut()) {
      Some(entry) => match &entry.kind {
        FdKind::File(f) => (f.try_clone(), std::mem::take(&mut entry.carry)),
        _ => return Ok(Err(ebadf())),
      },
      None => return Ok(Err(ebadf())),
    }
  };
  let mut file = match cloned {
    Ok(f) => f,
    Err(e) => return Ok(Err(e)),
  };
  let outcome = read_line_loop(max_len, discard, acc, |acc| {
    let mut chunk = vec![0u8; LINE_CHUNK];
    let n = read_retrying(&mut file, &mut chunk)?;
    acc.extend_from_slice(&chunk[..n]);
    Ok(n)
  });
  if let Ok((_, rest)) = &outcome {
    if !rest.is_empty() {
      if let Ok(mut reg) = fd_streams() {
        if let Some(entry) = reg.get_mut(slot).and_then(|e| e.as_mut()) {
          entry.carry = rest.clone();
        }
      }
    }
  }
  Ok(outcome.and_then(|(line, _)| line.map(line_utf8).transpose()))
}

/// The child-view half: `BufReader::fill_buf`/`consume` finds the newline
/// and leaves everything after it in the buffer, so no carry is needed.
fn child_line_in<R: std::io::BufRead>(
  r: &mut R,
  max_len: i64,
  discard: bool,
) -> std::io::Result<Option<String>> {
  let mut acc: Vec<u8> = Vec::new();
  loop {
    let available = r.fill_buf()?;
    if available.is_empty() {
      return Ok(if discard || acc.is_empty() {
        None
      } else {
        Some(line_utf8(acc)?)
      });
    }
    match available.iter().position(|&b| b == b'\n') {
      Some(i) => {
        if !line_bound_ok(max_len, acc.len() + i) {
          return Err(line_bound_err(max_len));
        }
        acc.extend_from_slice(&available[..i]);
        r.consume(i + 1);
        return Ok(Some(line_utf8(acc)?));
      }
      None => {
        if !line_bound_ok(max_len, acc.len() + available.len()) {
          return Err(line_bound_err(max_len));
        }
        let n = available.len();
        acc.extend_from_slice(available);
        r.consume(n);
      }
    }
  }
}

fn child_read_line(
  child: usize,
  stderr: bool,
  max_len: i64,
  discard: bool,
) -> std::io::Result<Option<String>> {
  if stderr {
    with_child_reader(
      child,
      |pc| pc.err.take(),
      |pc, r| pc.err = r,
      |r| child_line_in(r, max_len, discard),
    )
  } else {
    with_child_reader(
      child,
      |pc| pc.out.take(),
      |pc, r| pc.out = r,
      |r| child_line_in(r, max_len, discard),
    )
  }
}

/// `stream_read_line : FdStream -> I64 -> I64 -> RawIO (Result (Pair I64
/// String) (Option String))` -- one line, without its newline, or
/// `Option.none` at end of stream (and for a discarded partial line).
/// `max_len <= 0` is unbounded; longer content is `invalid_input`, the
/// bound the shell tool's flood test pins.
fn stream_read_line(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let args = stream_args(args, 3, "stream_read_line")?;
  let handle = extract_int(&args[0])?;
  let max_len = extract_int(&args[1])?;
  let discard = extract_int(&args[2])? != 0;
  let outcome: std::io::Result<Option<String>> = if handle < 0 {
    match child_view_of(handle) {
      Some((child, 1)) => child_read_line(child, false, max_len, discard),
      Some((child, 2)) => child_read_line(child, true, max_len, discard),
      _ => Err(ebadf()),
    }
  } else if handle == 0 {
    stdin_read_line(max_len, discard)
  } else if handle > 2 {
    file_read_line(handle, max_len, discard)?
  } else {
    Err(ebadf())
  };
  let value = match outcome {
    Err(e) => make_stream_err(natives, "stream_read_line", &e)?,
    Ok(None) => make_result_ok(natives, make_option(natives, None)?)?,
    Ok(Some(line)) => make_result_ok(
      natives,
      make_option(natives, Some(Value::Lit(IrLit::Str(line.into()))))?,
    )?,
  };
  raw_io_wrap(natives, value)
}

/// `stream_read : FdStream -> I64 -> RawIO (Result (Pair I64 String)
/// ByteBuf)` -- ONE read of at most `max_bytes` into one fresh buffer
/// sized to what arrived; an empty buffer is end of stream.
fn stream_read(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let args = stream_args(args, 2, "stream_read")?;
  let handle = extract_int(&args[0])?;
  let max = extract_int(&args[1])?.max(0) as usize;
  let read = if max == 0 {
    Ok(Vec::new())
  } else {
    match stream_carry_read(handle, max)? {
      // A chunked line read left bytes after its newline: serve those
      // first, exactly as if they were still in the descriptor.
      Some(bytes) => Ok(bytes),
      None => fd_target(handle, "stream_read")?.and_then(|t| stream_read_target(t, max)),
    }
  };
  let result = match read {
    Err(e) => make_stream_err(natives, "stream_read", &e)?,
    Ok(bytes) => {
      let id = crate::runtime::global::register(bytes);
      make_result_ok(natives, handle_value(id))?
    }
  };
  raw_io_wrap(natives, result)
}

/// `stream_seek : FdStream -> I64 -> I64 -> RawIO (Result (Pair I64
/// String) I64)` -- `lseek(2)`; the ok payload is the new offset. Only a
/// file seeks (its clone shares the descriptor's offset). A line read's
/// carried bytes belong to the old position, so they go.
fn stream_seek(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::io::{Seek, SeekFrom};
  let args = stream_args(args, 3, "stream_seek")?;
  let handle = extract_int(&args[0])?;
  let offset = extract_int(&args[1])?;
  let whence = extract_int(&args[2])?;
  let invalid = || std::io::Error::from_raw_os_error(libc::EINVAL);
  let to = match whence {
    0 if offset >= 0 => Ok(SeekFrom::Start(offset as u64)),
    0 => Err(invalid()),
    1 => Ok(SeekFrom::Current(offset)),
    2 => Ok(SeekFrom::End(offset)),
    _ => Err(invalid()),
  };
  let target = fd_target(handle, "stream_seek")?;
  let moved = to.and_then(|to| {
    target.and_then(|t| match t {
      FdTarget::File(mut f) => f.seek(to),
      _ => Err(std::io::Error::from_raw_os_error(libc::ESPIPE)),
    })
  });
  let result = match moved {
    Err(e) => make_stream_err(natives, "stream_seek", &e)?,
    Ok(at) => {
      stream_carry_drop(handle)?;
      make_result_ok(natives, Value::Lit(IrLit::Num(at as i64, NumSuffix::I64)))?
    }
  };
  raw_io_wrap(natives, result)
}

/// Forget a registry-backed stream's carried bytes (after a seek).
fn stream_carry_drop(handle: i64) -> Result<(), CoreEvalError> {
  let mut reg = fd_streams()?;
  if let Some(e) = usize::try_from(handle)
    .ok()
    .and_then(|i| reg.get_mut(i))
    .and_then(|e| e.as_mut())
  {
    e.carry.clear();
  }
  Ok(())
}

/// `stream_write : FdStream -> ByteBuf -> RawIO (Result (Pair I64
/// String) I64)` -- ALL of the buffer; the ok payload is its length.
fn stream_write(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::io::Write;
  let args = stream_args(args, 2, "stream_write")?;
  let handle = extract_int(&args[0])?;
  let id = extract_handle_id(&args[1])?;
  let bytes = buf_bytes(id, "stream_write")?;
  let written = fd_target(handle, "stream_write")?.and_then(|t| match t {
    FdTarget::Stdout => std::io::stdout()
      .write_all(&bytes)
      .inspect_err(die_on_stdio_epipe),
    FdTarget::Stderr => {
      let mut err = std::io::stderr();
      err
        .write_all(&bytes)
        .and_then(|()| err.flush())
        .inspect_err(die_on_stdio_epipe)
    }
    FdTarget::File(mut f) => f.write_all(&bytes),
    FdTarget::ChildIn(child) => child_stream_write(child, &bytes),
    FdTarget::Stdin | FdTarget::ChildOut(_) | FdTarget::ChildErr(_) => Err(ebadf()),
  });
  let result = match written {
    Err(e) => make_stream_err(natives, "stream_write", &e)?,
    Ok(()) => make_result_ok(
      natives,
      Value::Lit(IrLit::Num(bytes.len() as i64, NumSuffix::I64)),
    )?,
  };
  raw_io_wrap(natives, result)
}

/// `stream_close : FdStream -> RawIO Unit` -- never fails; the stdio
/// slots stay open (closing them would let the process lose its stdio).
/// A child view (negative handle) is a no-op here, but COMPILED it is a
/// real descriptor and closing it would close the child's pipe: the
/// `Proc.*` wrappers never close a view, and `proc_stream_fd` keeps it
/// out of reach (see `child_view_handle`).
fn stream_close(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let args = stream_args(args, 1, "stream_close")?;
  let handle = extract_int(&args[0])?;
  if handle > 2 {
    let mut reg = fd_streams()?;
    if let Some(slot) = reg.get_mut(handle as usize) {
      *slot = None;
    }
  }
  raw_io_wrap(natives, unit_value())
}

/// `stream_fd : FdStream -> RawIO I32` -- the OS descriptor behind the
/// handle (-1 for a closed one).
fn stream_fd(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::os::fd::AsRawFd;
  let args = stream_args(args, 1, "stream_fd")?;
  let handle = extract_int(&args[0])?;
  let fd = match child_view_of(handle) {
    Some((child, which)) => {
      let reg = proc_registry()?;
      let child = reg.get(child.saturating_sub(1)).and_then(|o| o.as_ref());
      match (child, which) {
        (Some(pc), 0) => pc.stdin.as_ref().map(|s| s.as_raw_fd() as i64),
        (Some(pc), 1) => pc.out.as_ref().map(|r| r.get_ref().as_raw_fd() as i64),
        (Some(pc), _) => pc.err.as_ref().map(|r| r.get_ref().as_raw_fd() as i64),
        (None, _) => None,
      }
      .unwrap_or(-1)
    }
    None if handle < 0 => -1,
    None => {
      let reg = fd_streams()?;
      match usize::try_from(handle)
        .ok()
        .and_then(|i| reg.get(i))
        .and_then(|e| e.as_ref())
        .map(|e| &e.kind)
      {
        Some(FdKind::Stdin) => 0,
        Some(FdKind::Stdout) => 1,
        Some(FdKind::Stderr) => 2,
        Some(FdKind::File(f)) => f.as_raw_fd() as i64,
        None => -1,
      }
    }
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(fd, NumSuffix::I32)))
}

/// `std_fd : I64 -> FdStream` -- pure: the preassigned stdio slot.
fn std_fd(args: &[Value]) -> Result<Value, CoreEvalError> {
  let which = extract_int(&stream_args(args, 1, "std_fd")?[0])?;
  Ok(Value::Lit(IrLit::Num(which, NumSuffix::I64)))
}

// ── inotify (`std/watch.mo`) ─────────────────────────────────────────────
//
// A watch is an `FD_STREAMS` slot over the kernel queue, exactly like an
// open file, so `stream_read`/`stream_close` already work on it and only
// the four syscalls below are new. `inotify_read` is poll+read in ONE call:
// a timeout is an EMPTY buffer, which is what `Watch.next` reports as "no
// events", and it avoids depending on `stream_poll`, which this host does
// not implement.
//
// Linux only, like `platform_posix.c`'s half. On any other target the three
// syscalls report ENOSYS so an interpreted run matches the compiled stubs
// rather than failing to build.

#[cfg(target_os = "linux")]
fn inotify_init1_raw(flags: i64) -> std::io::Result<i64> {
  let fd = unsafe { libc::inotify_init1(flags as libc::c_int) };
  if fd < 0 {
    Err(std::io::Error::last_os_error())
  } else {
    Ok(fd as i64)
  }
}

#[cfg(not(target_os = "linux"))]
fn inotify_init1_raw(_flags: i64) -> std::io::Result<i64> {
  Err(std::io::Error::from_raw_os_error(libc::ENOSYS))
}

#[cfg(target_os = "linux")]
fn inotify_add_watch_raw(fd: std::os::fd::RawFd, path: &str, mask: i64) -> std::io::Result<i64> {
  let c =
    std::ffi::CString::new(path).map_err(|_| std::io::Error::from_raw_os_error(libc::EINVAL))?;
  let wd = unsafe { libc::inotify_add_watch(fd, c.as_ptr(), mask as u32) };
  if wd < 0 {
    Err(std::io::Error::last_os_error())
  } else {
    Ok(wd as i64)
  }
}

#[cfg(not(target_os = "linux"))]
fn inotify_add_watch_raw(_fd: std::os::fd::RawFd, _path: &str, _mask: i64) -> std::io::Result<i64> {
  Err(std::io::Error::from_raw_os_error(libc::ENOSYS))
}

#[cfg(target_os = "linux")]
fn inotify_rm_watch_raw(fd: std::os::fd::RawFd, watch: i64) -> std::io::Result<()> {
  let rc = unsafe { libc::inotify_rm_watch(fd, watch as libc::c_int) };
  if rc != 0 {
    Err(std::io::Error::last_os_error())
  } else {
    Ok(())
  }
}

#[cfg(not(target_os = "linux"))]
fn inotify_rm_watch_raw(_fd: std::os::fd::RawFd, _watch: i64) -> std::io::Result<()> {
  Err(std::io::Error::from_raw_os_error(libc::ENOSYS))
}

/// `inotify_init : I64 -> RawIO (Result (Pair I64 String) FdStream)`.
fn inotify_init(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::os::fd::FromRawFd;
  let args = stream_args(args, 1, "inotify_init")?;
  let flags = extract_int(&args[0])?;
  let result = match inotify_init1_raw(flags) {
    Err(e) => make_stream_err(natives, "inotify_init", &e)?,
    Ok(fd) => {
      let file = unsafe { std::fs::File::from_raw_fd(fd as std::os::fd::RawFd) };
      let slot = fd_stream_slot(FdEntry::new(FdKind::File(file)))?;
      make_result_ok(natives, Value::Lit(IrLit::Num(slot, NumSuffix::I64)))?
    }
  };
  raw_io_wrap(natives, result)
}

/// `inotify_add_watch : FdStream -> String -> I64 -> RawIO (Result (Pair
/// I64 String) I64)` -- one directory; the watch descriptor out.
fn inotify_add_watch(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::os::fd::AsRawFd;
  let args = stream_args(args, 3, "inotify_add_watch")?;
  let handle = extract_int(&args[0])?;
  let path = extract_string(&args[1])?;
  let mask = extract_int(&args[2])?;
  let result = match fd_target(handle, "inotify_add_watch")? {
    Ok(FdTarget::File(file)) => match inotify_add_watch_raw(file.as_raw_fd(), path, mask) {
      Err(e) => make_stream_err(natives, "inotify_add_watch", &e)?,
      Ok(wd) => make_result_ok(natives, Value::Lit(IrLit::Num(wd, NumSuffix::I64)))?,
    },
    _ => make_stream_err(natives, "inotify_add_watch", &ebadf())?,
  };
  raw_io_wrap(natives, result)
}

/// `inotify_rm_watch : FdStream -> I64 -> RawIO (Result (Pair I64 String)
/// Unit)`.
fn inotify_rm_watch(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::os::fd::AsRawFd;
  let args = stream_args(args, 2, "inotify_rm_watch")?;
  let handle = extract_int(&args[0])?;
  let watch = extract_int(&args[1])?;
  let result = match fd_target(handle, "inotify_rm_watch")? {
    Ok(FdTarget::File(file)) => match inotify_rm_watch_raw(file.as_raw_fd(), watch) {
      Err(e) => make_stream_err(natives, "inotify_rm_watch", &e)?,
      Ok(()) => make_result_ok(natives, unit_value())?,
    },
    _ => make_stream_err(natives, "inotify_rm_watch", &ebadf())?,
  };
  raw_io_wrap(natives, result)
}

/// `inotify_read : FdStream -> I64 -> I64 -> RawIO (Result (Pair I64 String)
/// ByteBuf)` -- wait up to `timeout_ms` (negative = forever), then one read
/// of at most `max_bytes`. A timeout is an EMPTY buffer, not an error.
fn inotify_read(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::os::fd::AsRawFd;
  let args = stream_args(args, 3, "inotify_read")?;
  let handle = extract_int(&args[0])?;
  let timeout = extract_int(&args[1])?;
  let max = extract_int(&args[2])?.max(0) as usize;
  let timeout = if timeout < 0 {
    -1
  } else {
    timeout.min(i32::MAX as i64) as libc::c_int
  };
  let read = match fd_target(handle, "inotify_read")? {
    Ok(FdTarget::File(file)) => {
      let mut pfd = libc::pollfd {
        fd: file.as_raw_fd(),
        events: libc::POLLIN,
        revents: 0,
      };
      let rc = unsafe { libc::poll(&mut pfd, 1, timeout) };
      if rc < 0 {
        Err(std::io::Error::last_os_error())
      } else if rc == 0 {
        Ok(Vec::new())
      } else {
        stream_read_target(FdTarget::File(file), max)
      }
    }
    _ => Err(ebadf()),
  };
  let result = match read {
    Err(e) => make_stream_err(natives, "inotify_read", &e)?,
    Ok(bytes) => {
      let id = crate::runtime::global::register(bytes);
      make_result_ok(natives, handle_value(id))?
    }
  };
  raw_io_wrap(natives, result)
}

fn bytebuf_free(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let id = match args.first() {
    Some(v) => extract_handle_id(v)?,
    None => {
      return Err(CoreEvalError::NativeArgError(
        "bytebuf_free needs 1 arg".into(),
      ));
    }
  };
  crate::runtime::global::drop_handle(id);
  raw_io_wrap(natives, unit_value())
}

/// Reads a `List String` value into an owned `Vec<String>` — the
/// argument-decoding counterpart to `string_from_list`'s `List U8`
/// walk just above, same cons/empty tag-matching idiom, just decoding
/// each element via `extract_string` instead of `extract_int`. Used by
/// `exec_cmd` to decode its `args : List String` parameter.
fn extract_string_list(v: &Value, natives: &NativeTable) -> Result<Vec<String>, CoreEvalError> {
  let cons = require_ctor(natives.well_known.list_cons, "List.cons")?;
  let empty = require_ctor(natives.well_known.list_empty, "List.empty")?;
  let mut result = Vec::new();
  let mut cur = v;
  loop {
    match cur {
      Value::Con { tag, args } if *tag == empty.tag && args.is_empty() => break,
      Value::Con { tag, args: cargs } if *tag == cons.tag && cargs.len() == cons.arity as usize => {
        result.push(extract_string(&cargs[0])?.to_string());
        cur = &cargs[1];
      }
      other => {
        return Err(CoreEvalError::NativeArgError(format!(
          "expected a List String value, got {other:?}"
        )));
      }
    }
  }
  Ok(result)
}

/// Where `exec_cmd` children write while one is set (`exec_child_output`).
static EXEC_CHILD_OUTPUT: std::sync::Mutex<Option<std::fs::File>> = std::sync::Mutex::new(None);
/// This process's stderr from before `exec_child_output` pointed fd 2 at
/// the file, for the restore.
static SAVED_STDERR: std::sync::Mutex<Option<libc::c_int>> = std::sync::Mutex::new(None);

/// `exec_child_output path`: this process's stderr (fd 2) and every later
/// `exec_cmd` child's stdout and stderr go to `path` (appended), and the
/// child reads /dev/null; "" restores. 0, or `-errno` when the file cannot
/// be opened. Mirrors `monad_exec_child_output`.
fn exec_child_output(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  use std::os::fd::AsRawFd;
  let path = extract_string(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("exec_child_output needs 1 arg".into()))?,
  )?;
  if let Ok(mut g) = EXEC_CHILD_OUTPUT.lock() {
    *g = None;
  }
  if let Ok(mut saved) = SAVED_STDERR.lock() {
    if let Some(fd) = saved.take() {
      // SAFETY: `fd` is the descriptor this function duplicated from fd 2.
      unsafe {
        libc::dup2(fd, 2);
        libc::close(fd);
      }
    }
  }
  let rc: i64 = if path.is_empty() {
    0
  } else {
    match std::fs::OpenOptions::new()
      .create(true)
      .append(true)
      .open(&path)
    {
      Ok(f) => {
        // SAFETY: plain descriptor duplication; the saved copy is restored
        // and closed by the next call.
        let saved = unsafe { libc::fcntl(2, libc::F_DUPFD_CLOEXEC, 3) };
        if saved >= 0 {
          unsafe { libc::dup2(f.as_raw_fd(), 2) };
          if let Ok(mut g) = SAVED_STDERR.lock() {
            *g = Some(saved);
          }
        }
        if let Ok(mut g) = EXEC_CHILD_OUTPUT.lock() {
          *g = Some(f);
        }
        0
      }
      Err(e) => -(e.raw_os_error().unwrap_or(libc::EIO) as i64),
    }
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(rc, NumSuffix::I64)))
}

// ── Piped subprocesses (std/src/process.mo, agent-skills.md Phase 4) ──
//
// `exec_cmd` waits and returns only an exit status; a protocol peer
// (the MCP client's stdio transport) needs to WRITE the child's stdin,
// READ its stdout/stderr line by line while it runs, and kill it. That
// requires state that outlives a single native call, so each child
// lives in a registry and the `Child` value handed to Monad is the
// 1-based slot index -- the same opaque-word trick `FdStream` uses in
// the compiled backend (`runtime.c`), never a constructor. The
// compiled backend keeps its OWN registry beside `monad_exec_cmd` in
// `runtime.c`; the two agree on the surface (`std/src/process.mo`) but
// not on the handle VALUES, which are opaque and never cross a
// process boundary.
//
// The natives here return `RawIO <payload>` -- a SINGLE `RawIO.io`
// layer via `raw_io_wrap` -- and the `Proc.*` wrappers in
// `std/src/process.mo` build the user-facing `IO`
// type with `IO.mk`, the same split `IO.pure`/`RawIO.pure` already use.
// That keeps the payload building here and the naming/defaults in `.mo`
// source, and it is what codegen's
// `NativeWrapKind.raw_io_passthrough` emits compiled.
//
// Reads and writes are NOT natives: `proc_stream_fd` hands out an
// `FdStream` view of one pipe as a negative tagged handle (see
// `child_view_handle`), and the stream natives do the I/O through the
// child's `BufReader`/`ChildStdin`.
//
// `Mutex` because `run_tests_parallel` runs `#[test]` defs on real
// threads that all reach this one table. The lock is per native call,
// never per byte, and a child stream read or write does its blocking
// I/O OUTSIDE the lock (it takes the reader out, I/O, puts it back) --
// holding the lock across a blocking read would deadlock every other
// test thread's proc native against a child that never writes.

/// One live child with its three pipe ends. `stdin` is `Option`
/// because `Child::wait` wants it dropped before reaping (a child
/// blocked on stdin-EOF would otherwise hang `wait`); `out`/`err` are
/// `BufReader`s so a line costs one `read` per buffer, not per byte.
struct ProcChild {
  child: std::process::Child,
  stdin: Option<std::process::ChildStdin>,
  out: Option<std::io::BufReader<std::process::ChildStdout>>,
  err: Option<std::io::BufReader<std::process::ChildStderr>>,
}

static PROC_CHILDREN: std::sync::LazyLock<std::sync::Mutex<Vec<Option<ProcChild>>>> =
  std::sync::LazyLock::new(|| std::sync::Mutex::new(Vec::new()));

fn proc_registry() -> Result<std::sync::MutexGuard<'static, Vec<Option<ProcChild>>>, CoreEvalError>
{
  PROC_CHILDREN
    .lock()
    .map_err(|_| CoreEvalError::NativeArgError("proc registry poisoned".into()))
}

/// `Proc.spawn (cmd : String) (args : List String) : RawIO (Result
/// (Pair I64 String) Child)` -- fork+exec with all three standard
/// streams piped. stdout and stderr are SEPARATE pipes (unlike
/// `Proc.capture`'s merged redirect): a protocol stream must not have a
/// server's log lines spliced into its JSON frames. Errors before the
/// child exists are `Result.err (Pair.pair <kind code> <message>)`
/// rather than a native failure, matching the compiled backend's
/// `monad_proc_spawn`; `Proc.spawn` decodes the pair to `StreamError`.
fn proc_spawn(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "proc_spawn needs 2 or 3 args".into(),
    ));
  }
  let cmd = extract_string(&args[0])?;
  let cmd_args = extract_string_list(&args[1], natives)?;
  // `flags` merges the two spawn shapes (0 = pipe all three, 1 = the
  // `exec_cmd` shape), mirroring `monad_proc_spawn` in platform_posix.c.
  let flags = match args.get(2) {
    Some(v) => extract_int(v)?,
    None => 0,
  };
  let stdio = if flags == 1 {
    || std::process::Stdio::inherit()
  } else if flags == 0 {
    || std::process::Stdio::piped()
  } else {
    return raw_io_wrap(
      natives,
      make_stream_err(
        natives,
        "proc_spawn",
        &std::io::Error::from_raw_os_error(libc::EINVAL),
      )?,
    );
  };
  // `flags == 1` is `exec_cmd`'s shape, and it has to reproduce what the
  // old `exec_cmd` native did -- NOT a plain
  // `.stdin(inherit()).stdout(inherit()).stderr(inherit())`. When
  // `Process.quiet_terminal` has pointed this process's fd 2 at a file, a
  // child's stdout and stderr go to THAT FILE and its stdin is /dev/null
  // -- never the keyboard, which is the whole promise `quiet_terminal`
  // makes. The C arm does the same through `exec_child_out_fd`; inheriting
  // unconditionally here would silently drop the redirect on this backend
  // alone (`test_quiet_terminal_takes_stdout_and_stderr` is the guard).
  let quiet = if flags == 1 {
    EXEC_CHILD_OUTPUT
      .lock()
      .ok()
      .and_then(|g| g.as_ref().and_then(|f| f.try_clone().ok()))
  } else {
    None
  };
  // Flushing keeps our own pending output ahead of anything the child
  // writes to a shared terminal, and costs nothing.
  {
    use std::io::Write;
    let _ = std::io::stdout().flush();
  }
  let mut command = std::process::Command::new(cmd);
  command.args(&cmd_args);
  match &quiet {
    // Each stream gets its own descriptor: a `File` consumed by
    // `Stdio::from` cannot be handed to a second stream. A failed clone
    // falls back to inheriting rather than refusing to spawn.
    Some(f) => match (f.try_clone(), f.try_clone()) {
      (Ok(out), Ok(err)) => {
        command
          .stdout(std::process::Stdio::from(out))
          .stderr(std::process::Stdio::from(err))
          .stdin(std::process::Stdio::null());
      }
      _ => {
        command.stdin(stdio()).stdout(stdio()).stderr(stdio());
      }
    },
    None => {
      command.stdin(stdio()).stdout(stdio()).stderr(stdio());
    }
  }
  let spawned = command.spawn();
  let mut child = match spawned {
    Ok(c) => c,
    Err(e) => {
      return raw_io_wrap(natives, make_stream_err(natives, "proc_spawn", &e)?);
    }
  };
  let stdin = child.stdin.take();
  let out = child.stdout.take().map(std::io::BufReader::new);
  let err = child.stderr.take().map(std::io::BufReader::new);
  let handle = {
    let mut reg = proc_registry()?;
    reg.push(Some(ProcChild {
      child,
      stdin,
      out,
      err,
    }));
    reg.len() as i64
  };
  raw_io_wrap(
    natives,
    make_result_ok(natives, Value::Lit(IrLit::Num(handle, NumSuffix::I64)))?,
  )
}

/// The slot index for a `Child` handle, or a `NativeArgError` --
/// shared by `proc_wait` and `proc_stream_fd`.
fn proc_handle(args: &[Value], name: &'static str) -> Result<usize, CoreEvalError> {
  let h = extract_int(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError(format!("{name} needs 1 arg")))?,
  )?;
  if h < 1 {
    return Err(CoreEvalError::NativeArgError(format!(
      "{name}: not a child handle: {h}"
    )));
  }
  Ok(h as usize)
}

/// `proc_stream_fd (c : Child) (which : I64) : RawIO FdStream` -- a view
/// of one of the child's pipes: 0 = stdin (write end), 1 = stdout
/// (read end), 2 = stderr (read end). Encoded as a negative tagged
/// handle rather than an `FD_STREAMS` slot (`child_view_handle`):
/// `proc_stream_fd` is called once per read/write, and a slot would
/// leak because a view is never closed. `-1` for a dead child or an
/// out-of-range flag, exactly what `monad_proc_stream_fd` returns.
fn proc_stream_fd(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let args = stream_args(args, 2, "proc_stream_fd")?;
  let child = extract_int(&args[0])?;
  let which = extract_int(&args[1])?;
  let live = child >= 1
    && (0..=2).contains(&which)
    && proc_registry()?
      .get((child - 1) as usize)
      .and_then(|o| o.as_ref())
      .is_some();
  let handle = if live {
    child_view_handle(child, which)
  } else {
    -1
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(handle, NumSuffix::I64)))
}

/// `Proc.wait (c : Child) (kill : I64) : RawIO I64` -- close the pipes,
/// reap the child, FREE the slot (the handle dies with it; a stale
/// handle may alias a later child's, so nothing may use one after
/// `wait`), and return `WEXITSTATUS`, or -1 on a signal -- `exec_cmd`'s
/// own convention. With `kill` set, SIGKILL the child first, so one
/// call is the whole "kill, then reap" teardown (the former separate
/// `proc_kill` never reaped, which left every caller hand-rolling the
/// same kill-then-wait pair). Killing an already-exited child is not
/// an error either way -- a disposer must be idempotent.
fn proc_wait(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "proc_wait needs 2 args".into(),
    ));
  }
  let slot = proc_handle(args, "proc_wait")?;
  let kill_first = extract_int(&args[1])? != 0;
  let taken = {
    let mut reg = proc_registry()?;
    match reg.get_mut(slot - 1) {
      Some(Some(_)) => reg.get_mut(slot - 1).and_then(|o| o.take()),
      _ => None,
    }
  };
  let code = match taken {
    None => -1,
    Some(mut pc) => {
      // Close all three pipes FIRST, as `monad_proc_wait` (runtime.c)
      // does: a child blocked on stdin-EOF would hang here, and so would
      // one blocked writing into a full stdout/stderr pipe nobody will
      // read again (`test_spawn_read_line_is_bounded`'s 2 MB writer,
      // left mid-line when the bounded read gives up). Closed, its next
      // write fails and it exits.
      pc.stdin.take();
      pc.out.take();
      pc.err.take();
      if kill_first {
        let _ = pc.child.kill();
      }
      pc.child.wait().ok().and_then(|s| s.code()).unwrap_or(-1) as i64
    }
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(code, NumSuffix::I64)))
}

/// `proc_kill_group : I64 -> I64 -> RawIO I64` -- `killpg`, else `kill`
/// on the bare pid; 0 on delivery, -1 otherwise. `pgid < 2` and signals
/// outside 0..64 are refused: 0 and -1 would address every process the
/// caller may signal, and 1 is init.
fn proc_kill_group(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "proc_kill_group needs 2 args".into(),
    ));
  }
  let pgid = extract_int(&args[0])?;
  let sig = extract_int(&args[1])?;
  let code = if pgid < 2 || !(0..=64).contains(&sig) || pgid > i64::from(libc::pid_t::MAX) {
    -1
  } else {
    let (p, s) = (pgid as libc::pid_t, sig as libc::c_int);
    let ok = unsafe { libc::killpg(p, s) == 0 || libc::kill(p, s) == 0 };
    if ok { 0 } else { -1 }
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(code, NumSuffix::I64)))
}

/// The mode `term_ctl` op 0 replaced, restored by op 1. `Mutex` (not
/// `AtomicBool`-style tricks) because `run_tests_parallel` reaches this
/// one table from real threads; the lock is held for a pair of
/// `tc*` calls, never across a read.
static TERM_CTL_SAVED: std::sync::LazyLock<std::sync::Mutex<Option<libc::termios>>> =
  std::sync::LazyLock::new(|| std::sync::Mutex::new(None));

/// `term_ctl` op 0 -- cbreak on stdin: ICANON, ECHO and ISIG off
/// (keypresses arrive one at a time, unechoed, and Ctrl-C is DELIVERED
/// to the app as a `\x03` byte -- the tui app's double-press exit
/// needs the byte, not a SIGINT; recorded in the UI-repair notes).
/// OPOST stays on (a plain "\n" still prints). 1 on success, 0 when
/// stdin is not a tty -- degrading rather than failing so a test run
/// never needs a pty.
fn term_ctl_enter_raw() -> i64 {
  unsafe {
    let mut t: libc::termios = std::mem::zeroed();
    if libc::tcgetattr(libc::STDIN_FILENO, &mut t) != 0 {
      return 0;
    }
    {
      let mut saved = TERM_CTL_SAVED.lock().unwrap();
      // First entry wins: a nested enter-leave-enter sequence must still
      // restore the ORIGINAL mode, not the intermediate one.
      if saved.is_none() {
        *saved = Some(t);
      }
    }
    t.c_lflag &= !(libc::ICANON | libc::ECHO | libc::ISIG);
    t.c_cc[libc::VMIN] = 1;
    t.c_cc[libc::VTIME] = 0;
    if libc::tcsetattr(libc::STDIN_FILENO, libc::TCSAFLUSH, &t) != 0 {
      return 0;
    }
    1
  }
}

/// `term_ctl` op 1 -- restore the saved mode, 0 when there is none (a
/// leave without an enter, or stdin not a tty at enter time).
fn term_ctl_leave_raw() -> i64 {
  let saved = TERM_CTL_SAVED.lock().unwrap().take();
  match saved {
    Some(t) => unsafe {
      if libc::tcsetattr(libc::STDIN_FILENO, libc::TCSAFLUSH, &t) == 0 {
        1
      } else {
        0
      }
    },
    None => 0,
  }
}

/// `term_ctl` op 2 -- the size of the terminal on `fd`, as
/// `rows * 65536 + cols`, or None when it has none.
fn term_ctl_size_fd(fd: i32) -> Option<i64> {
  unsafe {
    let mut ws: libc::winsize = std::mem::zeroed();
    if libc::ioctl(fd, libc::TIOCGWINSZ, &mut ws) != 0 {
      return None;
    }
    if ws.ws_row == 0 || ws.ws_col == 0 {
      return None;
    }
    Some(ws.ws_row as i64 * 65536 + ws.ws_col as i64)
  }
}

/// `term_ctl` op 2 -- the terminal size packed as `rows * 65536 + cols`.
/// stdin first, then stdout (a piped-stdin program still owns a terminal
/// its output goes to), then `COLUMNS`/`LINES`, then 24x80. Never fails.
fn term_ctl_size() -> i64 {
  if let Some(p) = term_ctl_size_fd(libc::STDIN_FILENO) {
    return p;
  }
  if let Some(p) = term_ctl_size_fd(libc::STDOUT_FILENO) {
    return p;
  }
  let cols = std::env::var("COLUMNS")
    .ok()
    .and_then(|s| s.parse::<i64>().ok());
  let rows = std::env::var("LINES")
    .ok()
    .and_then(|s| s.parse::<i64>().ok());
  if let (Some(r), Some(c)) = (rows, cols) {
    if r > 0 && c > 0 {
      return r * 65536 + c;
    }
  }
  24 * 65536 + 80
}

/// `term_ctl : I64 -> RawIO I64` (motes/tui/src/terminal.mo) -- the tui
/// mote's one terminal-control native: op 0/1 enter/leave cbreak mode on
/// stdin (1/0), op 2 the size packed as `rows * 65536 + cols`, any other
/// op -1. `RawIO`-declared, so ONE `RawIO.io` wrap via `raw_io_wrap`;
/// the `Terminal.*` wrappers build the user-facing `IO` with `IO.mk`.
fn term_ctl(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let op = extract_int(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("term_ctl needs 2 args".into()))?,
  )?;
  let arg = extract_int(
    args
      .get(1)
      .ok_or_else(|| CoreEvalError::NativeArgError("term_ctl needs 2 args".into()))?,
  )?;
  let result = match op {
    0 => term_ctl_enter_raw(),
    1 => term_ctl_leave_raw(),
    2 => term_ctl_size(),
    3 => term_ctl_poll(arg),
    _ => -1,
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(result, NumSuffix::I64)))
}

/// `term_ctl` op 3 -- poll(2) on stdin for up to `timeout_ms`:
/// 1 readable (EOF counts as readable; the READ is what reports
/// closure), 0 timed out, -1 poll itself failed. This is the tick
/// source a TUI frame loop rides on -- there is no sleep-with-wakeup
/// primitive, so "input timed out" IS the frame clock.
fn term_ctl_poll(timeout_ms: i64) -> i64 {
  // poll(2)'s own convention: a negative timeout blocks indefinitely --
  // that is how an app opts out of ticks. The mode/size ops never see
  // this argument.
  let timeout = if timeout_ms < 0 {
    -1
  } else {
    timeout_ms.min(i32::MAX as i64) as i32
  };
  let mut fds = [libc::pollfd {
    fd: libc::STDIN_FILENO,
    events: libc::POLLIN,
    revents: 0,
  }];
  let rc = unsafe { libc::poll(fds.as_mut_ptr(), 1, timeout) };
  if rc < 0 {
    -1
  } else if rc == 0 {
    0
  } else {
    1
  }
}

/// `IO.current_time` (std/io.mo). `IO.io`-wrapped, like every other
/// native whose declared type is `IO _`: `Monad.bind`'s `IO` instance
/// pattern-matches with `match a { io a => f a }`, so a bare number here
/// fails as "value is not a constructor" the moment anything binds it
/// with `<-`. This used to be `bench_now : I64` -- pure, unwrapped, and
/// correct for that type.
fn current_time(natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let now = std::time::SystemTime::now()
    .duration_since(std::time::UNIX_EPOCH)
    .unwrap_or_default()
    .as_millis() as i64;
  raw_io_wrap(natives, Value::Lit(IrLit::Num(now, NumSuffix::I64)))
}

/// `IO.current_time_nano` (std/io.mo) -- raw nanoseconds, `IO.io`-wrapped
/// for the same reason `current_time` above is.
///
/// Deliberately no unit conversion: the only caller is the synthesized
/// test driver (`codegen/test_driver.mo`), which does all of its
/// ns/us/ms/s arithmetic in Monad so both runtimes format identically.
fn current_time_nano(natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let now = std::time::SystemTime::now()
    .duration_since(std::time::UNIX_EPOCH)
    .unwrap_or_default()
    .as_nanos() as i64;
  raw_io_wrap(natives, Value::Lit(IrLit::Num(now, NumSuffix::I64)))
}

/// `sys_int op a b` (`sys/src/raw.mo`): the OS floor's scalar syscalls.
/// Same op numbers and the same `-errno` failure channel as
/// `monad_sys_int` in `runtime/src/platform_posix.c`, so the interpreter
/// and a compiled binary agree.
/// `errno` as this process sees it. `libc` exposes no portable accessor:
/// glibc and musl use `__errno_location`, the BSDs/macOS `__error`.
fn sys_errno() -> i32 {
  #[cfg(any(target_os = "macos", target_os = "ios", target_os = "freebsd"))]
  {
    unsafe { *libc::__error() }
  }
  #[cfg(not(any(target_os = "macos", target_os = "ios", target_os = "freebsd")))]
  {
    unsafe { *libc::__errno_location() }
  }
}

fn sys_set_errno(v: i32) {
  #[cfg(any(target_os = "macos", target_os = "ios", target_os = "freebsd"))]
  {
    unsafe { *libc::__error() = v }
  }
  #[cfg(not(any(target_os = "macos", target_os = "ios", target_os = "freebsd")))]
  {
    unsafe { *libc::__errno_location() = v }
  }
}

fn sys_int(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let arg = |i: usize| -> Result<i64, CoreEvalError> {
    extract_int(
      args
        .get(i)
        .ok_or_else(|| CoreEvalError::NativeArgError("sys_int needs 3 args".into()))?,
    )
  };
  let (op, a, b) = (arg(0)?, arg(1)?, arg(2)?);
  let errno = |e: i32| -(e as i64);
  let rc = match op {
    0 => (unsafe { libc::getpid() }) as i64,
    1 => (unsafe { libc::getppid() }) as i64,
    2 => (unsafe { libc::getuid() }) as i64,
    3 => (unsafe { libc::geteuid() }) as i64,
    4 => {
      if unsafe { libc::kill(a as libc::pid_t, b as libc::c_int) } == 0 {
        0
      } else {
        errno(std::io::Error::last_os_error().raw_os_error().unwrap_or(0))
      }
    }
    5 => {
      // `getpriority` can return a negative value legitimately, so the
      // error is read from `errno` after clearing it, as the C does.
      sys_set_errno(0);
      let p = unsafe { libc::getpriority(libc::PRIO_PROCESS, a as libc::id_t) };
      let e = sys_errno();
      if e != 0 { errno(e) } else { p as i64 }
    }
    6 => {
      sys_set_errno(0);
      let r = unsafe { libc::setpriority(libc::PRIO_PROCESS, a as libc::id_t, b as libc::c_int) };
      let e = sys_errno();
      if r != 0 { errno(e) } else { 0 }
    }
    7 => match a {
      0 => (unsafe { libc::sysconf(libc::_SC_CLK_TCK) }) as i64,
      1 => (unsafe { libc::sysconf(libc::_SC_PAGESIZE) }) as i64,
      2 => (unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) }) as i64,
      _ => errno(libc::EINVAL),
    },
    _ => errno(libc::EINVAL),
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(rc, NumSuffix::I64)))
}

/// `clock_now (clock : I64) : RawIO I64` -- `clock_gettime`: 0 is the
/// wall clock (ns since the Unix epoch), 1 a monotonic clock (ns since
/// this process first read it); any other id is `-EINVAL`, the sys
/// floor's `-errno` convention.
fn clock_now(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  static ORIGIN: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
  let clock = extract_int(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("clock_now needs 1 arg".into()))?,
  )?;
  let now = if clock != 0 && clock != 1 {
    -(libc::EINVAL as i64)
  } else if clock == 1 {
    ORIGIN
      .get_or_init(std::time::Instant::now)
      .elapsed()
      .as_nanos() as i64
  } else {
    std::time::SystemTime::now()
      .duration_since(std::time::UNIX_EPOCH)
      .unwrap_or_default()
      .as_nanos() as i64
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(now, NumSuffix::I64)))
}

/// `Value` for `Result.err <errno>` -- the floor's failure channel.
fn make_result_err_int(natives: &NativeTable, e: i32) -> Result<Value, CoreEvalError> {
  let err = require_ctor(natives.well_known.result_err, "Result.err")?;
  Ok(Value::Con {
    tag: err.tag,
    args: std::sync::Arc::new(vec![Value::Lit(IrLit::Num(e as i64, NumSuffix::I64))].into()),
  })
}

fn ok_string(natives: &NativeTable, s: String) -> Result<Value, CoreEvalError> {
  let ok = make_result_ok(natives, Value::Lit(IrLit::Str(s.into())))?;
  raw_io_wrap(natives, ok)
}

fn err_errno(natives: &NativeTable, e: i32) -> Result<Value, CoreEvalError> {
  let err = make_result_err_int(natives, e)?;
  raw_io_wrap(natives, err)
}

/// `errno` for a failed `std::io` operation: the OS error it carries, or
/// `EIO` when it has none. Reading the process's `errno` instead would
/// report whatever an unrelated earlier call left there -- and for
/// `NotPresent` (an unset variable) nothing sets it at all.
fn io_errno(e: &std::io::Error) -> i32 {
  e.raw_os_error().unwrap_or(libc::EIO)
}

fn last_errno() -> i32 {
  sys_errno()
}

/// `sys_str op arg` (`sys/src/raw.mo`): readlink, uname field, getenv and
/// read_small, mirroring `monad_sys_str`.
fn sys_str(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let op = extract_int(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("sys_str needs 2 args".into()))?,
  )?;
  let arg = extract_string(
    args
      .get(1)
      .ok_or_else(|| CoreEvalError::NativeArgError("sys_str needs 2 args".into()))?,
  )?;
  match op {
    0 => match std::fs::read_link(arg) {
      Ok(p) => ok_string(natives, p.to_string_lossy().into_owned()),
      Err(e) => err_errno(natives, io_errno(&e)),
    },
    1 => match uname_field(arg) {
      Some(v) => ok_string(natives, v),
      None => err_errno(natives, libc::EINVAL),
    },
    2 => match std::env::var(arg) {
      Ok(v) => ok_string(natives, v),
      // Unset is ENOENT, the same answer the C gives; the other
      // `VarError` (not valid Unicode) is EILSEQ.
      Err(std::env::VarError::NotPresent) => err_errno(natives, libc::ENOENT),
      Err(std::env::VarError::NotUnicode(_)) => err_errno(natives, libc::EILSEQ),
    },
    3 => match std::fs::read_to_string(arg) {
      Ok(v) => ok_string(natives, v),
      Err(e) => err_errno(natives, io_errno(&e)),
    },
    _ => err_errno(natives, libc::EINVAL),
  }
}

/// One `uname` field, the same set `monad_sys_str` answers.
fn uname_field(field: &str) -> Option<String> {
  let mut u: libc::utsname = unsafe { std::mem::zeroed() };
  if unsafe { libc::uname(&mut u) } != 0 {
    return None;
  }
  let pick = |bytes: &[libc::c_char]| -> String {
    let end = bytes.iter().position(|c| *c == 0).unwrap_or(bytes.len());
    String::from_utf8_lossy(&bytes[..end].iter().map(|c| *c as u8).collect::<Vec<u8>>())
      .into_owned()
  };
  match field {
    "sysname" => Some(pick(&u.sysname)),
    "release" => Some(pick(&u.release)),
    "machine" => Some(pick(&u.machine)),
    "nodename" => Some(pick(&u.nodename)),
    _ => None,
  }
}

/// `sys_stat op path` (`sys/src/raw.mo`): the packed `"mode size mtime"`
/// and statvfs lines, mirroring `monad_sys_stat`.
fn sys_stat(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let op = extract_int(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("sys_stat needs 2 args".into()))?,
  )?;
  let path = extract_string(
    args
      .get(1)
      .ok_or_else(|| CoreEvalError::NativeArgError("sys_stat needs 2 args".into()))?,
  )?;
  use std::os::unix::fs::MetadataExt;
  if op == 2 {
    let mut v: libc::statvfs = unsafe { std::mem::zeroed() };
    let c = std::ffi::CString::new(path).unwrap_or_default();
    if unsafe { libc::statvfs(c.as_ptr(), &mut v) } != 0 {
      return err_errno(natives, last_errno());
    }
    return ok_string(
      natives,
      format!(
        "{} {} {} {} {} {} {}",
        v.f_bsize, v.f_frsize, v.f_blocks, v.f_bfree, v.f_bavail, v.f_files, v.f_ffree
      ),
    );
  }
  let md = if op == 1 {
    std::fs::symlink_metadata(&path)
  } else {
    std::fs::metadata(&path)
  };
  match md {
    Ok(m) => ok_string(natives, format!("{} {} {}", m.mode(), m.size(), m.mtime())),
    Err(e) => err_errno(natives, io_errno(&e)),
  }
}

/// `sys_dir_open`/`sys_dir_next`/`sys_dir_close` (`sys/src/raw.mo`): a
/// directory stream held in a registry, the `Child` trick -- the value
/// Monad sees is the 1-based slot, never a pointer. The compiled backend's
/// `Dir` is the `DIR*` word instead; a handle never crosses backends.
static SYS_DIRS: std::sync::LazyLock<std::sync::Mutex<Vec<Option<std::fs::ReadDir>>>> =
  std::sync::LazyLock::new(|| std::sync::Mutex::new(Vec::new()));

fn dir_registry()
-> Result<std::sync::MutexGuard<'static, Vec<Option<std::fs::ReadDir>>>, CoreEvalError> {
  SYS_DIRS
    .lock()
    .map_err(|_| CoreEvalError::NativeArgError("dir registry poisoned".into()))
}

/// 1-based slot to vector index; 0 and negatives are not handles.
fn dir_index(slot: i64) -> Option<usize> {
  usize::try_from(slot).ok().and_then(|s| s.checked_sub(1))
}

fn sys_dir_open(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let path = extract_string(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("sys_dir_open needs 1 arg".into()))?,
  )?;
  let dir = match std::fs::read_dir(&path) {
    Ok(d) => d,
    Err(e) => return err_errno(natives, io_errno(&e)),
  };
  let slot = {
    let mut reg = dir_registry()?;
    reg.push(Some(dir));
    reg.len() as i64
  };
  let ok = make_result_ok(natives, Value::Lit(IrLit::Num(slot, NumSuffix::I64)))?;
  raw_io_wrap(natives, ok)
}

/// One entry; an EMPTY name is the end of the stream, matching the C.
/// The registry lock IS held across `readdir` -- unlike a child's pipes,
/// a directory does not block until another thread writes to it, and
/// holding the slot keeps a concurrent close from resurrecting it.
fn sys_dir_next(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let slot = extract_int(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("sys_dir_next needs 1 arg".into()))?,
  )?;
  let index = match dir_index(slot) {
    Some(i) => i,
    None => return err_errno(natives, libc::EBADF),
  };
  let mut reg = dir_registry()?;
  let dir = match reg.get_mut(index).and_then(|cell| cell.as_mut()) {
    Some(d) => d,
    None => return err_errno(natives, libc::EBADF),
  };
  let step: Option<std::io::Result<String>> = loop {
    match dir.next() {
      None => break None,
      Some(Err(e)) => break Some(Err(e)),
      Some(Ok(entry)) => {
        let name = entry.file_name().to_string_lossy().into_owned();
        if name == "." || name == ".." {
          continue;
        }
        break Some(Ok(name));
      }
    }
  };
  drop(reg);
  match step {
    None => ok_string(natives, String::new()),
    Some(Err(e)) => err_errno(natives, io_errno(&e)),
    Some(Ok(name)) => ok_string(natives, name),
  }
}

/// `0` or `-errno`, the `sys_int` shape; the slot is dropped either way.
fn sys_dir_close(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let slot = extract_int(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("sys_dir_close needs 1 arg".into()))?,
  )?;
  let rc = match dir_index(slot) {
    None => -(libc::EBADF as i64),
    Some(index) => {
      let mut reg = dir_registry()?;
      match reg.get_mut(index).and_then(|cell| cell.take()) {
        Some(_) => 0,
        None => -(libc::EBADF as i64),
      }
    }
  };
  raw_io_wrap(natives, Value::Lit(IrLit::Num(rc, NumSuffix::I64)))
}

fn process_id() -> Result<Value, CoreEvalError> {
  Ok(Value::Lit(IrLit::Num(
    std::process::id() as i64,
    NumSuffix::I64,
  )))
}

fn build_commit() -> Result<Value, CoreEvalError> {
  Ok(Value::Lit(IrLit::Str(
    option_env!("MONAD_BUILD_COMMIT")
      .unwrap_or("unknown")
      .into(),
  )))
}

fn bench_report(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "bench_report needs 2 args".into(),
    ));
  }
  let label = extract_string(&args[0])?;
  let elapsed = extract_int(&args[1])?;
  println!("  BENCH {label}: {elapsed}ms");
  // Declared `Bool` (`std/bench.mo`), same as the tree-walker's own
  // `eval::native::bench_report` (`Ok(b_true())`) -- returning a bare
  // `I64` here (the previous behavior) type-checked fine at compile time
  // (natives aren't checked against their declared signature the way
  // ordinary defs are) but broke every `#[test] def profile_* : Bool`
  // caller at runtime, since `detect_test_result_value` only knows how
  // to classify `Bool`/`IO`/`Result` constructors.
  make_bool(natives, true)
}

/// A forked-but-not-yet-awaited (or already-completed) fiber. Mirrors
/// `eval::native::FiberHandle` exactly, just holding a `Value` (the
/// closure to run) instead of a `Term` — see `fork_io`'s own doc comment
/// for why forking defers rather than actually running anything.
struct FiberHandle {
  fiber: crate::runtime::fiber::Fiber<Value>,
  action: Option<Value>,
}

/// A `scope_new`-allocated scope: just the set of fiber ids forked under
/// it, so `scope_drop` can cancel every one still outstanding. Mirrors
/// `eval::native::ScopeHandle`.
struct ScopeHandle {
  fiber_ids: std::sync::Mutex<Vec<u64>>,
}

/// Fiber/scope handles are opaque to surface code (`std/concurrent/
/// fiber.mo`'s own doc comment: "do not pattern match on them") — a bare
/// `Num` carrying `runtime::global`'s registry id is enough, the same way
/// the tree-walker's own `Literal::Foreign(id)` served this purpose.
/// `U64` since `runtime::global::register` itself returns `u64`.
fn handle_value(id: u64) -> Value {
  Value::Lit(IrLit::Num(id as i64, NumSuffix::U64))
}

fn extract_handle_id(v: &Value) -> Result<u64, CoreEvalError> {
  match v {
    Value::Lit(IrLit::Num(n, _)) => Ok(*n as u64),
    other => Err(CoreEvalError::NativeArgError(format!(
      "expected an opaque fiber/scope/channel handle, got {other:?}"
    ))),
  }
}

/// `Unit`'s own runtime shape never matters (never pattern-matched, same
/// as `raw_io_wrap`'s callers elsewhere in this file) — an empty string is as
/// good a placeholder as any.
fn unit_value() -> Value {
  Value::Lit(IrLit::Str(String::new().into()))
}

/// `forkIO (action : Unit -> IO A) : IO (Fiber A)` (`std/concurrent/
/// fiber.mo`) — defers `action` rather than running it: registers a
/// handle holding the still-unapplied closure. This "fiber" system is
/// cooperative/lazy, not real OS-thread concurrency — `await_fiber` is
/// what actually runs the action (applying it to `unit`), the first time
/// it's awaited. Mirrors `eval::native::fork_io` exactly.
fn fork_io(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let action = args
    .first()
    .cloned()
    .ok_or_else(|| CoreEvalError::NativeArgError("fork_io needs 1 arg".into()))?;
  if !matches!(action, Value::Closure { .. }) {
    return Err(CoreEvalError::NativeArgError(format!(
      "forkIO expected a function (Unit -> IO A), got {action:?}"
    )));
  }
  let handle = FiberHandle {
    fiber: crate::runtime::fiber::Fiber::new(),
    action: Some(action),
  };
  let id = crate::runtime::global::register(handle);
  raw_io_wrap(natives, handle_value(id))
}

/// `await_fiber : Fiber A -> RawIO (Result I64 A)` — the raw native
/// behind `std/concurrent/fiber.mo`'s `await_fiber`, which maps the error
/// code to `FiberError` (1 is `cancelled`; the compiled runtime's 2,
/// `never_started`, cannot happen here). The one fiber/scope native that
/// needs the full evaluator (`globals`/`cache`), not just `exec_native`'s
/// ordinary `(name, args, natives)` shape: running the fiber's deferred
/// action means applying its stored closure to `unit` via
/// `core_eval::apply`. Dispatched directly from `core_eval::fire_or_
/// accumulate`, bypassing `exec_native`'s generic table entirely — see
/// that function's own doc comment. Mirrors `eval::native::await_fiber`.
pub fn await_fiber(
  args: &[Value],
  globals: &crate::core_value::GlobalTable,
  natives: &NativeTable,
  cache: &mut crate::core_value::GlobalCache,
) -> Result<Value, CoreEvalError> {
  let f = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("await_fiber needs 1 arg".into()))?;
  let id = extract_handle_id(f)?;
  let handle = crate::runtime::global::take::<FiberHandle>(id)
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("fiber handle {id} not found")))?;
  raw_io_wrap(natives, run_fiber(id, handle, globals, natives, cache)?)
}

/// What await and poll answer for a taken fiber handle, as the raw
/// `Result I64 A`: `err 1` if it was cancelled before it ran, else the
/// deferred action is run now and its value is `ok`. A handle that was
/// already consumed is still an eval error: that is misuse, not a fiber
/// outcome (the compiled runtime re-reads its stored answer instead).
fn run_fiber(
  id: u64,
  handle: FiberHandle,
  globals: &crate::core_value::GlobalTable,
  natives: &NativeTable,
  cache: &mut crate::core_value::GlobalCache,
) -> Result<Value, CoreEvalError> {
  if handle.fiber.is_done() && handle.fiber.state() == crate::runtime::fiber::FiberState::Cancelled
  {
    let err = require_ctor(natives.well_known.result_err, "Result.err")?;
    return Ok(Value::Con {
      tag: err.tag,
      args: std::sync::Arc::new(vec![Value::Lit(IrLit::Num(1, NumSuffix::I64))].into()),
    });
  }
  let action = handle
    .action
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("fiber {id} already awaited")))?;
  let io_box = crate::core_eval::apply(action, unit_value(), globals, natives, cache)?;
  handle.fiber.set_result(io_box.clone());
  handle
    .fiber
    .set_state(crate::runtime::fiber::FiberState::Completed);
  make_result_ok(natives, peel_io_box(natives, io_box)?)
}

/// Peel `a` out of the action's own result. The action is typed
/// `IO (IO A)`-shaped `IO A`, so its value is the two-layer
/// `IO.mk (RawIO.io a)` box; one peel of exactly this box was the
/// compiled await's past bug (runtime.c's `fiber_answer` comment).
/// Both tags verified against `well_known`, erroring loudly on anything
/// else rather than guessing a field count.
fn peel_io_box(natives: &NativeTable, v: Value) -> Result<Value, CoreEvalError> {
  let io_mk = require_ctor(natives.well_known.io_mk, "IO.mk")?;
  let raw = match v {
    Value::Con { tag, args } if tag == io_mk.tag && !args.is_empty() => {
      args.first().cloned().unwrap()
    }
    other => {
      return Err(CoreEvalError::NativeArgError(format!(
        "fiber: expected the action's IO box, got {other:?}"
      )));
    }
  };
  let raw_io = require_ctor(natives.well_known.raw_io_io, "RawIO.io")?;
  match raw {
    Value::Con { tag, args } if tag == raw_io.tag && !args.is_empty() => {
      Ok(args.first().cloned().unwrap())
    }
    other => Err(CoreEvalError::NativeArgError(format!(
      "fiber: expected RawIO.io inside the IO box, got {other:?}"
    ))),
  }
}

/// `poll_fiber : Fiber A -> RawIO (Option (Result I64 A))` — the raw
/// native behind `pollFiber`, `await_fiber`'s non-blocking sibling
/// (`std/concurrent/fiber.mo`). The Rust host has the honest degradation
/// the async-threading plan pins: there are no real threads here
/// (`fork_io` defers) so asking IS doing — poll runs the deferred action
/// to completion and always returns `some` of await's answer, never
/// `none`. Dispatched from `fire_or_accumulate` like
/// `await_fiber`, for the same reason: running the action needs the
/// full evaluator. Mirrors `runtime.c`'s `monad_poll_fiber`.
pub fn poll_fiber(
  args: &[Value],
  globals: &crate::core_value::GlobalTable,
  natives: &NativeTable,
  cache: &mut crate::core_value::GlobalCache,
) -> Result<Value, CoreEvalError> {
  let f = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("poll_fiber needs 1 arg".into()))?;
  let id = extract_handle_id(f)?;
  let handle = crate::runtime::global::take::<FiberHandle>(id)
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("fiber handle {id} not found")))?;
  let answer = run_fiber(id, handle, globals, natives, cache)?;
  raw_io_wrap(natives, make_option(natives, Some(answer))?)
}

/// `cancel_fiber (f : Fiber A) : IO Unit` — marks the fiber cancelled
/// without running it (a no-op if it's already running/done, same as
/// `Fiber::cancel`'s own guard). Mirrors `eval::native::cancel_fiber`.
///
/// The handle is deliberately LEFT in the table: a later `await_fiber`
/// must still be able to take it and answer `err cancelled` (the compiled
/// runtime re-reads its stored answer the same way). That await releases
/// the slot; a cancel the program never follows with an await leaves it,
/// exactly as an abandoned `forkIO` does. Removing it here would turn the
/// documented `err cancelled` answer into "handle not found".
fn cancel_fiber(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let f = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("cancel_fiber needs 1 arg".into()))?;
  let id = extract_handle_id(f)?;
  crate::runtime::global::with::<FiberHandle, _>(id, |h| h.fiber.cancel())
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("fiber handle {id} not found")))?;
  raw_io_wrap(natives, unit_value())
}

/// `sleepIO (ms : I64) : IO Unit` (`std/concurrent/combine.mo`). Mirrors
/// `eval::native::sleep_io`.
fn sleep_io(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let ms = extract_int(
    args
      .first()
      .ok_or_else(|| CoreEvalError::NativeArgError("sleep_io needs 1 arg".into()))?,
  )?;
  std::thread::sleep(std::time::Duration::from_millis(ms.max(0) as u64));
  raw_io_wrap(natives, unit_value())
}

/// `scope_new : IO Scope` — a zero-arg (point-free) native. Mirrors
/// `eval::native::scope_new`.
fn scope_new(natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let handle = ScopeHandle {
    fiber_ids: std::sync::Mutex::new(Vec::new()),
  };
  let id = crate::runtime::global::register(handle);
  raw_io_wrap(natives, handle_value(id))
}

/// `scope_fork (s : Scope) (action : Unit -> IO A) : IO (Fiber A)` — like
/// `fork_io`, defers `action` rather than running it, but also records
/// the new fiber's id under `s`'s own `ScopeHandle` so `scope_drop` can
/// cancel it later. Mirrors `eval::native::scope_fork`.
fn scope_fork(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "scope_fork needs 2 args".into(),
    ));
  }
  let scope_id = extract_handle_id(&args[0])?;
  let action = args[1].clone();
  if !matches!(action, Value::Closure { .. }) {
    return Err(CoreEvalError::NativeArgError(format!(
      "scope_fork expected a function (Unit -> IO A), got {action:?}"
    )));
  }
  let handle = FiberHandle {
    fiber: crate::runtime::fiber::Fiber::new(),
    action: Some(action),
  };
  let fiber_id = crate::runtime::global::register(handle);
  crate::runtime::global::with::<ScopeHandle, _>(scope_id, |scope| {
    scope.fiber_ids.lock().unwrap().push(fiber_id);
  })
  .ok_or_else(|| CoreEvalError::NativeArgError(format!("scope {scope_id} not found")))?;
  raw_io_wrap(natives, handle_value(fiber_id))
}

/// `scope_drop (s : Scope) : IO Unit` — cancels every fiber forked under
/// `s` that hasn't been awaited/cancelled yet. Mirrors
/// `eval::native::scope_drop`.
fn scope_drop(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let s = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("scope_drop needs 1 arg".into()))?;
  let scope_id = extract_handle_id(s)?;
  let handle = crate::runtime::global::take::<ScopeHandle>(scope_id)
    .ok_or_else(|| CoreEvalError::NativeArgError(format!("scope {scope_id} not found")))?;
  let fiber_ids = handle.fiber_ids.into_inner().unwrap();
  for fid in &fiber_ids {
    crate::runtime::global::with::<FiberHandle, _>(*fid, |h| h.fiber.cancel());
  }
  raw_io_wrap(natives, unit_value())
}

/// A host channel: a one-slot cell in the handle table. The host has no
/// concurrency (fibers are lazy thunks that run at await/poll), so a
/// blocking `put` would deadlock the interpreter. The degraded contract:
/// `put` stores into the slot, replacing a value that was never taken;
/// `take` on an empty channel is a loud eval error, never a made-up value
/// and never a hang. `tryTake` and a producer-then-await-then-take
/// sequence behave the same as the compiled backend.
struct HostChannel {
  slot: std::sync::Mutex<Option<Value>>,
}

/// `channel_new : RawIO (Channel A)` (`std/concurrent/channel.mo`).
fn channel_new(natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let id = crate::runtime::global::register(HostChannel {
    slot: std::sync::Mutex::new(None),
  });
  raw_io_wrap(natives, handle_value(id))
}

/// `channel_put (c : Channel A) (v : A) : RawIO Unit` — see `HostChannel`.
fn channel_put(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  if args.len() < 2 {
    return Err(CoreEvalError::NativeArgError(
      "channel_put needs 2 args".into(),
    ));
  }
  let id = extract_handle_id(&args[0])?;
  let value = args[1].clone();
  crate::runtime::global::with_mut::<HostChannel, _>(id, |c| {
    *c.slot.lock().unwrap() = Some(value);
  })
  .ok_or_else(|| CoreEvalError::NativeArgError(format!("channel handle {id} not found")))?;
  raw_io_wrap(natives, unit_value())
}

/// `channel_take (c : Channel A) : RawIO A` — an empty channel is an eval
/// error on the host (see `HostChannel`); the compiled runtime blocks.
fn channel_take(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let c = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("channel_take needs 1 arg".into()))?;
  let id = extract_handle_id(c)?;
  let taken =
    crate::runtime::global::with_mut::<HostChannel, _>(id, |c| c.slot.lock().unwrap().take())
      .ok_or_else(|| CoreEvalError::NativeArgError(format!("channel handle {id} not found")))?;
  match taken {
    Some(value) => raw_io_wrap(natives, value),
    None => Err(CoreEvalError::NativeArgError(
      "Channel.take: the Rust host has no concurrency, so a blocking take on an empty channel cannot make progress"
        .into(),
    )),
  }
}

/// `channel_try_take (c : Channel A) : RawIO (Option A)` — never blocks.
fn channel_try_take(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let c = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("channel_try_take needs 1 arg".into()))?;
  let id = extract_handle_id(c)?;
  let taken =
    crate::runtime::global::with_mut::<HostChannel, _>(id, |c| c.slot.lock().unwrap().take())
      .ok_or_else(|| CoreEvalError::NativeArgError(format!("channel handle {id} not found")))?;
  raw_io_wrap(natives, make_option(natives, taken)?)
}

/// `channel_take_any (chs : List (Channel A)) : RawIO (Option A)` -- the
/// `select` primitive (`std/src/concurrent/channel.mo`). The compiled
/// runtime parks until a value arrives; this host cannot park, so it
/// does one non-blocking scan of the list and answers `none` when every
/// channel is empty -- the host's documented lazy degradation, and the
/// reason no test asserts a BLOCKING select there. A value that is
/// already waiting is still found, which is every case the host corpus
/// exercises.
fn channel_take_any(args: &[Value], natives: &NativeTable) -> Result<Value, CoreEvalError> {
  let list = args
    .first()
    .ok_or_else(|| CoreEvalError::NativeArgError("channel_take_any needs 1 arg".into()))?;
  let mut cur = list.clone();
  loop {
    // `List.cons`/`List.empty` are read through `well_known` like every
    // other tag in this file, never a hardcoded number.
    let cons = require_ctor(natives.well_known.list_cons, "List.cons")?;
    let empty = require_ctor(natives.well_known.list_empty, "List.empty")?;
    match cur {
      Value::Con { tag, args } if tag == cons.tag => {
        if args.is_empty() {
          break;
        }
        let id = extract_handle_id(&args[0])?;
        let taken =
          crate::runtime::global::with_mut::<HostChannel, _>(id, |c| c.slot.lock().unwrap().take())
            .ok_or_else(|| {
              CoreEvalError::NativeArgError(format!("channel handle {id} not found"))
            })?;
        if let Some(value) = taken {
          return Ok(raw_io_wrap(natives, make_option(natives, Some(value))?)?);
        }
        let tail = args.get(1).cloned().ok_or_else(|| {
          CoreEvalError::NativeArgError("channel_take_any: malformed cons".into())
        })?;
        cur = tail;
      }
      Value::Con { tag, .. } if tag == empty.tag => break,
      other => {
        return Err(CoreEvalError::NativeArgError(format!(
          "channel_take_any: expected a List, got {other:?}"
        )));
      }
    }
  }
  Ok(raw_io_wrap(natives, make_option(natives, None)?)?)
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::core_ir::CoreIr;
  use crate::lower_core_ir::WellKnownCtors;

  // Tag numbers here are deliberately NOT the real prelude's declared
  // order (see `lower_core_ir.rs`'s `List`/`Option`/`Bool` doc comments
  // for what that real order actually is) -- every native op here reads
  // tags exclusively through `NativeTable::well_known`, never a hardcoded
  // number, so these tests would still pass under any tag assignment;
  // using different-looking numbers than the real ones is deliberate, to
  // prove that (a hardcoded "0"/"1" match happening to agree with the
  // real order wouldn't catch a bug where `exec_native` used a literal
  // instead of `well_known`).
  fn test_natives() -> NativeTable {
    NativeTable::new(
      vec![],
      vec![],
      WellKnownCtors {
        bool_true: Some(CtorTag { tag: 7, arity: 0 }),
        bool_false: Some(CtorTag { tag: 8, arity: 0 }),
        option_some: Some(CtorTag { tag: 5, arity: 1 }),
        option_none: Some(CtorTag { tag: 6, arity: 0 }),
        list_cons: Some(CtorTag { tag: 3, arity: 2 }),
        list_empty: Some(CtorTag { tag: 4, arity: 0 }),
        // Deliberately NOT tag 0: same rationale as the scrambled tags
        // above -- a native that hardcoded a literal instead of reading
        // `well_known` would still pass with the real numbering.
        array_mk: Some(CtorTag { tag: 9, arity: 0 }),
        raw_io_io: Some(CtorTag { tag: 11, arity: 1 }),
        io_mk: Some(CtorTag { tag: 12, arity: 1 }),
        result_ok: Some(CtorTag { tag: 9, arity: 1 }),
        result_err: Some(CtorTag { tag: 10, arity: 1 }),
        pair_pair: Some(CtorTag { tag: 13, arity: 2 }),
      },
    )
  }

  fn int(v: i64) -> Value {
    Value::Lit(IrLit::Num(v, NumSuffix::I64))
  }

  fn string(s: &str) -> Value {
    Value::Lit(IrLit::Str(s.into()))
  }

  fn float(v: f64, suffix: NumSuffix) -> Value {
    Value::Lit(IrLit::Float(crate::term::F64Wrap(v), suffix))
  }

  #[test]
  fn test_f64_f32_conversions_round_to_single_precision() {
    let narrowed = float_convert(&[float(0.1, NumSuffix::F64)], NumSuffix::F32).unwrap();
    assert!(
      matches!(narrowed, Value::Lit(IrLit::Float(f, NumSuffix::F32)) if f.0 == 0.1f32 as f64)
    );
    // An unrounded F32 payload (as a literal may carry) widens rounded.
    let widened = float_convert(&[float(0.1, NumSuffix::F32)], NumSuffix::F64).unwrap();
    assert!(matches!(widened, Value::Lit(IrLit::Float(f, NumSuffix::F64)) if f.0 == 0.1f32 as f64));
    let exact = float_convert(&[float(0.5, NumSuffix::F32)], NumSuffix::F64).unwrap();
    assert!(matches!(exact, Value::Lit(IrLit::Float(f, NumSuffix::F64)) if f.0 == 0.5));
  }

  /// Stdin reads must not read ahead: after one line or one byte, the
  /// rest must still be in the KERNEL, where `poll(2)` (tui's
  /// `term_ctl` op 3) and the next raw read can see it. A slot-0
  /// `stream_read` is one `read_fd_raw`, and `IO.read_line` is one
  /// 1-byte `stream_read` per byte (`FdStream.read_line_bounded`), so
  /// that is what the line read below does. A pipe stands in for fd 0.
  #[test]
  fn test_raw_fd_reads_leave_unread_bytes_pollable() {
    let mut fds = [0 as libc::c_int; 2];
    assert_eq!(unsafe { libc::pipe(fds.as_mut_ptr()) }, 0);
    let (rd, wr) = (fds[0], fds[1]);
    let input = b"ab\n\x1b[A";
    let wrote = unsafe { libc::write(wr, input.as_ptr().cast(), input.len()) };
    assert_eq!(wrote, input.len() as isize);

    let pending = |fd: libc::c_int| {
      let mut p = [libc::pollfd {
        fd,
        events: libc::POLLIN,
        revents: 0,
      }];
      unsafe { libc::poll(p.as_mut_ptr(), 1, 0) }
    };
    let read_line = |fd: libc::c_int| {
      let mut line = Vec::new();
      let mut byte = [0u8; 1];
      while read_fd_raw(fd, &mut byte).unwrap() == 1 && byte[0] != b'\n' {
        line.push(byte[0]);
      }
      line
    };

    assert_eq!(read_line(rd), b"ab".to_vec());
    let mut byte = [0u8; 1];
    assert_eq!(read_fd_raw(rd, &mut byte).unwrap(), 1);
    assert_eq!(byte[0], 0x1b);
    assert_eq!(
      pending(rd),
      1,
      "the rest of the escape sequence must stay pollable"
    );

    unsafe { libc::close(wr) };
    assert_eq!(read_line(rd), b"[A".to_vec());
    unsafe { libc::close(rd) };
  }

  #[test]
  fn test_int_add() {
    let natives = test_natives();
    let v = exec_native("i64_add", &[int(2), int(3)], &natives).unwrap();
    assert!(matches!(v, Value::Lit(IrLit::Num(5, _))));
  }

  #[test]
  fn test_int_sub_wraps_not_panics() {
    let natives = test_natives();
    let v = exec_native("i8_sub", &[int(i64::MIN), int(1)], &natives).unwrap();
    assert!(matches!(v, Value::Lit(IrLit::Num(_, _))));
  }

  #[test]
  fn test_int_div_by_zero_is_zero_not_a_panic() {
    let natives = test_natives();
    let v = exec_native("i64_div", &[int(10), int(0)], &natives).unwrap();
    assert!(matches!(v, Value::Lit(IrLit::Num(0, _))));
  }

  #[test]
  fn test_int_eq_uses_well_known_bool_tags_not_hardcoded_ones() {
    let natives = test_natives();
    let t = exec_native("i64_eq", &[int(1), int(1)], &natives).unwrap();
    assert!(matches!(t, Value::Con { tag: 7, ref args } if args.is_empty()));
    let f = exec_native("i64_eq", &[int(1), int(2)], &natives).unwrap();
    assert!(matches!(f, Value::Con { tag: 8, ref args } if args.is_empty()));
  }

  #[test]
  fn test_int_lt_gt() {
    let natives = test_natives();
    assert!(matches!(
      exec_native("i64_lt", &[int(1), int(2)], &natives).unwrap(),
      Value::Con { tag: 7, .. }
    ));
    assert!(matches!(
      exec_native("i64_gt", &[int(1), int(2)], &natives).unwrap(),
      Value::Con { tag: 8, .. }
    ));
  }

  #[test]
  fn test_u64_cmp_is_unsigned() {
    // u64::MAX (payload -1) vs 1: the unsigned order flips the signed
    // answer, so a regression back to the signed compare fails this.
    let natives = test_natives();
    assert!(matches!(
      exec_native("u64_lt", &[int(-1), int(1)], &natives).unwrap(),
      Value::Con { tag: 8, .. }
    ));
    assert!(matches!(
      exec_native("u64_gt", &[int(-1), int(1)], &natives).unwrap(),
      Value::Con { tag: 7, .. }
    ));
  }

  #[test]
  fn test_float_arithmetic_and_cmp() {
    let natives = test_natives();
    let f = |v: f64| Value::Lit(IrLit::Float(crate::term::F64Wrap(v), NumSuffix::F64));
    let sum = exec_native("f64_add", &[f(1.5), f(2.5)], &natives).unwrap();
    assert!(matches!(sum, Value::Lit(IrLit::Float(v, _)) if v.0 == 4.0));
    let eq = exec_native("f64_eq", &[f(1.0), f(1.0)], &natives).unwrap();
    assert!(matches!(eq, Value::Con { tag: 7, .. }));
  }

  #[test]
  fn test_string_eq_concat_length() {
    let natives = test_natives();
    assert!(matches!(
      exec_native("string_eq", &[string("hi"), string("hi")], &natives).unwrap(),
      Value::Con { tag: 7, .. }
    ));
    let cat = exec_native("string_concat", &[string("foo"), string("bar")], &natives).unwrap();
    assert!(matches!(cat, Value::Lit(IrLit::Str(ref s)) if s == "foobar"));
    let len = exec_native("string_length", &[string("hello")], &natives).unwrap();
    assert!(matches!(len, Value::Lit(IrLit::Num(5, _))));
  }

  #[test]
  fn test_string_lt_gt_match_byte_lexicographic_order() {
    let natives = test_natives();
    assert!(matches!(
      exec_native("string_lt", &[string("abc"), string("abd")], &natives).unwrap(),
      Value::Con { tag: 7, .. }
    ));
    assert!(matches!(
      exec_native("string_lt", &[string("abd"), string("abc")], &natives).unwrap(),
      Value::Con { tag: 8, .. }
    ));
    assert!(matches!(
      exec_native("string_gt", &[string("abd"), string("abc")], &natives).unwrap(),
      Value::Con { tag: 7, .. }
    ));
    assert!(matches!(
      exec_native("string_gt", &[string("abc"), string("abc")], &natives).unwrap(),
      Value::Con { tag: 8, .. }
    ));
    // Shorter-is-less when one is a prefix of the other, matching
    // `bytes_lt`'s `empty`/`cons` case split exactly.
    assert!(matches!(
      exec_native("string_lt", &[string("ab"), string("abc")], &natives).unwrap(),
      Value::Con { tag: 7, .. }
    ));
  }

  #[test]
  fn test_string_hash_matches_djb2_seed_5381() {
    let natives = test_natives();
    // djb2 of the empty string is just the seed.
    let empty = exec_native("string_hash", &[string("")], &natives).unwrap();
    assert!(matches!(
      empty,
      Value::Lit(IrLit::Num(5381, NumSuffix::U64))
    ));
    // djb2("a") = 5381*33 + 'a' (97) = 177670.
    let a = exec_native("string_hash", &[string("a")], &natives).unwrap();
    assert!(matches!(a, Value::Lit(IrLit::Num(177_670, NumSuffix::U64))));
  }

  #[test]
  fn test_string_slice_and_drop() {
    let natives = test_natives();
    let sliced = exec_native("string_slice", &[string("hello"), int(1), int(3)], &natives).unwrap();
    assert!(matches!(sliced, Value::Lit(IrLit::Str(ref s)) if s == "ell"));
    let dropped = exec_native("string_drop", &[int(2), string("hello")], &natives).unwrap();
    assert!(matches!(dropped, Value::Lit(IrLit::Str(ref s)) if s == "llo"));
  }

  #[test]
  fn test_string_slice_and_drop_on_non_char_boundary_does_not_panic() {
    // "héllo": h(byte 0), é(bytes 1-2), l(3), l(4), o(5) -- byte offset 2
    // sits mid-'é'. `&str`'s own `[..]` indexing panics on this; both
    // ops must instead fall back to their existing out-of-range
    // tolerance (empty string) rather than crash the evaluator.
    let natives = test_natives();
    let sliced = exec_native("string_slice", &[string("héllo"), int(2), int(2)], &natives).unwrap();
    assert!(matches!(sliced, Value::Lit(IrLit::Str(ref s)) if s.is_empty()));
    let dropped = exec_native("string_drop", &[int(2), string("héllo")], &natives).unwrap();
    assert!(matches!(dropped, Value::Lit(IrLit::Str(ref s)) if s.is_empty()));
  }

  #[test]
  fn test_int_to_string() {
    let natives = test_natives();
    let v = exec_native("i64_to_string", &[int(42)], &natives).unwrap();
    assert!(matches!(v, Value::Lit(IrLit::Str(ref s)) if s == "42"));
  }

  #[test]
  fn test_string_get_in_range_and_out_of_range() {
    let natives = test_natives();
    let some = exec_native("string_get", &[string("ab"), int(0)], &natives).unwrap();
    assert!(matches!(some, Value::Con { tag: 5, ref args } if args.len() == 1));
    let none = exec_native("string_get", &[string("ab"), int(5)], &natives).unwrap();
    assert!(matches!(none, Value::Con { tag: 6, ref args } if args.is_empty()));
  }

  #[test]
  fn test_string_to_list_and_from_list_roundtrip() {
    let natives = test_natives();
    let list = exec_native("string_to_list", &[string("hi")], &natives).unwrap();
    // "hi" -> cons(h, cons(i, empty)) -- two cons cells (tag 3) wrapping
    // one empty (tag 4).
    let Value::Con {
      tag: 3,
      args: ref outer,
    } = list
    else {
      panic!("expected an outer List.cons cell, got {list:?}")
    };
    assert_eq!(outer.len(), 2);
    let back = exec_native("string_from_list", std::slice::from_ref(&list), &natives).unwrap();
    assert!(matches!(back, Value::Lit(IrLit::Str(ref s)) if s == "hi"));
  }

  #[test]
  fn test_unknown_native_errors() {
    let natives = test_natives();
    let err = exec_native("totally_made_up_native", &[], &natives).unwrap_err();
    assert!(matches!(err, CoreEvalError::NativeArgError(_)));
  }

  #[test]
  fn test_missing_well_known_ctor_errors_instead_of_panicking() {
    let natives = NativeTable::new(vec![], vec![], WellKnownCtors::default());
    let err = exec_native("i64_eq", &[int(1), int(1)], &natives).unwrap_err();
    assert!(matches!(
      err,
      CoreEvalError::MissingWellKnownCtor("Bool.true")
    ));
  }

  // --- poll_fiber (`std/concurrent/fiber.mo`) ------------------------
  // The compiled backend's side of these corners runs under its own
  // runner (`std/concurrent/poll_test.mo`); these pin the HOST's contract
  // in isolation, where an eval error is an assertion rather than a
  // doomed `#[test]`.

  /// A `Unit -> IO I64` closure whose body is the two-layer
  /// `IO.mk (RawIO.io 42)` box — the shape `fork_io`'s action returns on
  /// the host, built with `test_natives`' scrambled tags so the peeled
  /// payload is proven to come from the well-known resolution and not a
  /// lucky default. `Env::nil()` is right: the body binds nothing.
  fn io_box_action() -> Value {
    let natives = test_natives();
    let mk = natives.well_known.io_mk.unwrap();
    let raw = natives.well_known.raw_io_io.unwrap();
    Value::Closure {
      body: std::sync::Arc::new(crate::core_ir::con(
        mk.tag,
        mk.arity,
        vec![crate::core_ir::con(
          raw.tag,
          raw.arity,
          vec![CoreIr::Lit(IrLit::Num(42, NumSuffix::I64))],
        )],
      )),
      env: crate::core_value::Env::nil(),
    }
  }

  /// Extract the opaque handle id out of `fork_io`'s `RawIO.io <handle>`
  /// result, through the well-known tag. The native is `RawIO`-declared:
  /// the outer `IO.mk` is added by the `.mo` wrapper `forkIO`
  /// (`std/concurrent/fiber.mo`), which these direct-`exec_native` tests
  /// bypass.
  fn handle_id_of(v: Value) -> u64 {
    let natives = test_natives();
    let raw = natives.well_known.raw_io_io.unwrap();
    let Value::Con { tag, args } = v else {
      panic!("expected the RawIO.io wrapper, got {v:?}")
    };
    assert_eq!(tag, raw.tag);
    let payload = args.first().cloned().unwrap();
    let Value::Lit(IrLit::Num(n, _)) = payload else {
      panic!("expected the opaque handle number, got {payload:?}")
    };
    n as u64
  }

  #[test]
  fn test_poll_fiber_runs_the_deferred_action() {
    let natives = test_natives();
    let globals = crate::core_value::GlobalTable::new(vec![]);
    let mut cache = crate::core_value::GlobalCache::new(0);
    let fh = fork_io(&[io_box_action()], &natives).unwrap();
    let id = handle_id_of(fh);

    // The degraded contract: there is no `none` here — asking IS doing
    // on the lazy host. The answer is `some (ok 42)` inside the one
    // `RawIO.io` layer a raw native returns.
    let polled = poll_fiber(&[handle_value(id)], &globals, &natives, &mut cache).unwrap();
    let answer = some_answer(&natives, polled);
    let ok = natives.well_known.result_ok.unwrap();
    let Value::Con { tag, ref args } = answer else {
      panic!("expected the Result wrapper, got {answer:?}")
    };
    assert_eq!(tag, ok.tag);
    let payload = args.first().cloned().unwrap();
    assert!(matches!(payload, Value::Lit(IrLit::Num(42, _))));

    // poll consumed the handle (`global::take`, like await's): the
    // double-consumer is structurally gone from the registry.
    assert!(crate::runtime::global::take::<FiberHandle>(id).is_none());
  }

  #[test]
  fn test_await_after_poll_errors_not_found() {
    let natives = test_natives();
    let globals = crate::core_value::GlobalTable::new(vec![]);
    let mut cache = crate::core_value::GlobalCache::new(0);
    let fh = fork_io(&[io_box_action()], &natives).unwrap();
    let id = handle_id_of(fh);
    poll_fiber(&[handle_value(id)], &globals, &natives, &mut cache).unwrap();
    let err = await_fiber(&[handle_value(id)], &globals, &natives, &mut cache).unwrap_err();
    assert!(
      matches!(err, CoreEvalError::NativeArgError(msg) if msg.contains(&format!("fiber handle {id} not found")))
    );
  }

  /// Peel `RawIO.io (some x)`, checking both tags, and return `x`.
  fn some_answer(natives: &NativeTable, v: Value) -> Value {
    let raw = natives.well_known.raw_io_io.unwrap();
    let some = natives.well_known.option_some.unwrap();
    let Value::Con { tag, ref args } = v else {
      panic!("expected the RawIO.io wrapper, got {v:?}")
    };
    assert_eq!(tag, raw.tag);
    let opt = args.first().cloned().unwrap();
    let Value::Con { tag, ref args } = opt else {
      panic!("expected the Option wrapper, got {opt:?}")
    };
    assert_eq!(tag, some.tag);
    args.first().cloned().unwrap()
  }

  /// `view_copy` is the REFERENCE SEMANTICS for view-types P2: the
  /// payload and the SAME handle travel as one `Pair`, because the `.mo`
  /// wrapper is linear and may not use the handle twice. The self-hosted
  /// compiler's fused `let` (`try_compile_view_bind_db`,
  /// `codegen/src/emit.mo`) relies on exactly this pairing: it
  /// reads the payload with `monad_view_payload` and passes the input
  /// handle through instead of returning both, so `view_copy_impl` and
  /// `view_set_impl` must keep returning the word they were given. This
  /// pins the evaluator half; `view_ir_tests.mo` pins the compiled half.
  ///
  /// The accessors are PURE (`init/src/view.mo`): the handle IS the value,
  /// with no `RawIO.io` wrapper to peel.
  #[test]
  fn test_view_copy_keeps_payload_and_same_handle() {
    let natives = test_natives();
    let pair_ctor = require_ctor(natives.well_known.pair_pair, "Pair.pair").unwrap();

    let created = view_new(&[int(41)], &natives).unwrap();
    let handle = extract_handle_id(&created).unwrap();

    let read = view_copy(&[handle_value(handle)], &natives).unwrap();
    let Value::Con { tag, ref args } = read else {
      panic!("view_copy did not return a Pair: {read:?}")
    };
    assert_eq!(tag, pair_ctor.tag);
    assert!(matches!(args.first(), Some(Value::Lit(IrLit::Num(41, _)))));
    assert_eq!(extract_handle_id(&args[1]).unwrap(), handle);

    // The same-word invariant the fused `get`/`set` lowerings rely on.
    let written = view_set(&[handle_value(handle), int(7)], &natives).unwrap();
    assert_eq!(extract_handle_id(&written).unwrap(), handle);
  }

  /// `view_read` is `View.scope`'s shape minus the `Cell` and minus the
  /// `RawIO`: it applies its continuation to the payload and returns the
  /// continuation's result BARE, where `view_scope` wraps it with
  /// `raw_io_wrap`. That difference is the whole reason the reader exists —
  /// a `Shared` over a non-`Copy` payload needs a plain `B` back, not an
  /// `IO B` — so a silent regression to the wrapping form would change
  /// every caller's type.
  #[test]
  fn test_view_read_returns_the_continuation_result_bare() {
    let natives = test_natives();
    let globals = crate::core_value::GlobalTable::new(vec![]);
    let mut cache = crate::core_value::GlobalCache::new(0);

    let created = view_new(&[int(41)], &natives).unwrap();
    let handle = extract_handle_id(&created).unwrap();

    // `fn x => 42` over whatever the view names: the body ignores its
    // binder and answers a literal, so the returned value can only be the
    // continuation's result. If `view_read` wrapped it as `RawIO.io 42` the
    // assertion below would see a `Con`, not a `Lit`.
    let f = Value::Closure {
      body: std::sync::Arc::new(CoreIr::Lit(IrLit::Num(42, NumSuffix::I64))),
      env: crate::core_value::Env::nil(),
    };

    let out = view_read(&[handle_value(handle), f], &globals, &natives, &mut cache).unwrap();
    assert!(
      matches!(out, Value::Lit(IrLit::Num(42, _))),
      "view_read must return the bare continuation result, got {out:?}"
    );
  }

  /// `view_map` applies its function to the payload and wraps the result in
  /// a FRESH cell, returning the new cell's handle. The original cell is
  /// untouched. This is the sound replacement for `view_read`'s elimination
  /// shape -- the result is a `View B`, never a bare `B`. See
  /// plans/type-system/view-read-map.md.
  #[test]
  fn test_view_map_wraps_result_in_fresh_cell() {
    let natives = test_natives();
    let globals = crate::core_value::GlobalTable::new(vec![]);
    let mut cache = crate::core_value::GlobalCache::new(0);

    let created = view_new(&[int(41)], &natives).unwrap();
    let handle = extract_handle_id(&created).unwrap();

    // `fn x => 42`: the body ignores its binder and answers a literal.
    let f = Value::Closure {
      body: std::sync::Arc::new(CoreIr::Lit(IrLit::Num(42, NumSuffix::I64))),
      env: crate::core_value::Env::nil(),
    };

    let mapped = view_map(&[handle_value(handle), f], &globals, &natives, &mut cache).unwrap();
    let mapped_handle = extract_handle_id(&mapped).unwrap();

    // The result is a DIFFERENT handle (fresh cell), not the input handle.
    assert_ne!(
      mapped_handle, handle,
      "view_map must allocate a fresh cell, not return the input handle"
    );

    // The fresh cell holds the result (42), readable via `view_copy`.
    let read = view_copy(&[handle_value(mapped_handle)], &natives).unwrap();
    let pair_ctor = require_ctor(natives.well_known.pair_pair, "Pair.pair").unwrap();
    match read {
      Value::Con {
        tag,
        args: ref args,
      } => {
        assert_eq!(tag, pair_ctor.tag);
        assert!(
          matches!(args.first(), Some(Value::Lit(IrLit::Num(42, _)))),
          "fresh cell must hold the mapped result 42"
        );
      }
      _ => panic!("view_copy on mapped cell did not return a Pair: {read:?}"),
    }

    // The ORIGINAL cell is untouched -- it still holds 41.
    let original = view_copy(&[handle_value(handle)], &natives).unwrap();
    match original {
      Value::Con {
        tag: orig_tag,
        args: ref orig_args,
      } => {
        assert_eq!(orig_tag, pair_ctor.tag);
        assert!(
          matches!(orig_args.first(), Some(Value::Lit(IrLit::Num(41, _)))),
          "original cell must still hold 41"
        );
      }
      _ => panic!("view_copy on original cell did not return a Pair: {original:?}"),
    }
  }

  #[test]
  fn test_poll_after_cancel_answers_err_cancelled() {
    let natives = test_natives();
    let globals = crate::core_value::GlobalTable::new(vec![]);
    let mut cache = crate::core_value::GlobalCache::new(0);
    let fh = fork_io(&[io_box_action()], &natives).unwrap();
    let id = handle_id_of(fh);
    // cancel keeps the handle registered (`with`, not `take`), so the
    // poll reaches it and answers `some (err 1)`, as await would.
    cancel_fiber(&[handle_value(id)], &natives).unwrap();
    let polled = poll_fiber(&[handle_value(id)], &globals, &natives, &mut cache).unwrap();
    let answer = some_answer(&natives, polled);
    let err = natives.well_known.result_err.unwrap();
    let Value::Con { tag, ref args } = answer else {
      panic!("expected the Result wrapper, got {answer:?}")
    };
    assert_eq!(tag, err.tag);
    assert!(matches!(args.first(), Some(Value::Lit(IrLit::Num(1, _)))));
  }
}
