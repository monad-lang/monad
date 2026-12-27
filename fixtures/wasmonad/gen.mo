/// Regenerates the committed `.wasm` fixtures in this directory.
///
/// `wat2wasm`/`wasm-tools` are absent in this environment, so each fixture is
/// hand-assembled here through wasmonad's own byte assembler (`asm.mo`) --
/// the same helpers the decoder tests use. Run from the repo root:
///
///     monad run fixtures/wasmonad/gen.mo
///
/// `scripts/check-wasmonad.sh` pairs every fixture with the Node oracle
/// (`motes/wasmonad/oracle/check.mjs`); `README.md` here records the
/// per-fixture expectation table.
#![mote { name := "wasmonad_fixtures", deps := [wasmonad] }]

use std::list {}
use std::io {IO.write_file_bytes}
use std::path {Path}

use wasmonad::asm {
    wv_magic, wv_section, wv_vec, wv_asm_uleb, wv_asm_sleb, wv_name, wv_bytes1,
    wv_op, wv_functype, wv_body, wv_module, wv_cat, wv_concat, wv_bt_i32, wv_bt_i64,
}

/// `i32.const n`.
def wfx_iconst (n : I64) : List U8 := wv_cat (wv_op 0x41i64) (wv_asm_sleb n)

/// `i64.const n`.
def wfx_lconst (n : I64) : List U8 := wv_cat (wv_op 0x42i64) (wv_asm_sleb n)

/// `local.get i`.
def wfx_lget (i : I64) : List U8 := wv_cat (wv_op 0x20i64) (wv_asm_uleb i)

/// `call f`.
def wfx_call (f : I64) : List U8 := wv_cat (wv_op 0x10i64) (wv_asm_uleb f)

/// An export entry: name, kind byte (0x00 = func), index.
def wfx_export (name : String) (index : I64) : List U8 :=
    wv_concat [wv_name name, wv_bytes1 0i64, wv_asm_uleb index]

/// The `() -> i32` type section shared by the single-function fixtures.
def wfx_type_sec_i32 : List U8 :=
    wv_section 1i64 (wv_vec [wv_functype List.empty [wv_bt_i32]])

/// A function section declaring one function of type 0.
def wfx_func_sec_one : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64])

/// An export section exporting function `index` as "main".
def wfx_export_main (index : I64) : List U8 :=
    wv_section 7i64 (wv_vec [wfx_export "main" index])

/// A code section from already-encoded bodies.
def wfx_code_sec (bodies : List (List U8)) : List U8 :=
    wv_section 10i64 (wv_vec bodies)

/// `() -> i32` returning 42. The smoke fixture: decode, validate, invoke.
def wfx_fixture_const_i32 : List U8 :=
    let body : List U8 := wv_body List.empty (wfx_iconst 42i64) in
    wv_module [wfx_type_sec_i32, wfx_func_sec_one, wfx_export_main 0i64, wfx_code_sec [body]]

/// `() -> i32` computing 20 + 22 through `i32.add`.
def wfx_fixture_add : List U8 :=
    let body : List U8 := wv_body List.empty
        (wv_concat [wfx_iconst 20i64, wfx_iconst 22i64, wv_op 0x6Ai64]) in
    wv_module [wfx_type_sec_i32, wfx_func_sec_one, wfx_export_main 0i64, wfx_code_sec [body]]

/// `fib(10) = 55` through a recursive helper and an `if`/`else` result.
/// Function 0 is `fib (i32) -> i32` (exported as "fib" so the bench can call
/// it with arguments); function 1 is the exported `main`.
def wfx_fixture_fib : List U8 :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [
        wv_functype [wv_bt_i32] [wv_bt_i32],
        wv_functype List.empty [wv_bt_i32],
    ]) in
    let func_sec : List U8 :=
        wv_section 3i64 (wv_vec [wv_asm_uleb 0i64, wv_asm_uleb 1i64]) in
    let export_sec : List U8 := wv_section 7i64 (wv_vec [
        wfx_export "fib" 0i64,
        wfx_export "main" 1i64,
    ]) in
    let fib_code : List U8 := wv_concat [
        wfx_lget 0i64, wfx_iconst 2i64, wv_op 0x48i64, // n < 2 (i32.lt_s)
        wv_op 0x04i64, wv_bt_i32, // if (result i32)
        wfx_lget 0i64,
        wv_op 0x05i64, // else
        wfx_lget 0i64, wfx_iconst 1i64, wv_op 0x6Bi64, wfx_call 0i64,
        wfx_lget 0i64, wfx_iconst 2i64, wv_op 0x6Bi64, wfx_call 0i64,
        wv_op 0x6Ai64, // i32.add
        wv_op 0x0Bi64, // end if
    ] in
    let main_code : List U8 := wv_concat [wfx_iconst 10i64, wfx_call 0i64] in
    wv_module [type_sec, func_sec, export_sec,
        wfx_code_sec [wv_body List.empty fib_code, wv_body List.empty main_code]]

/// `spin (i32) -> i32`: a `block`/`loop` that decrements its argument to
/// zero and returns it -- the raw step-loop workload. `main` runs
/// `spin(1000)` and returns its result (0).
def wfx_fixture_spin : List U8 :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [
        wv_functype [wv_bt_i32] [wv_bt_i32],
        wv_functype List.empty [wv_bt_i32],
    ]) in
    let func_sec : List U8 :=
        wv_section 3i64 (wv_vec [wv_asm_uleb 0i64, wv_asm_uleb 1i64]) in
    let export_sec : List U8 := wv_section 7i64 (wv_vec [
        wfx_export "spin" 0i64,
        wfx_export "main" 1i64,
    ]) in
    let spin_code : List U8 := wv_concat [
        wv_op 0x02i64, wv_bt_i32, // block (result i32)
        wv_op 0x03i64, wv_bytes1 0x40i64, // loop (void)
        wfx_lget 0i64, wfx_lget 0i64, wv_op 0x45i64, // n, n == 0 (i32.eqz)
        wv_op 0x0Di64, wv_asm_uleb 1i64, // br_if 1 (exit block, carrying n)
        wfx_iconst 1i64, wv_op 0x6Bi64, // n - 1
        wv_op 0x21i64, wv_asm_uleb 0i64, // local.set 0
        wv_op 0x0Ci64, wv_asm_uleb 0i64, // br 0 (continue loop)
        wv_op 0x0Bi64, // end loop
        wfx_iconst 0i64, // fallthrough (never taken)
        wv_op 0x0Bi64, // end block
    ] in
    let main_code : List U8 := wv_concat [wfx_iconst 1000i64, wfx_call 0i64] in
    wv_module [type_sec, func_sec, export_sec,
        wfx_code_sec [wv_body List.empty spin_code, wv_body List.empty main_code]]

/// One page of memory with an active data segment holding the byte 42;
/// `main` returns it through `i32.load8_u`. Sections in ascending id order
/// (code 10 before data 11).
def wfx_fixture_memory_data : List U8 :=
    let mem_sec : List U8 := wv_section 5i64
        (wv_vec [wv_concat [wv_bytes1 0i64, wv_asm_uleb 1i64]]) in
    let segment : List U8 := wv_concat [
        wv_bytes1 0i64, // active, memory 0
        wfx_iconst 0i64, wv_op 0x0Bi64, // offset expr
        wv_asm_uleb 1i64, wv_bytes1 0x2Ai64, // one byte: 42
    ] in
    let data_sec : List U8 := wv_section 11i64 (wv_vec [segment]) in
    let body : List U8 := wv_body List.empty (wv_concat [
        wfx_iconst 0i64,
        wv_op 0x2Di64, wv_bytes1 0i64, wv_bytes1 0i64, // i32.load8_u align=0 offset=0
    ]) in
    wv_module [wfx_type_sec_i32, wfx_func_sec_one, mem_sec, wfx_export_main 0i64,
        wfx_code_sec [body], data_sec]

/// Declared `() -> i32` but the body leaves an `i64` on the stack: a
/// validation error, not a decode error.
def wfx_fixture_invalid_result : List U8 :=
    let body : List U8 := wv_body List.empty (wfx_lconst 1i64) in
    wv_module [wfx_type_sec_i32, wfx_func_sec_one, wfx_export_main 0i64, wfx_code_sec [body]]

/// A type-section header declaring 10 payload bytes with only 2 present:
/// a decode error.
def wfx_fixture_truncated : List U8 :=
    wv_cat wv_magic (wv_concat [wv_bytes1 1i64, wv_bytes1 10i64, wv_bytes1 0x60i64, wv_bytes1 0i64])

/// `() -> i32` dividing by zero: a valid module whose execution traps.
def wfx_fixture_div_zero : List U8 :=
    let body : List U8 := wv_body List.empty
        (wv_concat [wfx_iconst 1i64, wfx_iconst 0i64, wv_op 0x6Di64]) in
    wv_module [wfx_type_sec_i32, wfx_func_sec_one, wfx_export_main 0i64, wfx_code_sec [body]]

def wfx_write_to (p : Path) (bytes : List U8) : IO Bool := do {
    let res <- IO.write_file_bytes p bytes;
    match res {
        Result.err _ => IO.pure false,
        Result.ok _ => IO.pure true,
    }
}

def wfx_write (name : String) (bytes : List U8) : IO Bool :=
    match Path.of (String.concat "fixtures/wasmonad/" name) {
        Result.err _ => IO.pure false,
        Result.ok p => wfx_write_to p bytes,
    }

pub def main (args : List String) : IO I64 := do {
    let a <- wfx_write "const_i32.wasm" wfx_fixture_const_i32;
    let b <- wfx_write "add.wasm" wfx_fixture_add;
    let c <- wfx_write "fib.wasm" wfx_fixture_fib;
    let d <- wfx_write "memory_data.wasm" wfx_fixture_memory_data;
    let e <- wfx_write "invalid_result.wasm" wfx_fixture_invalid_result;
    let f <- wfx_write "truncated.wasm" wfx_fixture_truncated;
    let g <- wfx_write "div_zero.wasm" wfx_fixture_div_zero;
    let h <- wfx_write "spin.wasm" wfx_fixture_spin;
    if Bool.and a (Bool.and b (Bool.and c (Bool.and d (Bool.and e (Bool.and f (Bool.and g h))))))
    then IO.pure 0i64
    else IO.pure 1i64
}
