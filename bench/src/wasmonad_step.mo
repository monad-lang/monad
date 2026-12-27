/// The wasmonad step-loop workloads (plans/library-ideas/wasmonad.md): the
/// raw dispatch loop (`spin`) and recursive `fib`, both loaded from the
/// committed fixtures in `fixtures/wasmonad/` and run through the library
/// API, so the same file measures any revision of the mote.
///
/// Gated on MONAD_BENCH=1, as `regex_bench.mo` is. Run from the repo root:
///
/// ```text
/// MONAD_BENCH=1 monad test bench/src/wasmonad_step.mo
/// ```
use std::bench {Bench.now}
use std::io {IO.read_file_bytes, IO.get_env, IO.println}
use std::path {Path}

use wasmonad::types {WvModule, WvVal}
use wasmonad::module {wv_decode_module}
use wasmonad::validate {wv_validate_module}
use wasmonad::store {WvInstance, wv_instantiate}
use wasmonad::host {WvHostConfig}
use wasmonad::exec {wv_run_export}

def wbs_enabled : IO Bool := do {
    let v <- IO.get_env "MONAD_BENCH";
    return (match v { Option.some _ => true, Option.none => false })
}

def wbs_decode (bytes : List U8) : Option WvModule :=
    match wv_decode_module bytes {
        Result.err _ => Option.none,
        Result.ok m => Option.some m,
    }

/// Validate a module. Validate-then-use needs `m` twice and `WvModule` is
/// not `Copy` -- the same shape the runner's `wv_run_bytes` carries under
/// the mote's affine warn window.
def wbs_validate (m : WvModule) : Option WvModule :=
    match wv_validate_module m {
        Result.err _ => Option.none,
        Result.ok _ => Option.some m,
    }

def wbs_instantiate (m : WvModule) : Option WvInstance :=
    match wv_instantiate WvHostConfig.wv_host_deny m {
        Result.err _ => Option.none,
        Result.ok inst => Option.some inst,
    }

/// Decode, validate and instantiate a fixture's bytes. Each stage is its own
/// def: nesting the matches would put different result types inside one
/// another, which the checker cannot handle.
def wbs_prepare (bytes : List U8) : Option WvInstance :=
    match wbs_decode bytes {
        Option.none => Option.none,
        Option.some m =>
            match wbs_validate m {
                Option.none => Option.none,
                Option.some v => wbs_instantiate v,
            },
    }

def wbs_load_path (p : Path) : IO (Option WvInstance) := do {
    let res <- IO.read_file_bytes p;
    match res {
        Result.err _ => IO.pure Option.none,
        Result.ok bytes => IO.pure (wbs_prepare bytes),
    }
}

def wbs_load (name : String) : IO (Option WvInstance) :=
    match Path.of (String.concat "fixtures/wasmonad/" name) {
        Result.err _ => IO.pure Option.none,
        Result.ok p => wbs_load_path p,
    }

/// One invocation of `export` with a single i32 argument, timed. The instance
/// is moved into the call exactly once.
def wbs_time (label : String) (inst : WvInstance) (export : String) (arg : I64) (fuel : I64) : IO Unit := do {
    let t0 <- Bench.now;
    let r <- IO.pure (wv_run_export inst export [WvVal.wv_val_i32 arg] fuel);
    let t1 <- Bench.now;
    match r {
        Result.err _ => IO.println (String.concat label ": run failed"),
        Result.ok result =>
            match result {
                { fuel_left, .. } =>
                    let ms : I64 := I64.sub t1 t0 in
                    let steps : I64 := I64.sub fuel fuel_left in
                    let per_s : I64 :=
                        I64.div (I64.mul steps 1000i64) (if I64.gt ms 0i64 then ms else 1i64) in
                    IO.println (String.concat_list [
                        label, ": ", I64.to_string ms, " ms, ",
                        I64.to_string steps, " steps (",
                        I64.to_string per_s, " steps/s)",
                    ])
            },
    }
}

/// The fuel budget every workload runs with.
def wbs_fuel : I64 := 100000000i64

/// Run one workload, failing the bench when its fixture would not load.
def wbs_run_workload (label : String) (opt : Option WvInstance) (export : String) (arg : I64) : IO Bool :=
    match opt {
        Option.none => do {
            IO.println (String.concat label ": fixture failed to load");
            IO.pure false
        },
        Option.some inst => do {
            wbs_time label inst export arg wbs_fuel;
            IO.pure true
        },
    }

#[test]
def bench_wasmonad_step : IO Bool := do {
    let on <- wbs_enabled;
    if Bool.not on then return true
    else do {
        let spin_opt <- wbs_load "spin.wasm";
        let fib_opt <- wbs_load "fib.wasm";
        let a <- wbs_run_workload "spin(500000)" spin_opt "spin" 500000i64;
        let b <- wbs_run_workload "fib(24)" fib_opt "fib" 24i64;
        return (Bool.and a b)
    }
}
