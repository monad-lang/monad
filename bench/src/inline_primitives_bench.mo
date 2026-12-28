/// M0/M1 measurement for the allocation-free primitives plan
/// (plans/implementations/2026-12-26-inline-primitives-and-static-dispatch.md):
/// the class-operator spelling against the direct pub primitives M1 exported.
///
/// One F64 accumulate loop, two spellings, identical operation order:
///   class_ops_loop:  `acc + 1.5 * 2.0 - 0.25` -- per iteration the emitted IR
///                    holds 3 `__Dict_*_F64()` constructions (each an
///                    alloc_closure + alloc_constructor) and 3 `H*_A_A_A_*`
///                    dispatches; count them with scripts/count-dict-allocs.sh
///                    on a build of this shape.
///   direct_ops_loop: `F64.sub (F64.add acc (F64.mul 1.5 2.0)) 0.25` -- per
///                    iteration 3 direct `init.number::F64.*` calls and zero
///                    dictionary/closure symbols in the emitted IR.
///
/// Gated on MONAD_BENCH=1 (view_bench.mo's rule): scripts/check-monad-tests.sh
/// sweeps every test under bench/, and an ungated run must return true
/// without measuring. Record numbers in this comment, not in a result file.
///
/// Run from the repository root:
///   MONAD_BENCH=1 monad test bench/src/inline_primitives_bench.mo
///
/// **Result (2026-12-26, this host, nightly 2e51d35 building the checkout,
/// 5M iterations x 3 F64 ops, minima of three runs; the host was running CI
/// jobs concurrently, so treat absolute ms as noisy and the ratio as the
/// signal).**
///   class ops:    5688 ms   (~379 ns/op)
///   direct prims:   37 ms   (~2.5 ns/op)
///   ratio ~150x on this shape -- the plan's forge raster measured 3.8x
///   because other per-pixel work dilutes the per-op tax there. Checksum
///   13750000 both arms (5M x 2.75), so the fast arm is not fast-but-wrong.
use std::bench {Bench.now}
open IO {get_env, println}

#[partial]
def class_ops_loop (n : I64) (acc : F64) : F64 :=
    if I64.lt n 1
    then acc
    else class_ops_loop (I64.sub n 1) (acc + 1.5 * 2.0 - 0.25)

#[partial]
def direct_ops_loop (n : I64) (acc : F64) : F64 :=
    if I64.lt n 1
    then acc
    else direct_ops_loop (I64.sub n 1) (F64.sub (F64.add acc (F64.mul 1.5 2.0)) 0.25)

/// M3/A2 leg: the same accumulate body as a small helper called per
/// iteration. With MONAD_INLINE unset this is one direct call per iteration
/// (the emitter's existing static-call path -- plan A1, already present);
/// with MONAD_INLINE=1 the helper's body embeds at the call site and the
/// call disappears. Compare this arm across the two runs.
#[inline]
def accumulate_step (acc : F64) : F64 := F64.sub (F64.add acc (F64.mul 1.5 2.0)) 0.25

#[partial]
def inline_helper_loop (n : I64) (acc : F64) : F64 :=
    if I64.lt n 1
    then acc
    else inline_helper_loop (I64.sub n 1) (accumulate_step acc)

def bench_enabled : IO Bool := do {
    let v <- get_env "MONAD_BENCH";
    return (match v { Option.some _ => true, Option.none => false })
}

def ms (label : String) (elapsed : I64) : IO Unit :=
    println (String.concat label (String.concat (I64.to_string elapsed) " ms"))

#[test]
def bench_class_ops_against_direct_prims : IO Bool := do {
    let on <- bench_enabled;
    if Bool.not on then return true
    else do {
        let n : I64 := 5000000;
        let t0 <- Bench.now;
        let a := class_ops_loop n 0.0;
        let t1 <- Bench.now;
        let t2 <- Bench.now;
        let b := direct_ops_loop n 0.0;
        let t3 <- Bench.now;
        let t4 <- Bench.now;
        let c := inline_helper_loop n 0.0;
        let t5 <- Bench.now;
        let _ <- ms "class ops:    " (I64.sub t1 t0);
        let _ <- ms "direct prims: " (I64.sub t3 t2);
        let _ <- ms "inline helper:" (I64.sub t5 t4);
        println (String.concat "checksum: " (F64.to_string a));
        return (F64.beq a b && F64.beq b c)
    }
}
