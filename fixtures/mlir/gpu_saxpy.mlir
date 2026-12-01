// Phase 4's GPU fixture: the shape `codegen/src/kernel/gpu.mo` emits, written
// by hand so `pipeline.mo`'s measured pipeline, the PTX harness and this file
// cannot drift apart. The entry-point symbol is SANITIZED (`main__saxpy`, not
// `@"main::saxpy"`): the NVPTX printer aborts on a `::` in an entry-point name.
//
// `gpu.container_module` is required by `gpu.launch_func`'s verifier. The
// kernel maps the outermost counted walk to a 1-D grid; the guard keeps the
// last block's spare threads off the buffer. Inner walks stay `scf.for` (the
// example matmul is the real case), which is why `convert-scf-to-cf` is part
// of the measured pipeline.
module attributes {gpu.container_module} {
  gpu.module @kernels {
    gpu.func @main__saxpy(%x: memref<8xf32>, %dst: memref<8xf32>) kernel {
      %c8 = arith.constant 8 : index
      %c4 = arith.constant 4 : index
      %bid = gpu.block_id x
      %tid = gpu.thread_id x
      %base = arith.muli %bid, %c4 : index
      %gid = arith.addi %base, %tid : index
      %cond = arith.cmpi slt, %gid, %c8 : index
      scf.if %cond {
        %v = memref.load %x[%gid] : memref<8xf32>
        %two = arith.constant 2.0 : f32
        %m = arith.mulf %two, %v : f32
        memref.store %m, %dst[%gid] : memref<8xf32>
      }
      gpu.return
    }
  }
  func.func @main__saxpy__launch(%x: memref<8xf32>, %dst: memref<8xf32>) {
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    gpu.launch_func @kernels::@main__saxpy blocks in (%c2, %c1, %c1) threads in (%c4, %c1, %c1) args(%x : memref<8xf32>, %dst : memref<8xf32>)
    return
  }
}
