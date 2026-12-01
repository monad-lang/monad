module attributes {gpu.container_module} {
  gpu.module @kernels {
    gpu.func @main__saxpy(%x: memref<8xf32>, %dst: memref<8xf32>) kernel {
      %c8 = arith.constant 8 : index loc("kernels.mo":12:5)
      %c4 = arith.constant 4 : index loc("kernels.mo":12:5)
      %bid = gpu.block_id x loc("kernels.mo":12:5)
      %tid = gpu.thread_id x loc("kernels.mo":12:5)
      %base = arith.muli %bid, %c4 : index loc("kernels.mo":12:5)
      %gid = arith.addi %base, %tid : index loc("kernels.mo":12:5)
      %cond = arith.cmpi slt, %gid, %c8 : index loc("kernels.mo":12:5)
      scf.if %cond {
        %v = memref.load %x[%gid] : memref<8xf32> loc("kernels.mo":12:5)
        %two = arith.constant 2.0 : f32 loc("kernels.mo":12:5)
        %m = arith.mulf %two, %v : f32 loc("kernels.mo":12:5)
        memref.store %m, %dst[%gid] : memref<8xf32> loc("kernels.mo":12:5)
      } loc("kernels.mo":12:5)
      gpu.return loc("kernels.mo":12:5)
    }
  }
  func.func @main__saxpy__launch(%x: memref<8xf32>, %dst: memref<8xf32>) {
    %c1 = arith.constant 1 : index loc("kernels.mo":12:5)
    %c2 = arith.constant 2 : index loc("kernels.mo":12:5)
    %c4 = arith.constant 4 : index loc("kernels.mo":12:5)
    gpu.launch_func @kernels::@main__saxpy blocks in (%c2, %c1, %c1) threads in (%c4, %c1, %c1) args(%x : memref<8xf32>, %dst : memref<8xf32>) loc("kernels.mo":12:5)
    return loc("kernels.mo":12:5)
  }
}
