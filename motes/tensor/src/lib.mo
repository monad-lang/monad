/// The tensor mote's library root.
///
/// A thin re-export hub, like `mlir/src/lib.mo`: consumers name what they
/// use rather than a wildcard, and the type and its operations come from one
/// place. The mote is provisional (see `mote.toml`), so this surface is
/// deliberately small: the host API here is pure, and the kernel-facing
/// `Tensor.matmul_kernel` (the `Shared`/`IO` ABI the MLIR emitter needs)
/// is in `lib::kernel`, not re-exported here.
pub use lib::tensor {
    Tensor,
    Tensor.fill,
    Tensor.map,
    Tensor.zip_with,
    Tensor.reduce,
    Tensor.matmul,
    Tensor.matmul_into,
}
