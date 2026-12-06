/// The tensor mote's library root.
///
/// A thin re-export hub, like `mlir/src/lib.mo`: consumers name what they
/// use rather than a wildcard, and the type and its operations come from one
/// place.
///
/// The mote is no longer only the mlir plan's provisional test surface: it
/// now carries the elementary functions (`math.mo`), the neural-network
/// primitives (`nn.mo`), the safetensors reader (`safetensors.mo`) and the
/// model config parser (`config.mo`), and `motes/llm/` is built on them.
/// `mote.toml`'s header records why the "provisional" label was retired.
///
/// What is NOT re-exported, deliberately:
///
/// * `lib::libm` -- the fast tier's declarations exist only when the `libm`
///   feature is on, and re-exporting a gated module would make this hub's own
///   load depend on the feature. A caller that wants it names `lib::libm`
///   directly and gets a load error when the feature is off, which is the
///   honest failure.
/// * `lib::kernel` -- the kernel-facing `Tensor.matmul_kernel` is the
///   `Shared`/`IO` ABI the MLIR emitter needs, not a host API.
///
/// The list is Phase 6's six plus the forward-pass surface B2 added:
/// elementwise (`add`, `scale`), shape (`slice`, `reshape`, `transpose2`) and
/// the row reductions (`row_max`, `row_sum`, `argmax`). A comment cannot sit
/// inside a brace item -- it is a parse error at the `{` -- so this note lives
/// here.
///
/// The two CONSTRUCTORS are exported as well as the operations: `from_list`
/// for tests and examples, and `from_buf_own` for a caller that already has a
/// row-major buffer -- which is exactly what a checkpoint loader has, since
/// `safetensors.tensor` returns a `Buf F32`.
pub use lib::tensor {
    Tensor,
    Tensor.from_list,
    Tensor.from_buf_own,
    Tensor.to_list,
    Tensor.rows,
    Tensor.cols,
    Tensor.size,
    Tensor.fill,
    Tensor.map,
    Tensor.zip_with,
    Tensor.reduce,
    Tensor.matmul,
    Tensor.matmul_into,
    Tensor.add,
    Tensor.add_into,
    Tensor.scale,
    Tensor.scale_into,
    Tensor.slice,
    Tensor.reshape,
    Tensor.transpose2,
    Tensor.row_max,
    Tensor.row_sum,
    Tensor.argmax,
}

/// The elementary functions. Ungated: the pure tier is the reference
/// semantics and must be reachable on every backend, including under
/// `monad eval` and inside a `#[kernel]`.
pub use lib::math {
    Math.exp, Math.exp_f32, Math.ln, Math.ln_f32, Math.pow, Math.powi,
    Math.rsqrt, Math.sigmoid, Math.sqrt, Math.sqrt_f32, Math.tanh, Math.tanh_f32,
}

/// The transformer primitives: the operations a forward pass is composed of.
/// `motes/llm/` is built on these, and nothing in them is model-specific.
///
/// The list PLUMBING is exported too (`list_len`, `map_f32`, `in_order`): a
/// consumer composing these per ROW needs to know a list's length and to build
/// a result backwards, and re-deriving either in another mote would be a second
/// copy of something this one already tests.
pub use lib::nn {
    Nn.gelu, Nn.layer_norm, Nn.rms_norm, Nn.silu, Nn.softmax, Nn.swiglu,
    list_len, map_f32, in_order,
}

/// The model config: the hyperparameters a checkpoint's `config.json` carries.
///
/// `parse_config` is the entry point -- a free function, NOT
/// `ModelConfig.parse`, for the reason `config.mo` records: a module that
/// imports the TYPE from `lib::config_types` and one of its methods under the
/// type's own name from `lib::config` gets the parsed value back as an opaque
/// type variable, so any two-field check is a use-twice error.
///
/// The type itself is re-exported from ITS defining module rather than through
/// `config.mo`; see `lib::config`'s own note.
pub use lib::config_types {ModelConfig}
pub use lib::config {
    ConfigError, ConfigError.to_string, parse_config,
    ModelConfig.head_dim, ModelConfig.group_size,
}
