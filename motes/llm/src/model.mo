/// A transformer decoder's forward pass, over a `safetensors` checkpoint.
///
/// ## The architecture, exactly, and why only one
///
/// The Llama/Mistral family shape, pre-norm:
///
///     x = embed(token)
///     for each layer:
///         h = rms_norm(x, attn_norm)
///         a = attention(h, layer's q/k/v/o)
///         x = x + a
///         h = rms_norm(x, mlp_norm)
///         m = swiglu(h, layer's gate/up/down)
///         x = x + m
///     x = rms_norm(x, final_norm)
///     logits = x @ lm_head^T
///
/// One architecture, spelled out, rather than a plugin system. A second
/// architecture is a new module; a "flexible" forward pass whose pieces are
/// configurable is how a model that loads and computes the wrong thing ships,
/// because the configuration is then a thing that can be wrong without any
/// single line looking wrong.
///
/// ## What is deliberately NOT here
///
/// * **No position encoding.** `config.mo` reads and validates `rope_theta`,
///   and this forward pass does not apply it: position enters through token
///   order only. That is a REAL restriction -- a model trained with RoPE will
///   produce wrong text -- so the tiny fixture is generated WITHOUT one, and
///   `plans/library-ideas/llm-inference.md` records RoPE as the next increment.
///   Applying it is one function over the q/k tensors and does not change this
///   file's shape.
/// * **No KV cache.** `forward` recomputes over the whole prefix. Keeping the
///   uncached path as the REFERENCE is what lets a cache be differential-tested
///   against something that cannot share its bug.
/// * **Greedy only.** Temperature/top-k/top-p need no new primitives; greedy
///   proves the numerics, which is what a first implementation should prove.
///
/// ## Weight layout, and the check that matters
///
/// Every weight is `[out, in]` row-major, so a linear layer is
/// `x[seq, in] @ w^T` -- the reason `matmul` is called on the weight's
/// TRANSPOSE. Per-layer names are the ones real checkpoints use
/// (`model.layers.<n>.self_attn.q_proj.weight`, ...), so a genuine file's
/// naming works unchanged, and `weight` asserts each SHAPE against what the
/// forward pass assumes: a permuted or transposed load is exactly the bug that
/// produces plausible logits and no error.
use std::io {IO.read_file}
use std::path {Path}

use init::buf {Buf, Buf.get_f32, Buf.new_f32_own, Buf.set_f32_own}

use tensor::lib {
    ConfigError, ModelConfig, Tensor,
    parse_config,
    Tensor.add,
    Tensor.from_buf_own,
    Tensor.matmul,
    Tensor.to_list,
    Tensor.rows,
    Tensor.cols,
    Tensor.transpose2,
}
use tensor::nn {Nn.rms_norm, Nn.silu, Nn.softmax, Nn.swiglu}
use tensor::math {Math.rsqrt}
use tensor::safetensors {
    File, Error, Safetensors.Error.to_string, Safetensors.read, Safetensors.shape,
    Safetensors.tensor,
}

/// A failure loading or running a model, named so a caller can branch.
pub type ModelError {
    bad_config (detail : String),
    bad_checkpoint (detail : String),
    /// A weight is absent from the checkpoint, or has the wrong shape. Names
    /// it -- a shape mismatch is otherwise a plausible-logits bug.
    bad_weight (name : String) (detail : String),
    bad_shape (detail : String),
    bad_token (detail : String),
}

pub def ModelError.to_string (e : ModelError) : String := match e {
    ModelError.bad_config d => "llm: config: " ++ d,
    ModelError.bad_checkpoint d => "llm: checkpoint: " ++ d,
    ModelError.bad_weight n d => "llm: weight '" ++ n ++ "': " ++ d,
    ModelError.bad_shape d => "llm: shape: " ++ d,
    ModelError.bad_token d => "llm: token: " ++ d,
}

/// One layer's nine weights, in the order the forward pass uses them.
pub struct Layer {
    attn_norm : Tensor,
    wq : Tensor,
    wk : Tensor,
    wv : Tensor,
    wo : Tensor,
    mlp_norm : Tensor,
    w_gate : Tensor,
    w_up : Tensor,
    w_down : Tensor,
}

/// A loaded model.
pub struct Model {
    cfg : ModelConfig,
    embed : Tensor,
    layers : List Layer,
    final_norm : Tensor,
    lm_head : Tensor,
}

// ─── loading ─────────────────────────────────────────────────────────

/// Load from a directory holding `config.json` and `model.safetensors`.
pub def Model.load (dir : Path) : IO (Result ModelError Model) := do {
    let text <- IO.read_file (Path.child dir "config.json");
    match text {
        Result.err e => return Result.err (ModelError.bad_config e.message),
        Result.ok t => parse_and_load dir t,
    }
}

def parse_and_load (dir : Path) (text : String) : IO (Result ModelError Model) :=
    match parse_config text {
        Result.err e =>
            IO.pure (Result.err (ModelError.bad_config (ConfigError.to_string e))),
        Result.ok cfg => read_checkpoint dir cfg,
    }

def read_checkpoint (dir : Path) (cfg : ModelConfig) : IO (Result ModelError Model) := do {
    let file <- Safetensors.read (Path.child dir "model.safetensors");
    match file {
        Result.err e =>
            return Result.err (ModelError.bad_checkpoint (Safetensors.Error.to_string e)),
        Result.ok f => IO.pure (load_all f cfg),
    }
}

/// Every weight. The first failure wins: a model with one absent weight must
/// not half-load, because the half that loaded would compute something.
def load_all (f : File) (cfg : ModelConfig) : Result ModelError Model :=
    match weight f "model.embed_tokens.weight" [cfg.vocab_size, cfg.d_model] {
        Result.err e => Result.err e,
        Result.ok embed => load_rest f cfg embed,
    }

def load_rest (f : File) (cfg : ModelConfig) (embed : Tensor)
    : Result ModelError Model :=
    match load_layers f cfg 0 List.empty {
        Result.err e => Result.err e,
        Result.ok ls => load_head f cfg embed ls,
    }

def load_head (f : File) (cfg : ModelConfig) (embed : Tensor)
    (layers : List Layer) : Result ModelError Model :=
    match weight f "model.norm.weight" [cfg.d_model] {
        Result.err e => Result.err e,
        Result.ok norm => load_out f cfg embed layers norm,
    }

/// The output projection. An UNTIED model must find `lm_head.weight`; a TIED
/// one reuses the embedding table.
///
/// Honouring the flag matters in both directions: reading `lm_head` for a tied
/// checkpoint fails (the tensor is absent), and tying an untied one silently
/// multiplies by the wrong matrix.
///
/// The tied case COPIES the embedding rather than aliasing it. A `Tensor` owns
/// a `Buf` and is linear, so one value cannot be named in two struct fields --
/// the checker rejects it, correctly: the fields would be two owners of one
/// buffer. Tying is a property of the WEIGHTS (the trainer stored one matrix),
/// not something a loaded model must share, so a copy is the honest encoding.
def load_out (f : File) (cfg : ModelConfig) (embed : Tensor)
    (layers : List Layer) (norm : Tensor) : Result ModelError Model :=
    if cfg.tie_embeddings
    then
        // Destructure so `data` is read ONCE, then copy it into a fresh buffer
        // and move BOTH handles into the model. `Tensor.to_list` cannot be used
        // here: it consumes the tensor, and the original still has to be
        // stored. `copy_buf` hands `data` back alongside the copy (the loop
        // threads the source through its return), so the original handle moves
        // into `store_tied` exactly once -- no second owner of one buffer.
        match embed {
            { rows, cols, data } =>
                match copy_buf data rows cols {
                    Pair.pair copied data_back =>
                        match Tensor.from_buf_own rows cols copied {
                            Result.err e => Result.err (ModelError.bad_shape e),
                            Result.ok head =>
                                store_tied cfg rows cols data_back layers norm head,
                        },
                },
        }
    else match weight f "lm_head.weight" [cfg.vocab_size, cfg.d_model] {
        Result.err e => Result.err e,
        Result.ok h => Result.ok (Model.mk cfg embed layers norm h),
    }

/// Store the ORIGINAL embedding and the copy side by side.
///
/// A separate def so the two `from_buf_own` results are both `Result`s this
/// checker can see through: nesting them would be a `match` arm whose body is
/// another `match` over a `Result`, which it reads as a parse error.
def store_tied (cfg : ModelConfig) (rows : I64) (cols : I64) (data : Buf F32)
    (layers : List Layer) (norm : Tensor) (head : Tensor)
    : Result ModelError Model :=
    match Tensor.from_buf_own rows cols data {
        Result.err e => Result.err (ModelError.bad_shape e),
        Result.ok embed => Result.ok (Model.mk cfg embed layers norm head),
    }

/// `rows * cols` elements of `src`, copied into a fresh buffer. Returns the
/// copy TOGETHER WITH the source handle: the walk threads `src` through its
/// return so the caller's single owner is handed back rather than duplicated
/// (a `Shared` read handle would alias the buffer the caller still owns).
def copy_buf (src : Buf F32) (rows : I64) (cols : I64) : Pair (Buf F32) (Buf F32) :=
    let dst : Buf F32 := Buf.new_f32_own (rows * cols) in
    copy_loop src dst 0 (rows * cols)

#[terminating]
def copy_loop (src : Buf F32) (dst : Buf F32) (i : I64) (n : I64) : Pair (Buf F32) (Buf F32) :=
    let src2 := src in
    if I64.lt i n
    then copy_loop src2 (Buf.set_f32_own dst i (Buf.get_f32 src2 i)) (i + 1) n
    else Pair.pair dst src2

#[terminating]
def load_layers (f : File) (cfg : ModelConfig) (n : I64)
    (acc : List Layer) : Result ModelError (List Layer) :=
    if I64.lt n cfg.n_layers
    then match load_layer f cfg n {
        Result.err e => Result.err e,
        Result.ok l => load_layers f cfg (n + 1) (List.cons l acc),
    }
    else Result.ok (reverse_layers acc List.empty)

#[terminating]
def reverse_layers (xs : List Layer) (acc : List Layer) : List Layer := match xs {
    List.empty => acc,
    List.cons x rest => reverse_layers rest (List.cons x acc),
}

/// One layer. `d` is `d_model`; the KV projections are
/// `n_kv_heads * head_dim` wide, and that difference is the whole point of
/// grouped-query attention -- a shape error here, not a wrong number.
def load_layer (f : File) (cfg : ModelConfig) (n : I64)
    : Result ModelError Layer :=
    let p : String := layer_prefix n in
    let d : I64 := cfg.d_model in
    match weight f (p ++ "input_layernorm.weight") [d] {
        Result.err e => Result.err e,
        Result.ok an => layer_q f cfg p an,
    }

def layer_prefix (n : I64) : String := "model.layers." ++ I64.to_string n ++ "."

def layer_q (f : File) (cfg : ModelConfig) (p : String) (an : Tensor)
    : Result ModelError Layer :=
    let d : I64 := cfg.d_model in
    let kv : I64 := cfg.n_kv_heads * (I64.div cfg.d_model cfg.n_heads) in
    match weight f (p ++ "self_attn.q_proj.weight") [d, d] {
        Result.err e => Result.err e,
        Result.ok wq => layer_k f cfg p an wq kv d,
    }

def layer_k (f : File) (cfg : ModelConfig) (p : String) (an : Tensor)
    (wq : Tensor) (kv : I64) (d : I64) : Result ModelError Layer :=
    match weight f (p ++ "self_attn.k_proj.weight") [kv, d] {
        Result.err e => Result.err e,
        Result.ok wk => layer_v f cfg p an wq wk kv d,
    }

def layer_v (f : File) (cfg : ModelConfig) (p : String) (an : Tensor)
    (wq : Tensor) (wk : Tensor) (kv : I64) (d : I64) : Result ModelError Layer :=
    match weight f (p ++ "self_attn.v_proj.weight") [kv, d] {
        Result.err e => Result.err e,
        Result.ok wv => layer_wo f cfg p an wq wk wv d,
    }

def layer_wo (f : File) (cfg : ModelConfig) (p : String) (an : Tensor)
    (wq : Tensor) (wk : Tensor) (wv : Tensor) (d : I64) : Result ModelError Layer :=
    match weight f (p ++ "self_attn.o_proj.weight") [d, d] {
        Result.err e => Result.err e,
        Result.ok wo => layer_norm2 f cfg p an wq wk wv wo,
    }

def layer_norm2 (f : File) (cfg : ModelConfig) (p : String) (an : Tensor)
    (wq : Tensor) (wk : Tensor) (wv : Tensor) (wo : Tensor) : Result ModelError Layer :=
    match weight f (p ++ "post_attention_layernorm.weight") [cfg.d_model] {
        Result.err e => Result.err e,
        Result.ok mn => layer_gate f cfg p an wq wk wv wo mn,
    }

def layer_gate (f : File) (cfg : ModelConfig) (p : String) (an : Tensor)
    (wq : Tensor) (wk : Tensor) (wv : Tensor) (wo : Tensor) (mn : Tensor)
    : Result ModelError Layer :=
    match weight f (p ++ "mlp.gate_proj.weight") [cfg.d_ff, cfg.d_model] {
        Result.err e => Result.err e,
        Result.ok g => layer_up f cfg p an wq wk wv wo mn g,
    }

def layer_up (f : File) (cfg : ModelConfig) (p : String) (an : Tensor)
    (wq : Tensor) (wk : Tensor) (wv : Tensor) (wo : Tensor) (mn : Tensor)
    (w_gate : Tensor) : Result ModelError Layer :=
    match weight f (p ++ "mlp.up_proj.weight") [cfg.d_ff, cfg.d_model] {
        Result.err e => Result.err e,
        Result.ok u => layer_down f cfg p an wq wk wv wo mn w_gate u,
    }

def layer_down (f : File) (cfg : ModelConfig) (p : String) (an : Tensor)
    (wq : Tensor) (wk : Tensor) (wv : Tensor) (wo : Tensor) (mn : Tensor)
    (w_gate : Tensor) (w_up : Tensor) : Result ModelError Layer :=
    match weight f (p ++ "mlp.down_proj.weight") [cfg.d_model, cfg.d_ff] {
        Result.err e => Result.err e,
        Result.ok dn => Result.ok (Layer.mk an wq wk wv wo mn w_gate w_up dn),
    }

/// One weight, its shape ASSERTED against what the forward pass assumes.
///
/// `safetensors` checks a tensor's own internal consistency; this checks it
/// against the MODEL. A checkpoint whose `q_proj` is `[in, out]` rather than
/// `[out, in]` has the right element count and would multiply fine, producing
/// plausible wrong logits -- so the shape text is compared, not just the size.
def weight (f : File) (name : String) (want : List I64)
    : Result ModelError Tensor :=
    match Safetensors.shape f name {
        Result.err _ => Result.err (ModelError.bad_weight name "absent from the checkpoint"),
        Result.ok dims => check_weight_shape f name dims want,
    }

def check_weight_shape (f : File) (name : String) (dims : List I64)
    (want : List I64) : Result ModelError Tensor :=
    let dims2 := dims in
    let want2 := want in
    if same_shape dims2 want2
    then match Safetensors.tensor f name {
        Result.err e =>
            Result.err (ModelError.bad_weight name (Safetensors.Error.to_string e)),
        Result.ok b => shape_into name want2 b,
    }
    else Result.err (ModelError.bad_weight name
        ("has shape " ++ shape_text dims2
            ++ ", the model needs " ++ shape_text want2))

/// A flat `Buf F32` as a `[rows, cols]` tensor. A 1-D weight (a norm vector)
/// is stored as `[n, 1]`: it is used elementwise, so its row count is what the
/// walk reads.
///
/// Through `Tensor.from_buf_own`, which takes OWNERSHIP of the buffer -- the
/// `safetensors` reader already produces a row-major `Buf F32`, so routing it
/// through a `List F32` first would be a copy with nothing to show for it. The
/// constructor also re-checks the element count against `rows * cols`, which is
/// the second half of the shape guarantee `check_weight_shape` starts.
def shape_into (name : String) (want : List I64) (buf : Buf F32)
    : Result ModelError Tensor :=
    match want {
        List.cons rows rest => shape_rows name rows rest buf,
        List.empty => Result.err (ModelError.bad_weight name "has an empty shape"),
    }

def shape_rows (name : String) (rows : I64) (rest : List I64) (buf : Buf F32)
    : Result ModelError Tensor :=
    match rest {
        // A 1-D weight is a norm vector: one COLUMN, so its row count is the
        // length the elementwise walk reads.
        List.empty => from_buf name rows 1 buf,
        List.cons cols _ => from_buf name rows cols buf,
    }

def from_buf (name : String) (rows : I64) (cols : I64) (buf : Buf F32)
    : Result ModelError Tensor :=
    match Tensor.from_buf_own rows cols buf {
        Result.err e => Result.err (ModelError.bad_weight name e),
        Result.ok t => Result.ok t,
    }

def same_shape (a : List I64) (b : List I64) : Bool := match a {
    List.empty => match b {
        List.empty => true,
        List.cons _ _ => false,
    },
    List.cons x rest => match b {
        List.empty => false,
        List.cons y more => I64.beq x y && same_shape rest more,
    },
}

def shape_text (dims : List I64) : String :=
    let dims2 := dims in
    "[" ++ shape_text_go dims2 0 (List.length dims2) ++ "]"

#[terminating]
def shape_text_go (dims : List I64) (i : I64) (n : I64) : String :=
    let dims2 := dims in
    if I64.lt i n
    then
        let d : I64 := match List.get i dims2 {
            Option.some v => v,
            Option.none => 0,
        } in
        let sep : String := if I64.beq i 0 then "" else ", " in
        sep ++ I64.to_string d ++ shape_text_go dims2 (i + 1) n
    else ""
