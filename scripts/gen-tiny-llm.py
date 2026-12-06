#!/usr/bin/env python3
"""Generate the tiny LLM fixture: `config.json` plus `model.safetensors`.

## Why a GENERATED fixture rather than a downloaded one

A real checkpoint is hundreds of megabytes, needs network access in CI, and
carries a license. A generated one is a few hundred kilobytes, is hermetic, and
-- the reason that matters -- its weights are KNOWN, so the golden logits can be
computed independently in this script and compared against Monad's forward pass.
That comparison is the whole point: if both sides came from the same code, a bug
in the arithmetic would appear on both and agree with itself.

## The architecture this writes

Matches `motes/llm/src/forward.mo` exactly:

    d_model 8, n_layers 2, n_heads 2, n_kv_heads 2, d_ff 16, vocab 32

Small enough to commit and to read, large enough that `n_heads > 1` exercises
the head split and `n_layers > 1` exercises layer chaining -- both of which a
1-layer 1-head fixture cannot test.

**No position encoding**, deliberately: the forward pass does not apply RoPE
yet, so a fixture trained WITH one would be asking the pass to compute something
it does not. `rope_theta` is present in the config but unused, and that is
recorded rather than hidden.

## The reference arithmetic, in Python, independently

`safetensors` is written here by hand (the format is a length prefix, a JSON
header, then a raw little-endian blob), and the golden logits are computed by
NUMPY-FREE plain Python below -- a second implementation of the same maths, in
a different language, so the Monad pass has something to disagree with.
"""
import json
import struct
import sys
from pathlib import Path

D_MODEL = 8
N_LAYERS = 2
N_HEADS = 2
N_KV_HEADS = 2
D_FF = 16
VOCAB = 32
NORM_EPS = 1e-5
HEAD_DIM = D_MODEL // N_HEADS


def prng(seed):
    """A tiny deterministic LCG.

    Not `random`: the fixture must be reproducible across Python versions, and
    `random`'s algorithm is not guaranteed stable. A 64-bit LCG is six lines and
    does not change.
    """
    state = seed & 0xFFFFFFFFFFFFFFFF

    def nxt():
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        return (state >> 33) & 0xFFFFFFFF

    return nxt


def uniform(rng, lo, hi):
    """A float in [lo, hi) from the LCG, with 24 bits of mantissa."""
    return lo + (hi - lo) * (rng() / float(1 << 32))


def weights():
    """Every weight, named as `motes/llm/src/model.mo` expects to find it."""
    rng = prng(20261206)
    w = {}

    def mat(name, rows, cols, scale):
        w[name] = [[uniform(rng, -scale, scale) for _ in range(cols)] for _ in range(rows)]

    def vec(name, n, base):
        # Norm weights sit near 1.0, which keeps RMSNorm from collapsing the
        # signal -- a vector of e.g. 0.01 would make every layer output ~0 and
        # the golden logits would be indistinguishable from a broken pass.
        w[name] = [base + uniform(rng, -0.1, 0.1) for _ in range(n)]

    mat("model.embed_tokens.weight", VOCAB, D_MODEL, 0.5)
    for n in range(N_LAYERS):
        p = f"model.layers.{n}."
        vec(p + "input_layernorm.weight", D_MODEL, 1.0)
        mat(p + "self_attn.q_proj.weight", D_MODEL, D_MODEL, 0.4)
        mat(p + "self_attn.k_proj.weight", N_KV_HEADS * HEAD_DIM, D_MODEL, 0.4)
        mat(p + "self_attn.v_proj.weight", N_KV_HEADS * HEAD_DIM, D_MODEL, 0.4)
        mat(p + "self_attn.o_proj.weight", D_MODEL, D_MODEL, 0.4)
        vec(p + "post_attention_layernorm.weight", D_MODEL, 1.0)
        mat(p + "mlp.gate_proj.weight", D_FF, D_MODEL, 0.4)
        mat(p + "mlp.up_proj.weight", D_FF, D_MODEL, 0.4)
        mat(p + "mlp.down_proj.weight", D_MODEL, D_FF, 0.4)
    vec("model.norm.weight", D_MODEL, 1.0)
    # UNTIED head, so `lm_head` is exercised as a separate matrix. A tied
    # fixture would leave the untied path untested.
    mat("lm_head.weight", VOCAB, D_MODEL, 0.5)
    return w


# ─── the reference forward pass, in plain Python ──────────────────────

def rms_norm(row, weight, eps):
    n = len(row)
    ms = sum(x * x for x in row) / n
    denom = (ms + eps) ** 0.5
    return [(row[i] / denom) * weight[i] for i in range(n)]


def matvec(m, x):
    return [sum(m[i][j] * x[j] for j in range(len(x))) for i in range(len(m))]


def softmax(xs):
    mx = max(xs)
    es = [(x - mx) for x in xs]
    es = [e for e in es]
    # exp via math.exp keeps this readable; the Monad side uses its own.
    import math
    ex = [math.exp(e) if e > -700 else 0.0 for e in es]
    s = sum(ex)
    return [e / s for e in ex]


def silu(x):
    import math
    return x / (1.0 + math.exp(-x))


def forward(w, tokens):
    """The reference logits: one `[VOCAB]` row per token."""
    x = [list(w["model.embed_tokens.weight"][t]) for t in tokens]
    for n in range(N_LAYERS):
        p = f"model.layers.{n}."
        # attention
        h = [rms_norm(row, w[p + "input_layernorm.weight"], NORM_EPS) for row in x]
        q = [matvec(w[p + "self_attn.q_proj.weight"], row) for row in h]
        k = [matvec(w[p + "self_attn.k_proj.weight"], row) for row in h]
        v = [matvec(w[p + "self_attn.v_proj.weight"], row) for row in h]
        seq = len(tokens)
        attended = []
        for i in range(seq):
            per_head = []
            for g in range(N_HEADS):
                lo = g * HEAD_DIM
                qi = q[i][lo:lo + HEAD_DIM]
                scores = []
                for j in range(seq):
                    if j > i:
                        scores.append(-1e9)
                    else:
                        kj = k[j][lo:lo + HEAD_DIM]
                        scores.append(sum(qi[t] * kj[t] for t in range(HEAD_DIM)) / (HEAD_DIM ** 0.5))
                probs = softmax(scores)
                acc = [0.0] * HEAD_DIM
                for j in range(seq):
                    vj = v[j][lo:lo + HEAD_DIM]
                    for t in range(HEAD_DIM):
                        acc[t] += probs[j] * vj[t]
                per_head.append(acc)
            flat = [x for head in per_head for x in head]
            attended.append(matvec(w[p + "self_attn.o_proj.weight"], flat))
        x = [[a + b for a, b in zip(x[i], attended[i])] for i in range(seq)]
        # mlp
        h = [rms_norm(row, w[p + "post_attention_layernorm.weight"], NORM_EPS) for row in x]
        g = [matvec(w[p + "mlp.gate_proj.weight"], row) for row in h]
        u = [matvec(w[p + "mlp.up_proj.weight"], row) for row in h]
        act = [[silu(a) * b for a, b in zip(gi, ui)] for gi, ui in zip(g, u)]
        down = [matvec(w[p + "mlp.down_proj.weight"], row) for row in act]
        x = [[a + b for a, b in zip(x[i], down[i])] for i in range(seq)]
    # final norm, then the head
    h = [rms_norm(row, w["model.norm.weight"], NORM_EPS) for row in x]
    return [matvec(w["lm_head.weight"], row) for row in h]


# ─── safetensors, written by hand ─────────────────────────────────────

def write_safetensors(path, w):
    """The real format: u64 LE header length, JSON header, then the blob.

    Written without a library because the point of this fixture is to be
    INDEPENDENT of the reader: a bug in a shared implementation would produce a
    file and a reader that agree.
    """
    header = {}
    blobs = []
    offset = 0
    for name in sorted(w):
        data = w[name]
        if data and isinstance(data[0], list):
            rows, cols = len(data), len(data[0])
            flat = [x for row in data for x in row]
        else:
            rows, cols = len(data), None
            flat = list(data)
        payload = struct.pack("<%df" % len(flat), *flat)
        shape = [rows] if cols is None else [rows, cols]
        header[name] = {
            "dtype": "F32",
            "shape": shape,
            "data_offsets": [offset, offset + len(payload)],
        }
        blobs.append(payload)
        offset += len(payload)
    header_bytes = json.dumps(header, separators=(",", ":")).encode("utf-8")
    with open(path, "wb") as f:
        f.write(struct.pack("<Q", len(header_bytes)))
        f.write(header_bytes)
        for b in blobs:
            f.write(b)


def main():
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("fixtures/llm/tiny")
    out.mkdir(parents=True, exist_ok=True)

    w = weights()

    config = {
        "d_model": D_MODEL,
        "n_layers": N_LAYERS,
        "n_heads": N_HEADS,
        "n_kv_heads": N_KV_HEADS,
        "d_ff": D_FF,
        "vocab_size": VOCAB,
        "norm_eps": NORM_EPS,
        "rope_theta": 10000.0,
        "tie_embeddings": False,
    }
    (out / "config.json").write_text(json.dumps(config, indent=2) + "\n")
    write_safetensors(out / "model.safetensors", w)

    # The prompt and the golden continuation, computed by the Python reference.
    prompt = [1, 5, 9, 3]
    logits = forward(w, prompt)
    last = logits[-1]
    best = max(range(len(last)), key=lambda i: last[i])

    # The FULL last-position logits, to 6 decimals: enough to catch a wrong
    # number, not so much that an f32 rounding difference fails the gate.
    lines = [
        "# Generated by scripts/gen-tiny-llm.py -- do not edit.",
        f"prompt {' '.join(str(t) for t in prompt)}",
        f"argmax {best}",
        "logits " + " ".join(f"{v:.6f}" for v in last),
        "",
    ]
    (out / "expected.txt").write_text("\n".join(lines))
    print(f"wrote {out} (prompt {prompt}, argmax {best})")


if __name__ == "__main__":
    main()
