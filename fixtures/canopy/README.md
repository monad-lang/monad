# Canopy visual goldens

These PPM files are the deterministic frames rendered by
`examples/canopy_snapshots.mo` and compared by
`scripts/check-canopy-snapshots.sh`. A golden is the renderer's bytes with no
encoder in between, so a diff names the exact pixels that changed.

They are stored in Git LFS (tracked by the root `.gitattributes`). A fresh
clone has pointer files until you fetch the real ones:

```bash
git lfs pull
```

Check the current renderer against the goldens:

```bash
scripts/check-canopy-snapshots.sh --check
```

Regenerate them after an intentional visual change:

```bash
scripts/check-canopy-snapshots.sh --write
git lfs status
```

Only rewrite the scenes whose pixels changed for a reason; the script's
`--png` flag converts the frames for inspection with `scripts/ppm-to-png.py`.
