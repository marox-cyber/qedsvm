#!/usr/bin/env python3
"""Assemble TransferSuccessBalance.lean from .kNN chunks on draft-b038."""
import glob, os

base = "examples/lean/PToken"
out = os.path.join(base, "TransferSuccessBalance.lean")
chunks = sorted(glob.glob(os.path.join(base, "TransferSuccessBalance.lean.k*")))
# Exclude .kNNb variants if any
chunks = [c for c in chunks if not c.endswith("b")]
with open(out, "w") as f:
    for c in chunks:
        with open(c) as g:
            f.write(g.read())
print(f"Assembled {len(chunks)} chunks into {out}")
