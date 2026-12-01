#!/bin/sh
# The QZ Lean files live in the PUBLIC kernel since 2026-11-28 (curator: "Agda stays private, move the Lean"):
# (Agda opened too, the curator 2026-12-01.) ZTL/lean/QZ1..QZ17, QOF, Sqrt2, QZCtx, QZCtxL, QZCtxS, QZCtxKS18C - lake targets there, CI-checked, zero axioms
# (706 theorems). Edit them THERE, not here. Only RatOF stays here (not axiom-free; used by nothing).
# The previous per-file build script is in git history (QZ commit before this one).
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"; ZTL="$(cd "$HERE/../../../ZTL" && pwd)"   # ZTL cloned next to QZ
cd "$ZTL/lean"
lake build QZ1 QZ2 QZ3 QZ4 QZ5 QZ6 QZ7 QZ8 QZ9 QZ10 QOF Sqrt2 QZ11 QZ12 QZ13 QZ14 QZ15 QZ16 QZ17 QZCtx QZCtxL QZCtxS QZCtxKS18C
K="$ZTL/lean/.lake/build/lib/lean"
cd "$HERE"
# RatOF: the kernel's ordered field has an instance, the rationals. NOT axiom-free (Lean's own Rat lemmas).
LEAN_PATH=$K lean "$HERE/RatOF.lean"
