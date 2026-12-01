#!/usr/bin/env bash
# The Agda guard: (1) the layer rule — ZTL never imports VR; (2) no postulate;
# (3) every module type-checks under --safe --without-K --exact-split (flags from qz.agda-lib)
#     with NO WARNING — an exact-split warning is Agda's version of Lean's overlapping-match trap.
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -rn --include='*.agda' -E '^\s*(open\s+)?import\s+VR\.' ZTL/ ; then
  echo "GUARD RED: ZTL imports VR (layer 0 must not depend on what it judges)"; exit 1
fi
if grep -rn --include='*.agda' -E '^\s*(open\s+)?import\s+Q\.' ZTL/ VR/ ; then
  echo "GUARD RED: ZTL or VR imports Q (Q stands on them, not they on Q)"; exit 1
fi
if grep -rn --include='*.agda' -E '^\s*postulate' . ; then
  echo "GUARD RED: postulate found"; exit 1
fi
out=$(agda Everything.agda 2>&1) || { echo "$out" | grep -v '^ *Checking'; echo "GUARD RED: type-check failed"; exit 1; }
if echo "$out" | grep -qi 'warning'; then
  echo "$out" | grep -v '^ *Checking'; echo "GUARD RED: warnings"; exit 1
fi
echo "GUARD GREEN: layers kept, no postulate, no warning; Everything.agda checked with --safe --without-K --exact-split (+ --guardedness for VR.Sets)"
