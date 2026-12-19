#!/usr/bin/env bash
# Build and audit. Requires Lean 4.34.1 on PATH (no Mathlib). About 70 s.
set -euo pipefail
B="$(mktemp -d)"; cp "$(cd "$(dirname "$0")" && pwd)"/src/*.lean "$B"/; cd "$B"; export LEAN_PATH="$B"
for m in ZeroPhase OrbitFormula BinaryOrbit LowerBound257 AbcGlobalSeparation AbcUpperRoutesCore \
         AbcConditionalUpperCore AbcEffectiveABCOrbitCore AbcHardABCBridge BakerConditional DescentStep; do
  lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { echo "FAIL $m"; cat "$m.log"; exit 1; }; echo "PASS $m"
done
grep -h "depends on axioms\|does not depend" LowerBound257.log BakerConditional.log DescentStep.log
