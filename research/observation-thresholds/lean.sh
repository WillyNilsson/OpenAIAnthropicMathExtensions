#!/usr/bin/env bash
# Run in the repository root with its locked Lean toolchain and mathlib cache.
set -euo pipefail
here=research/observation-thresholds
out=build/observation
mkdir -p "$out/lean/Extensions"
export LEAN_PATH="$PWD/$out/lean:${LEAN_PATH:-}"
lean --version | tee "$out/toolchain.txt"
git rev-parse HEAD >> "$out/toolchain.txt"
for mod in ObservationRank ObservationSequence ObservationParity ObservationAlignment ObservationSpin ObservationMatching ObservationLift ObservationComparison; do
  src="$here/Extensions/$mod.lean"
  audit="$out/$mod.log"
  replay="$out/$mod-kernel.log"
  lean -DautoImplicit=false -DwarningAsError=true -R "$here" \
    -o "$out/lean/Extensions/$mod.olean" "$src" 2>&1 | tee "$audit"
  python3 -I -S -B "$here/audit.py" "$mod" "$audit"
  leanchecker --fresh -v "Extensions.$mod" 2>&1 | tee "$replay"
  grep -F "replaying Extensions.$mod with --fresh" "$replay"
  echo "Fresh kernel replay passed for Extensions.$mod" >> "$replay"
done
