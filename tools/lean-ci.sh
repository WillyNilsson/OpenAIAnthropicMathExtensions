#!/usr/bin/env bash
# Run in a clean checkout. Use mathlib's pinned object cache, never a project .olean.
set -euo pipefail
mkdir -p build
if [[ ! -x "$HOME/.elan/bin/lake" ]]; then
  installer="$(mktemp -d)"
  curl -fsSL --retry 3 'https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz' -o "$installer/elan.tar.gz"
  echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $installer/elan.tar.gz" | sha256sum --check
  tar xzf "$installer/elan.tar.gz" -C "$installer"
  "$installer/elan-init" -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
# Each ordinary checker task loads an imported environment. Bound the default
# concurrency so a larger module set remains reproducible on memory-limited hosts.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version | tee build/toolchain.txt
python3 tools/evidence.py --prepare
git rev-parse HEAD >> build/toolchain.txt
fixed=research/frontier/decision/lean
mapfile -t roots < <(awk '/^import Mathlib\./ {print $2}' Extensions/*.lean "$fixed"/FixedQuery/*.lean \
  "$fixed"/OAI/NumberTheory/SingleFold/*.lean | sort -u)
(("${#roots[@]}" > 0))
lake exe cache get "${roots[@]}"
git diff --exit-code -- lake-manifest.json lakefile.toml lean-toolchain
lake build 2>&1 | tee build/compile.log
lake env leanchecker 2>&1 | tee build/default-check.log
lake env lean -DwarningAsError=true tools/Audit.lean | tee build/audit.log
lake env leanchecker --fresh -v Extensions 2>&1 | tee build/kernel.log
echo 'Fresh replay passed' >> build/kernel.log

# Keep the recurrence project and its assumption ledger separate from the
# Extensions claim count. Share only the pinned external dependency cache.
cmp lean-toolchain "$fixed/lean-toolchain"
python3 -I -S -B "$fixed/check.py" --packages "$PWD/.lake/packages" 2>&1 | tee build/fixed-query.log
cat build/fixed-query.log >> build/compile.log
(
  cd "$fixed/../v2"
  sha256sum --check SHA256SUMS
  python3 -I -S -B package_drift.py
  python3 -I -S -B verify.py | diff -u expected.txt -
)
(
  cd "$fixed/../v3"
  sha256sum --check SHA256SUMS
  python3 -I -S -B verify.py | diff -u expected.txt -
)
(
  cd "$fixed/.."
  cat verify.py v2/verify.py v3/verify.py v4/refinement.py | cmp - v4/verify.py
  cd v4
  sha256sum --check SHA256SUMS
  python3 -I -S -B verify.py | diff -u expected.txt -
)
(
  cd "$fixed/.."
  cat v4/verify.py v5/edge_cases.py | cmp - v5/verify.py
  cd v5
  sha256sum --check SHA256SUMS
  python3 -I -S -B verify.py | diff -u expected.txt -
)
(
  cd "$fixed/.."
  # Edition 6 prints its runnable threshold example and the preceding
  # edition's replay. Compare both against the checked files.
  cmp v5/verify.py v6/verify.py
  cmp v5/expected.txt v6/expected.txt
  cd v6
  sha256sum --check SHA256SUMS
  python3 -I -S -B table_excerpt.py | diff -u <(printf '16\n') -
  python3 -I -S -B - <<'PY'
from pathlib import Path
appendix = Path("fixed-query-v6.tex").read_text().split("Appendix B.")[1]
_, code, output = appendix.split(r"\begin{verbatim}")
if code.split(r"\end{verbatim}")[0].strip() != Path("table_excerpt.py").read_text().strip():
    raise SystemExit("Printed program differs from the runnable threshold example")
if output.split(r"\end{verbatim}")[0].split() != Path("expected.txt").read_text().split():
    raise SystemExit("Printed transcript differs from the replay after reflow")
PY
)
(
  cd "$fixed/.."
  python3 -I -S -B check_editions.py
  cd v7
  sha256sum --check SHA256SUMS
  python3 -I -S -B table_excerpt.py | diff -u <(printf '16\n') -
  python3 -I -S -B verify.py | diff -u expected.txt -
)
(
  cd "$fixed/../entry-v3"
  sha256sum --check SHA256SUMS
  cd ../v8
  sha256sum --check SHA256SUMS
  python3 -I -S -B table_excerpt.py | diff -u <(printf '16\n') -
  python3 -I -S -B verify.py | diff -u expected.txt -
)
