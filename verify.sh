#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== [1/4] Standalone Lean 4 (v4.33.1) kernel verification ==="
if command -v elan >/dev/null 2>&1; then
  elan run leanprover/lean4:v4.33.1 lean lean/PPTSwitchPrivateCapacity.lean
elif command -v lean >/dev/null 2>&1; then
  lean lean/PPTSwitchPrivateCapacity.lean
else
  echo "ERROR: lean / elan not found on PATH." >&2
  exit 1
fi

echo ""
echo "=== [2/4] Python verification suite (-W error) ==="
PYTHON_BIN="${PYTHON_BIN:-python3}"
"$PYTHON_BIN" -W error scripts/verify_ppt_switch.py "$@"

echo ""
echo "=== [3/4] Figure generation check ==="
"$PYTHON_BIN" -W error scripts/generate_figures.py

echo ""
echo "=== [4/4] LaTeX build check ==="
if command -v tectonic >/dev/null 2>&1; then
  (cd paper && tectonic main.tex)
else
  echo "tectonic not found; skipping PDF rebuild."
fi

echo ""
echo "ALL CHECKS PASSED."
