#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' ./*.lean; then
    echo "Unexpected proof shortcut or axiom declaration" >&2
    exit 1
fi
lean --version
lake build Obstruction Tail
lake env leanchecker Obstruction Tail

audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
import re
import sys
from pathlib import Path

names = re.findall(r"^#print axioms (Shifted\.\w+)$", Path("Audit.lean").read_text(), re.M)
if len(names) != 28 or len(set(names)) != 28:
    sys.exit("Expected 28 distinct declarations")
output = " ".join(Path(sys.argv[1]).read_text().split())
rows = re.findall(r"'(Shifted\.\w+)' depends on axioms: \[([^\]]+)\]", output)
if [name for name, _ in rows] != names:
    sys.exit("Incomplete or unexpected axiom report")
for name, raw in rows:
    if set(map(str.strip, raw.split(","))) != {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit(f"Unexpected axiom set for {name}: {raw}")
print("Verified all 28 axiom sets.")
PY
