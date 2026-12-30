#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/gate0"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

test -s cutoffs/constants.json
python3 cutoffs/verify.py
python3 witnesses/verify.py --write-constants "$tmp/constants.json"
diff -u witnesses/constants.json "$tmp/constants.json"

for packet in cutoffs witnesses; do
    status=0
    python3 "$packet/verify.py" --self-test > "$tmp/fault" || status=$?
    cat "$tmp/fault"
    if [[ $status != 10 ]] || ! grep -q '^VIOLATION:' "$tmp/fault"; then
        echo "Failed to detect planted fault in $packet" >&2
        exit 1
    fi
done
python3 cutoffs/verify.py --self-test control | grep '^CONTROL_OK'
python3 witnesses/verify.py --control-only | grep '^CONTROL_OK'
echo "Gate 0 passed for both packets."
