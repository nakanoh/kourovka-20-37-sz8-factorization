#!/usr/bin/env bash
# Run from an extracted release. Keep any new logs outside the signed tree.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
ulimit -s 65536
sha256sum -c SHA256SUMS
python3 scripts/check_sources.py
bash scripts/check_input.sh
lean --version
lake --wfail build
lake build Challenge
mapfile -t modules < <(find Sz -name '*.lean' | sort | sed 's@/@.@g;s/\.lean$//')
lake env bash scripts/replay.sh "${modules[@]}" Challenge Solution
python3 scripts/check_axioms.py
if [[ ${1:-} == --local-comparator ]]; then
  bash scripts/compare.sh
else
  lake comparator
fi
echo 'PASS all release checks'
