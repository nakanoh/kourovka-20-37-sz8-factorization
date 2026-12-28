#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
ulimit -s 65536
for m in "$@"; do
  printf '$ leanchecker --verbose %s\n' "$m"
  leanchecker --verbose "$m"
  printf 'PASS %s\n' "$m"
done
