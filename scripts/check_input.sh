#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
for name in sz70 sz140 verify; do
  log=$name
  if [[ $name == verify ]]; then log=verification; fi
  echo "$ python3 audit/kourovka_20_37/$name.py"
  tmp=$(mktemp)
  python3 "audit/kourovka_20_37/$name.py" | tee "$tmp"
  cmp "$tmp" "audit/kourovka_20_37/$log.log"
  rm "$tmp"
  echo "PASS exact replay of $log.log"
done
python3 scripts/generators.py
python3 scripts/check_order.py
python3 scripts/check_rows.py
python3 scripts/rectangles.py
