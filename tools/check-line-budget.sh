#!/usr/bin/env bash
# Line-budget gate: every Circe/**/*.lean file must stay under the limit.
# Fails on violations by default; pass --report for report-only output.
# LIMIT env overrides the 2400-line working threshold (budget: 2500).
set -euo pipefail
cd "$(dirname "$0")/.."
LIMIT="${LIMIT:-2400}"
VIOLATIONS=$(find Circe -name "*.lean" -exec wc -l {} + | grep -v " total$" | sort -rn | awk -v lim="$LIMIT" '$1>lim {print}')
if [ -z "$VIOLATIONS" ]; then
  echo "LINE-BUDGET-OK (all Circe files <= $LIMIT lines)"
else
  echo "Over-budget files (>$LIMIT lines):"
  echo "$VIOLATIONS"
  echo "---"
  echo "Near-threshold files (>2000 lines):"
  find Circe -name "*.lean" -exec wc -l {} + | grep -v " total$" | sort -rn | awk -v lim="$LIMIT" '$1>2000 && $1<=lim {print}'
  if [ "${1:-}" != "--report" ]; then
    exit 1
  fi
fi
