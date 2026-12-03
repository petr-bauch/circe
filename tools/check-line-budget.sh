#!/usr/bin/env bash
# Line-budget gate: every Circe/**/*.lean file must stay under ~2.5k lines.
# Report-only by default; pass --check to fail on violations.
set -euo pipefail
cd "$(dirname "$0")/.."
LIMIT="${LIMIT:-2500}"
VIOLATIONS=$(find Circe -name "*.lean" -exec wc -l {} + | grep -v " total$" | sort -rn | awk -v lim="$LIMIT" '$1>lim {print}')
if [ -z "$VIOLATIONS" ]; then
  echo "LINE-BUDGET-OK (all Circe files <= $LIMIT lines)"
else
  echo "Over-budget files (>$LIMIT lines):"
  echo "$VIOLATIONS"
  echo "---"
  echo "Near-threshold files (>2000 lines):"
  find Circe -name "*.lean" -exec wc -l {} + | grep -v " total$" | sort -rn | awk -v lim="$LIMIT" '$1>2000 && $1<=lim {print}'
  if [ "${1:-}" = "--check" ]; then
    exit 1
  fi
fi
