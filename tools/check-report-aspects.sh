#!/usr/bin/env bash
# Drift check for the report aspect registry (docs/report/aspects.tsv).
# Fails loudly when a row names a missing file or Lean name, matching
# the gate discipline: incompleteness is named, never silent.
set -euo pipefail
ROOT="$(git rev-parse --show-toplevel)"
exec "$ROOT/tools/report-aspects.sh" --check
