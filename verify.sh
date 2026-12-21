#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

# Limit the Mathlib download to the modules imported by the proof.
imports=()
while read -r module; do
  imports+=("$module")
done < <(awk '/^import Mathlib\./ { print $2 }' SmoothEnergy.lean)
test "${#imports[@]}" -gt 0
lake exe cache get "${imports[@]}"
lake build SmoothEnergy
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/StatementAudit.olean StatementAudit.lean
lake env leanchecker -v SmoothEnergy
lake env leanchecker -v StatementAudit
