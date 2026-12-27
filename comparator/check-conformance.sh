#!/usr/bin/env bash
# Offline pre-flight for the comparator gate. It does not replace the
# leanprover/comparator run, which checks that the statements of Challenge and
# Solution agree and rechecks the proofs with nanoda and the Lean kernel (see
# comparator/README.md and .github/workflows/comparator.yml).
#
# For each group comparator/<Group>/ the script
#   1. builds the group library (the Challenge and Solution modules);
#   2. runs axiom-audit.lean and checks that every theorem listed in
#      config.json is reported, and that its axioms are a subset of
#      {propext, Classical.choice, Quot.sound}.
#
# Usage:
#   comparator/check-conformance.sh             # all groups
#   comparator/check-conformance.sh Headline    # selected groups
#
# Needs lake and jq.
set -euo pipefail

ALL_GROUPS=(Headline)

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if [[ "$#" -gt 0 ]]; then
  SELECTED=("$@")
else
  SELECTED=("${ALL_GROUPS[@]}")
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/comparator-audit.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

FAILED=()
TOTAL=0

for g in "${SELECTED[@]}"; do
  DIR="comparator/$g"
  if [[ ! -d "$DIR" ]]; then
    echo "unknown group: $g (there is no directory $DIR)" >&2
    exit 2
  fi
  OUT="$WORK/$g.out"
  fail=0

  echo "== $g: building Challenge / Solution =="
  if ! lake build "$g"; then
    echo "FAIL[$g]: the group library did not build." >&2
    FAILED+=("$g")
    continue
  fi

  echo "== $g: axiom audit =="
  if ! lake env lean "$DIR/axiom-audit.lean" >"$OUT" 2>&1; then
    echo "FAIL[$g]: axiom-audit.lean reported an error:" >&2
    cat "$OUT" >&2
    FAILED+=("$g")
    continue
  fi
  cat "$OUT"

  COUNT=0
  while IFS= read -r name; do
    COUNT=$((COUNT + 1))
    if ! grep -Fq "'$name' " "$OUT"; then
      echo "FAIL[$g]: no axiom report for $name." >&2
      fail=1
    fi
  done < <(jq -r '.theorem_names[]' "$DIR/config.json")

  # Every axiom named between brackets must be one of the three permitted ones.
  BAD="$(tr '\n' ' ' <"$OUT" | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' \
    | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
  if [[ -n "$BAD" ]]; then
    echo "FAIL[$g]: axioms that are not permitted: $BAD" >&2
    fail=1
  fi

  if [[ "$fail" -ne 0 ]]; then
    FAILED+=("$g")
    continue
  fi
  TOTAL=$((TOTAL + COUNT))
  echo "OK[$g]: $COUNT theorems build and use only permitted axioms."
done

if [[ "${#FAILED[@]}" -ne 0 ]]; then
  echo "FAIL: ${FAILED[*]}" >&2
  exit 1
fi

echo "OK: $TOTAL comparator theorems build; axioms are within {propext, Classical.choice, Quot.sound}."
echo "    Agreement of the statements is checked by the leanprover/comparator run."
