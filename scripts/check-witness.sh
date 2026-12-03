#!/usr/bin/env bash
# Builds the separate libraries of scripts/boundaries.toml ([[lib]] with `separate = true`: today the witness
# library ConsensusLeanWitness) and gates them like check.sh step 3b gates the tests: every declaration of each
# library, in the import closure of its root, depends only on propext, Classical.choice and Quot.sound (no
# sorryAx, no native_decide, no declared axiom). check.sh never builds them; its source-level steps (2, 2b, 7)
# still check them. docs/checks.md "Witness library".
#
# Their kernel check needs more memory than the default 16 GB tier, so on a machine with `job` (ethlabs-box) the
# script runs itself as `job --heavy --mem $WITNESS_MEM <scope> witness` (default 24G, scope
# $WITNESS_SCOPE or eth-consensus-lean) and returns at once; the result is the job's log and
# $RUN_DIR/witness-result. WITNESS_NO_JOB=1 runs it in place (inside a job, or on a large enough machine).
#
# As check.sh, it restores unchanged modules from Lake's artifact cache (LAKE_RESTORE_ARTIFACTS; without it, a
# cached module leaves no .olean in this tree and the audit cannot load it). So a witness already built elsewhere
# with the same inputs is restored, not re-checked by the kernel. WITNESS_FRESH=1 builds the separate libraries
# with the artifact cache off: their modules missing from this tree's .lake/build compile here, kernel check
# included (their imports should already be built, e.g. by check.sh).
#
# Usage: scripts/check-witness.sh
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

if [[ -z "${WITNESS_NO_JOB:-}" && -z "${JOB_SCRATCH:-}" ]] && command -v job >/dev/null; then
  exec job --heavy --mem "${WITNESS_MEM:-24G}" "${WITNESS_SCOPE:-eth-consensus-lean}" witness -- \
    env WITNESS_NO_JOB=1 WITNESS_FRESH="${WITNESS_FRESH:-}" "$PWD/scripts/check-witness.sh"
fi

mapfile -t libs < <(python3 -I -c 'import tomllib
c = tomllib.load(open("scripts/boundaries.toml", "rb"))
print("\n".join(l["name"] for l in c["lib"] if l.get("separate") is True))' | awk NF)
((${#libs[@]})) || { echo "check-witness: no separate lib in scripts/boundaries.toml" >&2; exit 2; }

result() { echo "$1"; [[ -z "${RUN_DIR:-}" ]] || echo "$1 ($(git rev-parse --short HEAD))" >"$RUN_DIR/witness-result"; }

export LAKE_RESTORE_ARTIFACTS=true
[[ -z "${WITNESS_FRESH:-}" ]] || export LAKE_ARTIFACT_CACHE=false
echo "--- build: ${libs[*]} (--wfail --iofail${WITNESS_FRESH:+; artifact cache off}) ---"
t="$(mktemp)"
if ! /usr/bin/time -o "$t" -f '  build: %e s, max RSS %M KB' lake build --wfail --iofail "${libs[@]}" axiom-audit; then
  cat "$t"; rm -f "$t"; result "check-witness: FAILED (build)"; exit 1
fi
cat "$t"; rm -f "$t"
rc=0
for l in "${libs[@]}"; do
  echo "--- axiom audit: every declaration of $l in the closure of $l ---"
  if [[ ! -d "$l" ]] || [[ -z "$(find "$l" -name '*.lean' -print -quit)" ]]; then
    echo "  NOTE  $l has no module but its root: nothing to audit"; continue
  fi
  lake exe axiom-audit --root "$l" --modules "$l" || rc=1
done
((rc == 0)) && result "check-witness: PASSED (${libs[*]})" || result "check-witness: FAILED (axiom audit)"
exit "$rc"
