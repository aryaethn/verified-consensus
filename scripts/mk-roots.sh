#!/usr/bin/env bash
# Regenerate the import-only roots without applying the source-file length bound to them.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for L in ConsensusLean ConsensusLeanTest; do
  # mk_all returns the number of updated files, not a success/failure status.
  lake exe mk_all --lib "$L" --module || true
  printf '\n%s\n' 'set_option linter.style.longFile 0  -- generated import-only root: length grows with the library' >> "$L.lean"
done
