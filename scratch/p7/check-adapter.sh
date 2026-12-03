#!/usr/bin/env bash
# Elaborate the adapter sketch: on a checkout of work/epbs-m4-as4 (for Spec/CallLog), with RunCore.lean
# prepended. Run from the repository root; leaves the checkout as it found it.
set -euo pipefail
here=scratch/p7
tmp=$(mktemp -d)
cp "$here"/RunCore.lean "$here"/Adapter.lean "$tmp"/
back=$(git rev-parse --abbrev-ref HEAD)
git checkout -q --detach fb727c25a
trap 'git checkout -q "$back"' EXIT
mkdir -p "$here"
{ echo 'import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog'
  echo 'import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model'
  grep -v '^import' "$tmp"/RunCore.lean
  grep -v '^import' "$tmp"/Adapter.lean; } > "$here"/AdapterCheck.lean
lake lean "$here"/AdapterCheck.lean
