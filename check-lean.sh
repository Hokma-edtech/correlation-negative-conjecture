#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for unit in ForestReduction Interface Assembly Gluing RankConvolution Stars StarsEnumeration ExactTerminal Mixture IntegerCriterion Inertia OrientedStar MatrixBarrier Pinned Profile TreePinning VertexSum CrossSquare Audit
do
    printf 'Checking %s.lean\n' "$unit"
    lean --trust=0 -o "$tmp/$unit.olean" "$unit.lean"
done
