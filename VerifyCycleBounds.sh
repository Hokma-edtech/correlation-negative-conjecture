#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 WagnerGramCheck.py
python3 LadderIdentity.py
python3 IncidentPaths.py
python3 ReducedCycles.py
python3 NineBlocks.py
python3 NineCharges.py
python3 NineLiftCheck.py "$tmp/coefficients"
"${CXX:-c++}" -std=c++17 -O2 NineDegreeTwelve.cpp -o "$tmp/residual"
"$tmp/residual" "$tmp/coefficients"
python3 NinePositiveCheck.py
