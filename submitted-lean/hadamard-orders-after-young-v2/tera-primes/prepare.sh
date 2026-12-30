#!/bin/bash
# Import the external proof at the audited revision.
set -euo pipefail
cd "$(dirname "$0")"
src=https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs
file=Conjectures/QuadraticPrimes/LeventGrhRootProgressions.lean
sha=412528e3e6986750022da978499ad28b84195ccdd2e7ff13b38b04c4582be710
mkdir -p .lake
curl -fsSL --retry 2 "$src/79306879f3475bbd0b984b1d96b944b4eb342a72/lean/$file" -o .lake/GrhRoot.lean
echo "$sha  .lake/GrhRoot.lean" | sha256sum --check
cp .lake/GrhRoot.lean GrhRoot.lean
