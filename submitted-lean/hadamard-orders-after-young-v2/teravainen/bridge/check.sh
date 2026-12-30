#!/bin/bash
# Run after the parent and tera-primes checks.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use lake env bash check.sh}"
export LEAN_NUM_THREADS=4
out=$(realpath -m "${1:-$PWD/.lake/build/lib/lean}")
mkdir -p "$out/TeravainenBridge"
export LEAN_PATH=$out:$LEAN_PATH

check_module() {
	local name=$1
	echo "Checking $name"
	lean -j4 -DautoImplicit=false -DwarningAsError=true \
		-o "$out/$name.olean" "$name.lean"
}

for name in Geometry Products Ranges Variation Grouping Factors Packets \
		Classification Divisors Majorant Moments; do
	check_module "TeravainenBridge/$name"
done
check_module InputsAudit
check_module TeravainenBridge
check_module BridgeAudit
