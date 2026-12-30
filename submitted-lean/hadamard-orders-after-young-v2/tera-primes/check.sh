#!/bin/bash
# Run with the owner's Teravainen project and the port on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use lake env bash ../tera-primes/check.sh in teravainen}"
export LEAN_NUM_THREADS=4
out=$(realpath -m "${1:-$PWD/.lake/build/lib/lean}")
mkdir -p "$out/TeraPrimes"
export LEAN_PATH=$out:${PORT_EXTRA:+$PORT_EXTRA:}$LEAN_PATH

check_module() {
	local name=$1
	echo "Checking $name"
	lean -j4 -DautoImplicit=false -DwarningAsError=true \
		-o "$out/$name.olean" "$name.lean"
}

[[ -f GrhRoot.lean ]] || ./prepare.sh
echo "Checking GrhRoot"
lean -j4 -DautoImplicit=false -o "$out/GrhRoot.olean" GrhRoot.lean
for name in Intervals Arithmetic Brun Growth Model Window Scales PrimeSum \
		Major Nil Inverse Partition Freeze Plain Types Components Twist \
		Variation Dyadic Estimates Descent; do
	check_module "TeraPrimes/$name"
done
check_module TeraPrimes
check_module TeraPrimes/Audit
check_module TeraPrimes/PrimeAudit
check_module TeraPrimesAudit
