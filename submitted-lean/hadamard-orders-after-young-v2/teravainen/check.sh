#!/bin/bash
# Run with lake env bash check.sh after building the port.
set -euo pipefail
cd "$(dirname "$0")"

: "${LEAN_PATH:?Run with lake env bash check.sh}"
export LEAN_NUM_THREADS=4
out=${1:-"$PWD/.lake/build/lib/lean"}
out=$(realpath -m "$out")
mkdir -p "$out/Teravainen" "$out/TeraSieve"
export LEAN_PATH=$out:${PORT_EXTRA:+$PORT_EXTRA:}$LEAN_PATH

check_module() {
	local root=$1
	local name=$2
	echo "Checking $name"
	lean -j4 -DautoImplicit=false -DwarningAsError=true -R "$root" \
		-o "$out/$name.olean" "$root/$name.lean"
}

for name in Inputs Cubes Count Faces Bounds Labels Blocks Lengths NoZero; do
	check_module . "Teravainen/$name"
done
for name in TeraSieve/{Region,Brun,Local,Models,Euler,Depth,Estimate} \
		TeraSieve TeraSieveAudit; do
	check_module ../tera-sieve "$name"
done
check_module . SieveAudit
for name in Malcev Metric Factor; do
	check_module . "Teravainen/$name"
done
check_module . GeometryAudit
check_module . Teravainen/Identity
check_module . Teravainen/Dyadic
check_module . Teravainen/Packets
check_module . Teravainen/Partition
check_module . IdentityAudit
for name in Large Uniformity Forms Transfer; do
	check_module . "Teravainen/$name"
done
check_module . Teravainen
check_module . Audit
