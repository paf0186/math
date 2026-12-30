#!/bin/bash
# Run from this directory with the Teravainen and after-Young imports on LEAN_PATH.
set -euo pipefail

: "${LEAN_PATH:?Set LEAN_PATH to the compiled dependencies}"
out=${1:-.lake/build/lib/lean}
mkdir -p "$out/TeraSieve"
export LEAN_PATH=$out:$LEAN_PATH
export LEAN_NUM_THREADS=4

for mod in TeraSieve/{Region,Brun,Local,Models,Euler,Depth,Estimate} \
		TeraSieve TeraSieveAudit; do
	echo "Checking $mod"
	lean -j4 -DautoImplicit=false -DwarningAsError=true \
		-o "$out/$mod.olean" "$mod.lean"
done
