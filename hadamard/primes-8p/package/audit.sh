#!/usr/bin/env bash
# Invoke after prepare.sh. Optional arguments select individual audit files.
set -euo pipefail
cd "$(dirname "$0")"
. ../../../tools/lean-env.sh
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
if [ "$#" = 0 ]; then
    shopt -s globstar nullglob
    set -- Package/**/*Audit.lean
    if [ "$#" = 0 ]; then echo 'No audit file found' >&2; exit 1; fi
fi
modules=()
for file in "$@"; do
    test -f "$file"
    module=${file%.lean}
    modules+=("${module//\//.}")
done
lake build "${modules[@]}"
mkdir -p .lake/audits
lake env bash -ec '
    for file in "$@"; do
        echo "Checking $file"
        log=.lake/audits/${file//\//.}.log
        lean -j2 -DautoImplicit=false "$file" >"$log" 2>&1 || { cat "$log"; exit 1; }
        cat "$log"
        python3 check-audit.py "$file" "$log"
    done
' bash "$@"
