#!/usr/bin/env bash
# Run after prepare.sh. Check the endpoints as well as the pieces.
set -euo pipefail
cd "$(dirname "$0")"
. ../../../tools/lean-env.sh
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
lake build Signed
lake env bash -ec '
    for file in Audit.lean Signed/StartAudit.lean Signed/CorrectAudit.lean \
            Signed/MatchAudit.lean Signed/AssembleAudit.lean AssemblyAudit.lean \
            StatementAudit.lean; do
        echo "Checking $file"
        lean -j2 -DautoImplicit=false "$file"
    done
'
