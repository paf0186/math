#!/bin/bash
set -euo pipefail
lake build NearMiss NearMiss.Young
for audit in Audit SharpAudit MatchingAudit FamilyAudit ObstructionAudit SupportAudit CutoffAudit; do
    lake env lean -DwarningAsError=true "$audit.lean"
done
