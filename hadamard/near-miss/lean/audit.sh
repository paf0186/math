#!/bin/bash
set -euo pipefail
lake build NearMiss NearMiss.Young NearMiss.Mark
for audit in Audit SharpAudit MatchingAudit FamilyAudit ObstructionAudit SupportAudit CutoffAudit MarkAudit; do
    lake env lean -DwarningAsError=true "$audit.lean"
done
