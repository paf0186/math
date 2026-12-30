#!/bin/bash
# commit.sh DIR: commit the draft and wait until it leaves processing.
set -u
cd "$1" && source "$(dirname "$(readlink -f "$0")")/hx.sh"
D=$(cat draft.id)
hx POST /submissions/$D/commit commit -H "Content-Type: application/json" --data-binary '{}'
python3 -I -c "import json;r=json.load(open('commit.json'));print({k:r.get(k) for k in ('status','workIdentifier','versionId','rejectionReasonCode')})"
for i in $(seq 1 60); do sleep 20; hx GET /submissions/$D st > /dev/null; s=$(python3 -I -c "import json;print(json.load(open('st.json'))['status'])"); case $s in processing|compiling|screening|queued|under_review) ;; *) break ;; esac; done
python3 -I -c "
import json;r=json.load(open('st.json'))
print('status', r['status'], 'work', r.get('workIdentifier'), 'rejection', r.get('rejectionReasonCode'), r.get('rejectionExplanation'))
print([(j['kind'],j['status'],j.get('errorCode')) for j in r.get('jobs',[])])"
