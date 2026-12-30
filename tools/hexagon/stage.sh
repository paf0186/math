#!/bin/bash
# stage.sh DIR: create the draft, upload main.tex, build the preview, fetch the preview PDF.
set -u
cd "$1" && source "$(dirname "$(readlink -f "$0")")/hx.sh"
KEY=$(python3 -I -c "import uuid;print(uuid.uuid4())"); echo "$KEY" > idem.key
hx POST /submissions create -H "Content-Type: application/json" -H "Idempotency-Key: $KEY" --data-binary @meta.json
D=$(python3 -I -c "import json;r=json.load(open('create.json'));print(r.get('id') or r.get('draftId') or r.get('submission',{}).get('id',''))")
[ -n "$D" ] || { python3 -I -c "import json;r=json.load(open('create.json'));print({k:v for k,v in r.items() if k!='abstract'})"; exit 1; }
echo "$D" > draft.id; echo "draft $D"
SZ=$(stat -c %s main.tex)
python3 -I -c "import json,sys; json.dump({'kind':'source','filename':'main.tex','relativePath':'main.tex','contentType':'application/x-tex','sizeBytes':int(sys.argv[1])},open('up.json','w'))" $SZ
hx POST /submissions/$D/uploads upload -H "Content-Type: application/json" --data-binary @up.json
U=$(python3 -I -c "import json;r=json.load(open('upload.json'));print(r.get('id') or r.get('uploadId') or r.get('upload',{}).get('id',''))")
[ -n "$U" ] || { cat upload.json; exit 1; }
echo "$U" > upload.id
hx PUT /submissions/$D/uploads/$U/parts/1 part1 -H "Content-Type: application/octet-stream" --data-binary @main.tex
hx POST /submissions/$D/uploads/$U/complete complete -H "Content-Type: application/json" --data-binary '{}'
hx POST /submissions/$D/preview prevq -H "Content-Type: application/json" --data-binary '{}'
for i in $(seq 1 40); do sleep 10; hx GET /submissions/$D/preview prev > /dev/null; st=$(python3 -I -c "import json;print(json.load(open('prev.json'))['preview']['status'])"); [ "$st" != queued ] && [ "$st" != running ] && break; done
echo "preview status: $st"
curl -sS -H @"$HDR" -A "hexagon-submit/1.0 (curl)" -o preview.pdf -w "pdf %{http_code}\n" $API/submissions/$D/preview/pdf
curl -sS -H @"$HDR" -A "hexagon-submit/1.0 (curl)" -o preview.log -w "log %{http_code}\n" $API/submissions/$D/preview/log
pdfinfo preview.pdf 2>/dev/null | grep Pages; pdfinfo local.pdf | grep Pages
grep -i -c "undefined" preview.log
diff <(pdftotext -layout local.pdf - | tr -s ' ') <(pdftotext -layout preview.pdf - | tr -s ' ') | grep -c '^[<>]'
