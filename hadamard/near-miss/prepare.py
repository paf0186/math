"""Partition independent exact searches. No shared state between shards."""
import sys
from batch import runs

order, jobs = map(int, sys.argv[1:])
files = [open(f'raw/hard{order}.{j}', 'w') for j in range(jobs)]
count = 0
for a in runs():
    if order > 16 and a['group'] not in {'four', 'iid5', 'stuck'}:
        continue
    if int(a['n']) == order and a['lo'] != a['hi']:
        print(*(a[k] for k in ('id', 'n', 'lo', 'hi', 'x', 'witness')),
              file=files[count % jobs])
        count += 1
for f in files:
    f.close()
