"""Select the algebraic inputs still unresolved after refinement."""
from batch import runs
from four import gs_witness
from generate import encode

open_ids = set()
for n in [20, 28, 32]:
    with open(f'raw/proof{n}') as f:
        for tokens in map(str.split, f):
            if tokens[1] != tokens[2]:
                open_ids.add(tokens[0])

for a in runs():
    if a['group'] not in {'stuck','four'} or a['id'] not in open_ids:
        continue
    n, s = int(a['n']), a['x']
    if a['group']=='four':
        h = encode(gs_witness([int(s[j:j+n//4],16) for j in range(0,len(s),n//4)]))
    else:
        h = a['witness']
    print(a['id'],n,s,h)
