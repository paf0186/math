from pathlib import Path
v,u=([list(map(int,row.split())) for row in Path('pair15.txt').read_text().splitlines()[i:i+16]] for i in (1,17))
def dot(r,s):return sum(a*b for a,b in zip(r,s))
allm=set()
for row in Path('odd-witnesses.txt').read_text().splitlines():
    supp,base,*w=map(int,row.split())
    assert len(w)==16 and all(x%2==1 for x in w) and dot(w,w)==56
    y=[dot(r,w) for r in v]
    assert supp==sum(1<<i for i,t in enumerate(y) if t%7)
    assert not base&~supp
    z=[t*(-1 if base>>i&1 else 1) for i,t in enumerate(y)]
    assert all(dot(r,z)%7==0 for r in zip(*u))
    f=65535^supp
    s=f
    while True:
        allm.update([s|base,65535^(s|base)])
        if not s:break
        s=(s-1)&f
print(len(allm))
assert len(allm)==65536
