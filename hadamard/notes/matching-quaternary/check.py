"""Run with Python 3. No dependencies. Checks the witnesses in README.md.
Optionally specify the path to the repository's pair3.txt as argument one.
All complex scalars are integer pairs. No floating point arithmetic.
"""
import sys
from itertools import combinations

cases = [
    (9,  "...---+-. .-.+..++-", "---.....+ -.-.+-...", "ijj-+i++i i+i+ij++-"),
    (17, "...+-...+-+++++-- ..+-...--....-.+-", "+--..---......... +-..+-+..+---.+..",
         "jjj+-iii++-+i+--+ ii--jij--jiij-i-+"),
    (17, ".+..++.++---++-+- ...+.....-..+.+.+", "+.-+..-.......... +-+.----+.--.-.+.", None),
]

def check(ok):
    if not ok:
        raise ValueError("Failed witness check")

def matrix(code):
    values = {'.':(0,0), '+':(1,0), '-':(-1,0), 'i':(0,1), 'j':(0,-1)}
    x,y = [[values[s] for s in word] for word in code.split()]
    m = len(x)
    check(len(y)==m)
    ans = []
    for k in range(m):
        ans.append([a[(l-k)%m] for a in (x,y) for l in range(m)])
    for k in range(m):
        ans.append([(e*u,-e*v) for e,a in [(-1,y),(1,x)] for l in range(m)
                    for u,v in [a[(k-l)%m]]])
    return ans

def real(code):
    z = matrix(code)
    check(all(v==0 for row in z for u,v in row))
    return [[u for u,v in row] for row in z]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def weighing(a,k):
    check(all(dot(x,y)==k*(i==j) for i,x in enumerate(a) for j,y in enumerate(a)))

def quaternary(z):
    check(all(a*a+b*b==1 for row in z for a,b in row))
    for x,y in combinations(z,2):
        check(sum(a*c+b*d for (a,b),(c,d) in zip(x,y))==0)
        check(sum(b*c-a*d for (a,b),(c,d) in zip(x,y))==0)

for label,(m,aa,bb,qq) in zip('ABC',cases):
    a,b = real(aa),real(bb)
    check(len(a)==len(b)==2*m)
    weighing(a,m+1)
    weighing(b,m-1)
    check(all(abs(x)+abs(y)==1 for r,s in zip(a,b) for x,y in zip(r,s)))
    if label=='A' and len(sys.argv)>1:
        with open(sys.argv[1]) as f:
            check(next(f).split()[:2]==['9','3'])
            check([list(map(int,line.split())) for line in f if line.strip()]==a+b)
    if qq:
        q=matrix(qq)
        check(len(q)==2*m)
        quaternary(q)
        change=[[abs(x)!=abs(v) for x,(u,v) in zip(r,s)] for r,s in zip(b,q)]
        check(all(sum(row)==1 for row in change))
        check(all(sum(col)==1 for col in zip(*change)))
        print(label, "weighing pair and quaternary matrix verified, switches:",2*m)
    else:
        z=[[1-2*abs(x) for x in row] for row in b]
        check(max(abs(dot(x,y)) for x,y in combinations(z,2))==14)
        cols=list(zip(*z))
        edges=[(i,j) for i,j in combinations(range(2*m),2) if abs(dot(cols[i],cols[j]))==22]
        check(sorted(k for e in edges for k in e)==list(range(2*m)))
        print(label, "weighing pair verified, max row correlation 14, disjoint column pairs at 22:",len(edges))
        minority = [{k for k,(i,j) in enumerate(edges)
                     if x[i]*x[j]*dot(cols[i],cols[j])<0} for x in z]
        check(min(len(set.union(*t)) for t in combinations(minority,4))==6)
        print(label, "any four omitted rows meet the minority in at least six pairs")
