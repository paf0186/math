"""Reproduce the Fourier search for the order 96 repair."""

from itertools import combinations, product
from random import Random
import numpy as np

def dot(x,y):
    return (x&y).bit_count()%2

def find_layouts():
    patterns = []
    signs = np.array([[1,1,1],[-1,1,1],[-1,1,1],[-1,1,1]])
    for big in combinations(range(12),4):
        sizes=np.ones(12,dtype=int)
        sizes[list(big)]=2
        coeff=(sizes.reshape(4,3)*signs)
        if (coeff*np.roll(coeff,1,axis=1)).sum()==0:
            patterns.append(sizes)
    return patterns, signs.reshape(12)

def build(q, shape, negative_multiplier):
    # Each word is a translated subset of the given additive direction.
    # Type 2 uses a pair, and type 1 a triple.
    if shape==2:
        subset=[0,q]
    else:
        subset=[u for u in range(8) if dot(u,q)==0 and u!=0]
    return np.array([negative_multiplier * (1-2*int(i in subset)) for i in range(8)])

def gs(blocks, reversal):
    a,b,c,d=blocks
    r=reversal
    return np.block([[a,b@r,c@r,d@r],[-b@r,a,-d.T@r,c.T@r],
                     [-c@r,d.T@r,a,-b.T@r],[-d@r,-c.T@r,b.T@r,a]])

def main():
    rng=Random(7109)
    layout,signs=find_layouts()
    print("layouts",len(layout),flush=True)
    if not layout:
        return
    walsh=np.array([[1-2*dot(i,j) for j in range(8)] for i in range(8)])
    pset = [x for x in product(range(1,8),repeat=4) if x[0]^x[1]^x[2]^x[3]==0]
    shift = np.array(list(product(range(8), repeat=2)))
    mask = (walsh[shift,1:])
    def all_terms(v):
        a,b,c = v[:,1:]
        bb,cc=b*mask[:,0],c*mask[:,1]
        return list(map(tuple, a*bb + a*cc + bb*cc))

    for trial in range(15000):
        sizes=rng.choice(layout)
        ps=rng.choice(pset)
        ts=sum(([k]*((4-sum(not dot(k,p) for p in ps))//2) for k in range(1,8)),[])
        rng.shuffle(ts)
        bit=iter(ps)
        small=iter(ts)
        words=np.array([build(next(bit) if typ==2 else next(small),typ,s)
                        for typ,s in zip(sizes,signs)])
        coeff = words @ walsh // 2
        assert np.all((coeff*coeff).sum(axis=0)==24)
        terms=[all_terms(v) for v in coeff.reshape(4,3,8)]
        lhs={}
        for i,a in enumerate(terms[0]):
            for j,b in enumerate(terms[1]):
                key=tuple(x+y for x,y in zip(a,b))
                lhs[key]=i,j
        for k,c in enumerate(terms[2]):
            for l,d in enumerate(terms[3]):
                key=tuple(-x-y for x,y in zip(c,d))
                if key in lhs:
                    picked=[*lhs[key],k,l]
                    for row,idx in enumerate(picked):
                        for slot,o in enumerate(shift[idx],1):
                            words[3*row+slot]=words[3*row+slot,np.arange(8)^o]
                    w=words.reshape(4,3,8)
                    big=[np.array([[v[(q-p)%3,i^j] for q in range(3) for j in range(8)]
                           for p in range(3) for i in range(8)]) for v in w]
                    rev=np.eye(24,dtype=int)[[(-p%3)*8+i for p in range(3) for i in range(8)]]
                    h=gs(big,rev)
                    bb=[np.array([[v[(q-p)%3] for q in range(3)] for p in range(3)])
                        for v in signs.reshape(4,3)]
                    b=gs(bb,np.eye(3,dtype=int)[[0,2,1]])
                    assert np.array_equal(h@h.T,96*np.eye(96,dtype=int))
                    assert np.array_equal(b@b.T,12*np.eye(12,dtype=int))
                    assert int((h*np.repeat(np.repeat(b,8,axis=0),8,axis=1)).sum())==3072
                    print("exact!",trial,sizes.tolist(),picked,flush=True)
                    print("word masks", (w<0)@(1<<np.arange(8)),flush=True)
                    return
    print("no exact layout found")

if __name__ == "__main__":
    main()
