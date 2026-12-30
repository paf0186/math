"""Complete the four-circulant rectangle check at order 28."""
from functools import lru_cache


def columns(x):
    return [sum(((a >> j) & 1) << i for i, a in enumerate(x)) for j in range(28)]


@lru_cache(None)
def remaining_sizes():
    # Both smaller sides are at least five after the wide search.
    for r in range(5,15):
        s = 28-r
        # Odd column count. Every crossing dot now has magnitude >= 2.
        assert 4*r*s >= 16*2*r
        if r % 2:
            continue  # transpose and use the same test
        for a in range(r+1):
            for b in range(s+1):
                # Even counts. The mod 8 change is four on two blocks.
                area = a*b+(r-a)*(s-b)
                edges = min(a*b, 2*a, 2*b) + min((r-a)*(s-b), 2*(r-a), 2*(s-b))
                assert area >= 2*edges


def certify(x, a):
    assert a['n']==28 and a['group']=='four' and a['wide_steps']==0
    for rows in (x,columns(x)):
        for i,u in enumerate(rows):
            dots = [abs(28-2*(u ^ v).bit_count()) for j,v in enumerate(rows) if j!=i]
            assert sorted(dots) == [0]*25+[4,4]
    remaining_sizes()
