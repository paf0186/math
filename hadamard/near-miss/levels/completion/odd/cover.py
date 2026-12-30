"""Select a covering family, always taking a largest gain."""
from heapq import heapify, heappop, heappush
import sys

M = 1 << 18
N = M // 2


def masks(a, b):
    free = a ^ (M-1)
    f = free
    while True:
        i = b | f
        yield i if i < N else i ^ (M-1)
        if not f:
            break
        f = (f-1) & free


def main():
    pool = []
    for line in sys.stdin:
        a, b, *e = map(int, line.split())
        pool.append((-(1 << (18-a.bit_count())), a, b, e))
    heapify(pool)
    seen = bytearray(N)
    while pool:
        c, a, b, e = heappop(pool)
        r = [u for u in masks(a, b) if not seen[u]]
        if not r:
            continue
        if len(r) < -c:
            heappush(pool, (-len(r), a, b, e))
            continue
        for u in r:
            seen[u] = 1
        print(a, b, *e)
    assert all(seen)


if __name__ == '__main__':
    main()
