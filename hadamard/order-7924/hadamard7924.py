#!/usr/bin/env python3
"""Construct H(7924) from four short words. Python >= 3.10, standard library.

python hadamard7924.py                     # generate and check every row pair
python hadamard7924.py --write h7924.int8  # also save row-major +1/-1 bytes
python hadamard7924.py --check h7924.int8  # verify any such matrix directly
python hadamard7924.py --check H7924.txt   # or one line per row of + and -
"""
import argparse
import hashlib
import itertools
import math
from pathlib import Path

h, p = 71, 1973
a, w, m = p + 1, p + 15, p + 8
n = 4*m
D = {1, 2, 4}
WORDS = ["XYYyyYyYYyy", "YZYYYyYyyzy", "XYYyyyYyyyY", "YYzYZyyYYyZ"]
EXPECTED = "554a101157ed2786971c38f15414431237813793ebc473178ee854cd55d237fa"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def certificate():
    # Indices 1..10 designate 7^i times the subgroup of order seven.
    idx = [0]*h
    for i in range(70):
        idx[pow(7, i, 71)] = 1 + i % 10
    require(idx.count(0) == 1 and all(idx.count(i) == 7 for i in range(1, 11)),
            "Bad multiplicative classes")
    words = [[s[j] for j in idx] for s in WORDS]
    for weights, target in [((1, 2, 0), 990), ((3, -1, 7), 1980)]:
        values = dict(zip("XYZ", weights))
        values.update({c.lower(): -v for c, v in list(values.items())})
        seq = [[values[c] for c in row] for row in words]
        for t in range(h):
            corr = sum(x[i]*x[(i+t) % h] for x in seq for i in range(h))
            require(corr == (target if t == 0 else 0), "Correlation mismatch")
    return words


def first_block():
    # A, B, C, D are numbered 1..4. The sign on the number negates
    # the entire block. Directions are encoded by the location in GS.
    gs = [[1, 2, 3, 4], [-2, 1, -4, 3],
          [-3, 4, 1, -2], [-4, -3, 2, 1]]
    words = certificate()
    # Group the support of the X coefficient into pairs.
    outer = [(b, i) for t in (0, 1) for j in range(h)
             for b, i in ((t, j), (t+2, -j % h))]
    alphabet = {"X": [int(k in D) for k in range(7)],
                "Y": [1 if k in D else -1 for k in range(7)], "Z": [1]*7}
    P = [[0]*w for _ in range(w)]
    for r, (b, i) in enumerate(outer):
        for s, (c, j) in enumerate(outer):
            loc = j-i if b == c else (-i-j if b*c == 0 else i+j)
            entry = gs[b][c]
            ch = words[abs(entry)-1][loc % h]
            sign = (1 if entry > 0 else -1)*(1 if ch.isupper() else -1)
            seven = alphabet[ch.upper()]
            for x in range(7):
                row = P[14*(r//2)+2*x+r%2]
                start = 14*(s//2)+s%2
                for y in range(7):
                    row[start+2*y] = sign*seven[(y-x) % 7]
    return P


def second_block():
    # g = 2 + sqrt(2) in F_p[sqrt(2)], using the indicated ordered basis.
    require(all(p % q for q in range(2, math.isqrt(p)+1)), "p is composite")
    chi = [-1]*p
    for v in range(1, p):
        chi[v*v % p] = 1
    chi[0] = 0
    require(chi[2] == -1, "2 must be a nonsquare")
    pts = []
    x, y = 1, 0
    for _ in range(a):
        pts.append((x, y))
        x, y = (2*x+2*y) % p, (x+2*y) % p
    require((x, y) == (2, 0) and all(y for _, y in pts[1:]), "Bad orbit")
    perm = [(r + (2*a//7)*i + (a//2)*t) % a
            for r in range(a//14) for i in range(7) for t in range(2)]
    require(sorted(perm) == list(range(a)), "Bad ordering")
    ordered = [pts[i] for i in perm]
    C = [[chi[(x*v-y*u) % p] for u, v in ordered] for x, y in ordered]

    # V = (I + J) F, Vp = (I + J) F^T. T^a = -I.
    def sparse(direction):
        V = [[0]*a for _ in range(a)]
        inv = [0]*a
        for i, j in enumerate(perm):
            inv[j] = i
        for col, j in enumerate(perm):
            for d, t in itertools.product((0, 1, 2, 4), (0, 1)):
                k = j + direction*(2*a//7)*d + t*(a//2)
                wraps, r = divmod(k, a)
                V[inv[r]][col] = (-1 if d == 0 else 1)*(-1 if wraps % 2 else 1)
        return V

    return C, sparse(-1), sparse(1)


def construct():
    P = first_block()
    C, V, Vp = second_block()

    def ident(i):
        row = [0]*w
        row[i] = 1
        return row

    def first(i):
        if i < w:
            return P[i] + ident(i) + [0]*(2*a)
        k = i-w
        return ident(k) + [-row[k] for row in P] + [0]*(2*a)

    def second(i):
        if i < a:
            return [0]*(2*w) + C[i] + V[i]
        k = i-a
        return [0]*(2*w) + Vp[k] + [-v for v in C[k]]

    # Rows remain in their original slots. The first column slot for
    # each label lies in [0, 2*m). The other lies in [2*m, 4*m).
    other = list(range(2*w, 2*w+a)) + list(range(w+a, 2*w)) + list(range(2*w+a, n))
    rows = [None]*n

    def fill(z):
        for i, j in enumerate(other):
            z[i], z[j] = z[i]+z[j], z[i]-z[j]
        return bytes(v & 255 for v in z)

    def pair(i, j, x, y):
        rows[i] = fill([s+t for s, t in zip(x, y)])
        rows[j] = fill([s-t for s, t in zip(x, y)])

    for i in range(a):
        pair(i, 2*w+a+i, first(i), second(a+i))
        pair(w+i, 2*w+i, first(w+i), second(i))
    for i in range(a, w):
        pair(i, w+(i ^ 1), first(i), first(w+(i ^ 1)))
    return b"".join(rows)


def check(raw):
    # No use of the certificate, the construction, or its claimed digest.
    require(len(raw) == n*n, "Wrong length")
    require(raw.count(b"\x01") + raw.count(b"\xff") == n*n, "Invalid sign")
    # Encode eight entries per byte to check all pairs with exact integers.
    to_bits = bytes(int(b == 255) for b in range(256))
    def pack(row):
        b = row.translate(to_bits)
        return int.from_bytes(bytes(sum(v << j for j, v in enumerate(b[k:k+8]))
                                    for k in range(0, n, 8)), "little")

    masks = [pack(raw[k:k+n]) for k in range(0, n*n, n)]
    pairs = 0
    for i, x in enumerate(masks):
        for j in range(i):
            if (x ^ masks[j]).bit_count() != n//2:
                raise ValueError(f"Nonorthogonal rows {i} and {j}")
        pairs += i
    print(f"All {n*n:,} entries are signs. All {pairs:,} row distances equal {n//2}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", type=Path, help="save generated signed bytes")
    group.add_argument("--check", type=Path, help="check raw signed bytes or a text file")
    args = parser.parse_args()
    raw = args.check.read_bytes() if args.check else construct()
    if args.check and raw.startswith((b"+", b"-")):
        lines = raw.splitlines()
        require(len(lines) == n and all(len(row) == n for row in lines), "Bad row length")
        require(raw.count(b"+") + raw.count(b"-") == n*n, "Invalid text sign")
        raw = b"".join(lines).translate(bytes.maketrans(b"+-", b"\x01\xff"))
    digest = hashlib.sha256(raw).hexdigest()
    print("SHA-256", digest, flush=True)
    if not args.check:
        require(digest == EXPECTED, "Construction disagrees with recorded digest")
    if args.write:
        args.write.write_bytes(raw)
    check(raw)


if __name__ == "__main__":
    main()
