"""Recheck one or more entries from orders.csv with Python 3.10+ and Pillow."""
import argparse
import csv
import gzip
import json
from io import BytesIO
from pathlib import Path
from urllib.request import Request, urlopen
from zipfile import ZipFile

from PIL import Image


def from_text(data, n):
    lines = gzip.decompress(data).splitlines()
    if len(lines) != n or any(len(line) != n or set(line) - set(b"+-") for line in lines):
        raise ValueError("Expected a square of ASCII signs")
    if n == 9532 and any(bytes(col) != row for col, row in zip(zip(*lines), lines)):
        raise ValueError("Expected a symmetric matrix")
    to_bits = bytes.maketrans(b"+-", b"10")
    return [int(line.translate(to_bits), 2) for line in lines]


def from_png(data, n):
    # A few known inputs exceed Pillow's default warning threshold.
    # Retain an explicit pixel limit matching the census range.
    Image.MAX_IMAGE_PIXELS = 10_000**2
    with Image.open(BytesIO(data), formats=["PNG"]) as image:
        if image.mode != "P" or image.size != (n, n):
            raise ValueError("Wrong dimensions or pixel mode")
        raw = image.tobytes()
    if set(raw) != {0, 1}:
        raise ValueError("Expected palette indices 0 and 1")
    chars = raw.translate(bytes.maketrans(b"\x00\x01", b"01"))
    return [int(chars[i:i+n], 2) for i in range(0, n*n, n)]


def from_schumer(data, which):
    with ZipFile(BytesIO(data)) as z:
        array = json.loads(z.read("anc/array.json"))
        f = json.loads(z.read("anc/quadruples.json"))[which]["words"]
    m = 571
    if len(f) != 4 or any(len(s) != m or set(s) != {"+", "-"} for s in f):
        raise ValueError("Malformed quadruple")
    sign = {"+": 1, "-": -1}
    rows = []
    for i in range(12):
        # For block ij, build the signed word W=A f_even + C f_odd.
        # The matrix entry at (x,y) in the block is W[(AD*y-x) mod m].
        blocks = []
        for j in range(12):
            a, c, d = (sign[array[k][i][j]] for k in "ACD")
            u = f[int(array["even"][i][j])-1]
            v = f[int(array["odd"][i][j])-1]
            bits = ""
            for t in range(m):
                twice = a*(sign[u[t]]+sign[u[-t]]) + c*(sign[v[t]]-sign[v[-t]])
                if abs(twice) != 2:
                    raise ValueError("Non-sign matrix entry")
                bits += "1" if twice == 2 else "0"
            # Reverse around zero for AD = -1. Duplicate to allow circular slicing.
            if a*d < 0:
                bits = bits[0] + bits[:0:-1]
            blocks.append((a*d, bits*2))
        for x in range(m):
            row = ""
            for delta, word in blocks:
                start = (-delta*x) % m
                row += word[start:start+m]
            rows.append(int(row, 2))
    return rows


def verify(n, rows):
    if len(rows) != n or any(row < 0 or row.bit_length() > n for row in rows):
        raise ValueError("Invalid number or size of rows")
    # Each sign vector has squared length n. Its inner product with a second
    # vector is n minus twice the number of positions at which they differ.
    for i, x in enumerate(rows):
        for j in range(i):
            if (x ^ rows[j]).bit_count() != n//2:
                raise ValueError(f"Order {n} fails at row pair {i}, {j}")
    print(f"order {n}: passed all {n*(n-1)//2:,} row pairs", flush=True)


def check(n, data):
    if n == 6852:
        for which in ("first", "second"):
            print(f"Schumer {which} quadruple")
            verify(n, from_schumer(data, which))
    elif n in (4348, 9532):
        verify(n, from_text(data, n))
    else:
        verify(n, from_png(data, n))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", type=int, nargs="*", help="default: all checked orders")
    parser.add_argument("--cache", type=Path, help="reuse and keep downloaded inputs here")
    args = parser.parse_args()
    with Path(__file__).with_name("orders.csv").open(encoding="utf-8") as f:
        urls = {int(r["order"]): r["witness"] for r in csv.DictReader(f) if r["witness"]}
    for n in args.orders or urls:
        if n not in urls:
            parser.error(f"No witness in this snapshot for order {n}")
        url = urls[n]
        path = args.cache / str(n) if args.cache else None
        if path and path.exists():
            data = path.read_bytes()
        else:
            request = Request(url, headers={"User-Agent": "HadamardMatrixVerifier/1.0"})
            with urlopen(request, timeout=90) as response:
                data = response.read()
            if path:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
        check(n, data)


if __name__ == "__main__":
    main()
