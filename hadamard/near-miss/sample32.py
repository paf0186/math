"""Systematic sample from McKay's order 32 file. Read the whole gzip."""
import gzip
import sys

count = 13710027
sample = 128
keep = {((2*i+1)*count)//(2*sample) for i in range(sample)}
with gzip.open(sys.argv[1], "rb") as f:
    for i, line in enumerate(f):
        if i in keep:
            assert len(line.split()) == 32
            print(line.decode("ascii").strip())
assert i+1 == count
