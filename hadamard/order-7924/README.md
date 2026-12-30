# A Hadamard matrix of order 7924

The [paper](paper/README.md) is Hexagon 2612.10589.

The four eleven-letter words in [hadamard7924.py](hadamard7924.py) specify the construction. Run these commands here with Python 3.10 or later. Only the standard library is needed.

```sh
python3 find_words.py
python3 hadamard7924.py --write h7924.int8
```

The search finds 25 matches among distinct correlation profiles with the prescribed counts. This count does not classify Hadamard matrices up to equivalence. The script checks all 142 cyclic correlation conditions for the printed example and the first example it finds.

The generator checks every pair of rows. It saves the matrix as 62,789,776 signed bytes in row-major order, with 01 for +1 and ff for −1. The SHA-256 digest is `554a101157ed2786971c38f15414431237813793ebc473178ee854cd55d237fa`.

## Independent verification

With GCC or Clang, run

```sh
c++ -O3 -std=c++17 verify_hadamard.cpp -o verify_hadamard
./verify_hadamard 7924 h7924.int8
```

The verifier checks the dimensions and signs, then compares all 31,390,926 unordered pairs of rows. Each pair must differ in exactly 3,962 entries.

To reproduce the plain-text matrix, use the following command. Each line contains 7,924 signs followed by LF.

```sh
python3 - <<'PY'
from pathlib import Path
data = Path("h7924.int8").read_bytes().translate(bytes.maketrans(b"\x01\xff", b"+-"))
Path("H7924.txt").write_bytes(b"".join(data[i:i+7924] + b"\n" for i in range(0, len(data), 7924)))
PY
./verify_hadamard 7924 H7924.txt
```

The text file has SHA-256 digest `be85574dbe791be13a773312f711031bd1c46f6fc7f676d3086d1b52d70fd7f3`.
