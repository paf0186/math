# The finite obstruction

The file [pair15.txt](pair15.txt) gives V followed by U. Each
matrix has sixteen rows. The six integers in the header are q,
the zero-based position in the order 32 list and the four words.
They identify the [study](../../../results/algebraic.csv) record
800015. The array uses the construction in Getting stuck, Hexagon
2612.04791, Section 9, Theorem 9.1. The definitions in
[the matrix module](../../Levels/Completion/Counterexample/Matrices.lean)
pack each entry into two bits, with 0 for zero, 1 for +1 and
2 for -1. The low pair of bits is column zero.

Each row of [odd-witnesses.txt](odd-witnesses.txt) contains two
decimal masks J, B and then sixteen signed entries of w. Bit zero
refers to coordinate zero. Let S be the diagonal sign matrix with
negative positions marked by a mask s. The row certifies every s
whose restriction to J equals B or its complement within J.

Each w has odd entries and squared norm 56. The support of Vw
modulo seven is exactly J. For s = B the check is

    U^T S V w = 0 modulo 7.

Changing s outside J leaves the expression unchanged modulo seven,
and reversing the signs on J just negates it. Thus the same witness
works throughout the stated set. The 1418 rows cover all 65536 masks.
The short vector bound in [the proof](../Proof.md) gives at most
eight added rows for every transversal. The [explicit extension](../../Levels/Completion/EightMore.lean)
at s = 464 attains eight.

## Generation

Only verification matters to the obstruction. The following search
explains how the witnesses were found.

Enumerate one representative of each line in the column space of U
modulo seven. The space has dimension eight by row reduction. For a
representative z and signs S, try lifting f V^T S z modulo seven
coordinatewise to odd representatives of least absolute value.
Use f = 1,2,3, since overall sign does not affect success. The zero
residue can use 7. The result w lies in the required lattice, since

    U^T S V w = 9 f U^T z = 0 modulo 7

by U^T U = 7I. Try first those z with at most eleven nonzero
coordinates, and only the signs on their support, modulo common
sign. This gives many witnesses covering several choices at once.
At each weight greedily choose witnesses by the number of newly
covered masks, then try every image line at the remaining masks.

Run the following in this directory with Python 3.10 or later and
a C++20 compiler. Only the first command is needed to verify the
committed cover. Put the binary and regenerated data in a scratch
directory.

    python3 -B verify.py
    g++ -std=c++20 -O3 -mpopcnt generate.cpp -o /path/to/scratch/generate
    /path/to/scratch/generate <pair15.txt >/path/to/scratch/odd.txt
    python3 -B verify.py /path/to/scratch/odd.txt

Different orders among equal weights can produce different covers.
The generator reproduced the committed table byte for byte in the
development tree. The [second search](../search/README.md) obtains
short vectors independently, without choosing a set of covering
masks.
