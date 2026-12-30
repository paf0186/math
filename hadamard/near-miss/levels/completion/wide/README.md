# The first failure and further examples

Every smaller eligible order admits a completing transversal whenever
there is a matching input. This uses exhaustive computations through
order 24 and the [proof excluding order 28](../Ternary.md). At
order 32 the [counterexample](../certificate/) has a maximum of
eight additions. The input coverage and mask histograms here are computed outside Lean.
Lean checks the positive witnesses as described below.

## Exhaustive inputs through order 20

[small.py](../small.py) filters the [complete census](../../census/)
at E = 16n by checking the matching condition on both axes. The
equivalence in that census uses independent signed row and column
permutations. These carry transversals and their completions
bijectively to those of the new square. The census keeps a matrix
and its transpose separate unless they are already equivalent.

For each remaining class the script tries every choice of one row
per pair. It lists every sign row perpendicular to the chosen rows,
fixing its last entry positive. It then enumerates all cliques of
pairwise orthogonal rows, in increasing order of the row masks.
The [output](../small.csv) includes a Hadamard witness for the
first choice, encoded as in the census.

| Order | Classes | Transversals per class | Addition lines at every choice |
| ---: | ---: | ---: | ---: |
| 8 | 1 | 16 | 4 |
| 12 | 1 | 64 | 6 |
| 16 | 1 | 256 | 8 |
| 20 | 0 | | |

Each set of lines gives a unique completion up to signs and
permutations of the added rows.

## Exhaustive inputs at order 24

Here m = 12, a = 5 and b = 7 in the [pair reduction](../Proof.md).
[twelve.cpp](twelve.cpp) generates the support of U a row at a time.
Each row and column has five ones, and distinct rows overlap in
an even number of positions by orthogonality. Thus the binary rows
are orthonormal modulo two. Try every weight five row which respects
the overlaps, avoids full columns and uses any column whose remaining
positions are all needed.

Sort the new row within the groups of equal column prefixes. This
uses only permutations fixing the old rows. For each prefix length
retain one copy of each bipartite graph of the support, with separate
colors for rows and columns, using nauty 2.8.9. Isomorphic prefixes
have corresponding completions by applying the same permutations
to the previous rows and to all columns. Future columns can still
be sorted within their groups. The successive numbers retained are

    1 3 9 31 77 145 113 59 16 11 4 4.

On each full support and its complement enumerate signings
independently. At a new row, make the first nonzero entry among
already used columns positive by a row sign, if such an entry
exists. Make each entry in a newly used column positive by a column
sign. Try both signs at every other nonzero position. Require exact
orthogonality to all previous rows. The sign normalizations lose
no cases. Negating a row of U swaps the two corresponding rows of
the square. Negating that row of both U and V negates both members
of the pair. The same operations work on columns.

The table gives counts after these sign choices. There is no claim
that all output pairs are inequivalent.

| Support | Signings of U | Signings of V | Pairs |
| ---: | ---: | ---: | ---: |
| 1 | 36 | 0 | 0 |
| 2 | 0 | skipped | 0 |
| 3 | 2 | 32 | 64 |
| 4 | 1 | 10 | 10 |

All 74 pairs admit a full choice. Among 2048 choices up to overall
sign, the numbers of full choices are 548, 654, 690 and 713 on 6,
32, 32 and 4 pairs respectively. The explicit added rows give a
second check of the positive results without the unit line argument.

## Lean certificates through order 24

[SmallAudit.lean](../../SmallAudit.lean) checks the following statements
in the namespace NearMiss.Levels.Completion. For the normalized pair
produced from each of the three census representatives,
`Small.every8`, `Small.every12` and `Small.every16` quantify over
all sign masks. The proof checks an explicit extension at every mask
and a bit table covering all masks. By `Pair.lines_exhausted`, any
other possible added sign row is one of the listed rows up to sign.
The orthogonal added rows give different lines by `Pair.adds_iff_lines`.

For order 24, `Small.size24` and `Small.distinct24` count 74 different
packed inputs. For each record `Small.success24` proves the pair
conditions and completion at its stated mask. The entries of U and V
are packed in two bits each as the entry plus one, low column first.
The added rows have one bit per entry, set for a minus, with the left
half first. The [checker](../../Levels/Completion/Small/Check.lean)
verifies the two Gram equations, complementarity, and the dots of
each added row against the chosen rows and all other additions.
`Pair.choice_iff` carries a success back to any pair of labellings.

[SigningAudit.lean](../../SigningAudit.lean) also checks the signing
counts in the table. The proof of `Small.normalize_signs` chooses a row
sign using the first old column and sets the new column signs without
changing any earlier row. `Small.covered` proves that the finite search
contains every normalized array with the required Gram matrix.
`Small.hits_all` checks that every output pair occurs among the 74
witnesses. `Small.transfer` carries an extension back through independent
row and column signs. As a result `Small.supported_success` applies to
all signings of each listed support. `Small.all_eight` proves completion
for every choice at order eight directly from the lattice criterion.

To regenerate [the data](../../Levels/Completion/Small/Data.lean)
from the scratch file q6 produced below, run

    python3 -B certify.py /path/to/scratch/q6 > /path/to/check.lean
    cmp /path/to/check.lean ../../Levels/Completion/Small/Data.lean

The identification of the census representatives with the packed pairs,
the coverage of the four unsigned support orbits, and the
counts of successful masks at 24 still depend on the external programs.

## Sampled inputs at orders 32 and 40

[arrays.py](arrays.py) takes the least binary word for each possible
periodic autocorrelation vector at length q. It tries every unordered
multiset of four of these representatives whose correlations sum
to zero at all nonzero shifts except q/2, with sum 4 or -4 there.
It uses the [study's array code](../../../four.py) for the construction
in Getting stuck, Hexagon 2612.04791, Section 9, Theorem 9.1. It
checks both matchings directly and reads off the normalized pair.
There is no claim of covering all words, all squares or distinct
equivalence classes. Every transversal is tested on each sample.

| Order | Inputs | Some full choice | Maximum eight additions | Indices attaining only eight |
| ---: | ---: | ---: | ---: | --- |
| 32 | 17 | 16 | 1 | 15 |
| 40 | 102 | 98 | 4 | 20, 30, 71, 85 |

## A family at order 36

The search here exhausts a particular construction. Take four
ternary circulant matrices A, B, C, D of order nine with A and C
complementary entrywise and likewise B and D. Use the two arrays

    U = [  A    B  ]       V = [  C    D  ]
        [ -B^T A^T ]           [ -D^T C^T ].

Their weights must be eight and ten respectively. Since circulants
commute, the Gram conditions reduce to cancelling the nonzero
periodic autocorrelations in each of the two pairs of first rows
(A,B) and (C,D). Shifts one through four suffice by reversal.
[nine.py](nine.py) tries every ternary word of length nine up to
sign and matches these four correlations on complementary supports.

The search identifies arrays related by the following operations.

* Negate any word. Row and column signs on the corresponding two
  block rows and columns realize either individual sign change.
  The signs for U and V are independent as at order 24.
* Shift A and C by r, and B and D by s. For the convention that
  entry i,j is indexed by j-i, shift the first and second column
  blocks by r and s. Shift the lower block of rows by r+s.
* Multiply all indices by the same unit modulo nine, a common row
  and column permutation. Interchange the two blocks of columns
  and negate the lower rows to exchange (A,C) with (B,D).

These reductions give 20 inputs. They need not be inequivalent
under arbitrary signed permutations. Thus the counts below apply
to the reduced inputs. This is a sample of general matching squares
of order 36.

| Maximum additions | Inputs | Zero-based indices |
| ---: | ---: | --- |
| 6 | 3 | 5, 7, 8 |
| 10 | 8 | 2, 3, 4, 6, 10, 11, 18, 19 |
| 18 | 9 | 0, 1, 9, 12, 13, 14, 15, 16, 17 |

Every choice is counted. See also the independent [certificate for
input 3](../odd/), which establishes the exact maximum of ten.

## Counting and checking

[count.cpp](count.cpp) uses the addition test for all q. For each support
of c of size a it enumerates c and d on complementary supports,
taking each first nonzero entry positive. A Gray code updates Vc
and Ud. A hash table groups equal absolute values, with a full
coordinate comparison on every prospective match. All sums fit
in a signed byte. For a match, Vc = -S Ud determines S on all
nonzero coordinates, and every sign on the zero coordinates is
tried. Reversing d accounts for the opposite S. This gives both
relative signs while identifying a row with its negative. The
uniqueness of d for fixed c and S prevents duplicate counts.
Orthogonality between distinct lines holds by the criterion.

The files [order24.csv](order24.csv), [order32.csv](order32.csv),
[order36.csv](order36.csv) and [order40.csv](order40.csv) have no
header. Each line gives q,
the zero-based input index, four source words, the maximum number
of lines, the least mask attaining it, the number of full choices
and a histogram indexed from zero to m. At order 24 the support
number and three zeros replace the source words. At order 36 read
the four words A, B, C, D in base three, with first position least
significant and digit x+1 for entry x. A set bit means
a negative sign, starting at bit zero. The histogram and full count
use masks with top bit clear to identify S with -S. This differs
from the low bit convention in the [path search](../search/).

[direct.py](direct.py) checks both weighing matrix identities and
the histogram totals at every order. For the displayed maximizing
mask of every input at orders 24, 32 and 36 it also enumerates sign
rows by matching the dot products of the two halves with opposite
signs, fixing the last entry of the first half positive. It checks
all dot products of retained and added rows directly. Each line of
[additions.txt](additions.txt) gives q, input index, mask and all
additional row masks in decimal, with the first half in the low
bits. At order 40 only the unit line count was run.

## Reproduction

From this directory run the following with a scratch directory,
Python 3.10 or later and a C++20 compiler with OpenMP, POPCNT
and AVX2. Leave assertions enabled. The script builds nauty from
the [pinned source](../../census/nauty.sh) if needed, regenerates
the inputs and compares every output above. The optional last
argument sets the OpenMP thread count. The prefix and signing
counts are in supports.log in the scratch directory.

    ./run.sh /path/to/scratch 4
