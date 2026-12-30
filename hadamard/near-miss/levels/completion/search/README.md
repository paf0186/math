# Searching for completions of matching defects

Three sign changes per move suffice for nondecreasing completion paths
on the two original order 32 examples. Two changes do not suffice.
Another order 32 array has at most eight addition lines for every
transversal, so the completion implication fails.

## Inputs and labels

The inputs are the two order 24 and seventeen order 32 records of
group `four` in [runs.csv.gz](../../../results/runs.csv.gz). The
program reconstructs each stored record using [four.py](../../../four.py).
The construction is the array in Getting stuck, Hexagon 2612.04791, Section 9,
Theorem 9.1. These records cover the near-miss study's minimizing
multisets of autocorrelation vectors at these two orders. The study
uses one sign word per vector.

For each input, the code checks both Gram defects and finds the
partners at half-period within the four original blocks. The smaller
index in each pair is the first representative. The first
representatives are ordered by source index. If a matching entry is
negative, negate the second representative on its axis. The two
equal blocks in the normalized square are the diagonal block F and
off-diagonal block G. Set V = (F + G)/2 and U = (F - G)/2.

Every displayed mask is a decimal integer. A set bit negates the sign
at the corresponding zero-based index. The mask is even when it
represents the class of S and -S. A move changes the stated number
of signs in one of the two representatives.

## Paths

The results exhaust the masks and moves for records 800000 and
800001. The table gives the number of starting masks with no
nondecreasing path and the number that can reach a full mask only
by losing at least one old addition line on an accepted step. The
[CSV](paths.csv) also gives the three edge counts at each exact size.

| Record | Maximum signs per move | No nondecreasing path | Reachable with loss of an old line |
| --- | ---: | ---: | ---: |
| 800000 | 1 | 140 | 18,834 |
| 800000 | 2 | 6 | 18,550 |
| 800000 | 3 | 0 | 18,540 |
| 800001 | 1 | 342 | 19,860 |
| 800001 | 2 | 11 | 19,630 |
| 800001 | 3 | 0 | 19,623 |

At radius two, all trapped starts have eight lines. Every escape
goes through a mask with at most four lines and needs a single step
that loses at least four. Both bounds are attained for every trapped
start. For example, the only masks reachable at level eight or higher
from 3064 in record 800000 are 3064 and 64518. The two masks have
disjoint unit sets. In record 800001, mask 10240 has no radius two
neighbor above level four.

[paths.json](paths.json) gives the count histograms, the directed edge
counts by exact move size, and example paths. A directed nondecreasing
edge either keeps all old lines, keeps some and loses some, or replaces
the entire nonempty old set. Edges with an empty old set keep all
old lines. The escape histograms count trapped starts by two exact
quantities. `floor` is the initial count minus the highest attainable
minimum count along a path to a full mask. `single_drop` is the
smallest attainable maximum drop on any one step of such a path.
These quantities can differ. A path entry after the start records the
number of the previous mask's lines that survive on that step.

To enumerate lines, fix the support of c, and list the signs of c
and of d on complementary supports, taking the first entry positive
in each. Match the absolute coordinates of c V^T and d U^T, using
four bits for each magnitude. A match determines the signs on its
nonzero coordinates. Zero coordinates allow both signs. Changing
the relative sign of d exchanges the two representatives S and -S.
The unit identity is c up to sign. For every full mask, recompute d
from c and check the entire completed Gram matrix. The path routine
traverses edges backwards from the full masks. For the two escape
quantities it traverses the same graph with minimax costs.

## Block relabellings

Every tested permutation fails the entrywise magnitude condition
for the mixed column equation. This happens before any possible
sign-cycle obstruction. The results are exhaustive over the
specified relabellings for all nineteen records. The table shows
the number of relabellings tested per record for each variant.

| Order | Reduced dihedral maps | Lifted dihedral maps |
| --- | ---: | ---: |
| 24 | 31,104 | 497,664 |
| 32 | 98,304 | 1,572,864 |

A map consists of a permutation of the four blocks and a shift
and direction in each block. In a witness the `blocks` entry lists
the old block index for each new block. An entry `[shift,direction]`
of `maps` sends new position j to shift + direction times j,
reduced modulo the period. The reduced period is q/2 and the
lifted period is q. A lifted map that crosses into the second
half of a block exchanges the representatives in that pair.
For the normalized square this negates only the corresponding
column of U. The raw variant accounts for a negative matching by
also negating the column of V and thereby cancelling the negation
of U on every crossing. It differs from the normalized variant
on five records. Both variants are checked for those records.

For new matrices V1 and U1, first compare W = V1 U with Z = U1 V.
The last factor in V1 U1 or U1 V1 just permutes entries within each
row of W or Z by the same map and applies column signs. Thus equality
of absolute values is equivalent to abs(W) = abs(Z). Four precomputed
block contributions give each entry of W and Z. A mismatch permits
early rejection. Where magnitudes agree, propagation on each
connected component of the nonzero support tests whether the ratios
are products of row and column signs. The search would verify any
reported solution by the original mixed equation and by the full
completed Gram matrix, in both the new and original labels.
The magnitude failures exclude a solution based solely on the
tested block shifts and reversals.

## Recovered factors

For every record the search also exhausts the original masks
and compares the recovered matrices C and D with U^T and V^T.
Eighteen records have full masks. The comparison allows rows to
be permuted and signed independently. For C, count rows of C
that agree with a row of U^T up to sign. For D, use V^T.
The common count requires the same index in U^T and V^T for that
row of the recovered factors. The support comparison uses C and
U^T and ignores signs.

At order 24 a full mask can match all the supports of U^T.
The signed row counts of C are at most one and two in the two
records. At order 32 at most four supports match. Only 800006
has a full mask with any signed factor row match, and there is
at most one match in each factor. The common count is zero for
every full mask at both orders. These counts use the original
labels and allow arbitrary signed permutations of the recovered
factor rows, with no column relabelling.

[blocks.csv](blocks.csv) summarizes each variant's results.
[blocks.json](blocks.json) gives the full counts and the witness
masks for the maxima. For 800015 it gives 13800, 10104, 6048,
2672 and 144 choices with respectively zero, one, two, four and
eight lines. In particular, no completion factors exist for this
record. The [separate certificate](../certificate/) supplies a
short odd vector for each sign choice and gives a second way to
exclude completion.

[short-odd.json](short-odd.json) summarizes an independent search
that gives a squared norm of 56 for every mask of 800015.
For each sign choice, try rows z U^T S V with z
supported on at most four coordinates. Reduce each entry to its
odd representative of smallest absolute value modulo seven.
The resulting row is in the same lattice because every row of
U^T S V belongs to it and it contains 7 Z^16. The script checks
divisibility and the norm directly. The reported norm is for
the first witness found per mask, and the search covers every mask.

## Lean certificate

The theorem `shortOdd_all` checks the compressed odd vector
certificate for every sign choice, including both global signs.
It gives an integer vector w with odd coordinates, squared norm 56
and every entry of U^T S V w divisible by seven. For any collection
of mutually orthogonal addition lines c, their pairings with w,
divided by seven, are odd integers. Bessel's inequality bounds the
sum of their squares by 56/7, so there are at most eight lines.

Each certificate row gives a set of fixed sign coordinates and a
witness. On all other coordinates Vw vanishes modulo seven, so sign
changes there do not affect the divisibility. The Lean checker verifies
this property, the norm and the modular product for each certificate
row. It separately checks coverage by taking the bitwise union of the
truth tables for the subcubes and their globally negated versions.
The complete truth table has one bit set for every sign choice.
Lean uses kernel reduction for the arithmetic and coverage checks.
The [audit](../../WitnessAudit.lean) prints the theorem's axioms.

## Reproduction

Run the following from this directory with Python 3, NumPy and a
C++17 compiler. Assertions must be enabled. Compare the output
files with the checked-in JSON. Each search runs in seconds on
the development machine and uses one core.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic blocks.cpp -o /tmp/levels-blocks
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B paths.py > /tmp/levels-paths.json
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B blocks.py /tmp/levels-blocks > /tmp/levels-blocks.json
cmp paths.json /tmp/levels-paths.json
cmp blocks.json /tmp/levels-blocks.json
python3 -B summaries.py
```

The independent short odd search takes about two minutes.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B short_odd.py > /tmp/levels-short-odd.json
cmp short-odd.json /tmp/levels-short-odd.json
```

To regenerate the Lean data and audit the theorem, run these from
this directory after fetching the [levels project cache](../../README.md#lean-checks).

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B generate_witness.py
cd ../..
. ../../../tools/lean-env.sh
lake build Levels.Completion.Witness
lake env lean WitnessAudit.lean
```
