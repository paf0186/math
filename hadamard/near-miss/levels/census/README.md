# Exhaustive small orders

The only energies strictly between the two levels at the orders
checked are the predicted three edit values in the interval. Some
matrices at those energies require many more edits. At order twenty
every class in the open interval has distance three.

The search was exhaustive for n = 8,12,16,20 and 0 <= E <= 32(n-4).
It found 56604 classes under independent signed permutations of
rows and columns. Transpose is not included in the equivalence.
Distances are exact, with a Hadamard witness in the same labels.
These are finite computations in C++ and Python, separate from the
Lean theorems.

## Results

The first table covers the boundary and the open interval. Each
pair in the last column gives a distance and its number of classes.
At order eight the two endpoints coincide.

| n | E | (distance, classes) |
| --- | --- | --- |
| 8 | 128 | (2, 1), (4, 19), (8, 1) |
| 12 | 192 | (2, 1), (12, 1) |
| 12 | 216 | (3, 7), (9, 1) |
| 12 | 248 | (3, 6), (11, 1) |
| 16 | 256 | (2, 18), (16, 1) |
| 16 | 312 | (3, 153) |
| 16 | 344 | (3, 236), (15, 2) |
| 16 | 376 | (3, 150) |
| 20 | 320 | (2, 58) |
| 20 | 408 | (3, 2514) |
| 20 | 440 | (3, 5620) |
| 20 | 472 | (3, 4032) |
| 20 | 504 | (3, 1090) |

The next table includes every type at the upper endpoint.

| n | E | (distance, classes) |
| --- | --- | --- |
| 12 | 256 | (4, 27), (8, 6), (10, 2) |
| 16 | 384 | (4, 1168), (12, 25), (16, 8) |
| 20 | 512 | (4, 41175), (16, 60), (20, 16), (22, 7) |

At order eight, the distance four examples at the boundary include
both mixed and homogeneous matrices. Only one of the nineteen is
homogeneous on both axes. At order twelve, the distance nine example
at 216 has rank two and both minorities of size three. It has no
improving single change. The other three distant classes strictly
between the endpoints, one at 248 and two at 344, have both
minorities of size one and admit an improving change.

The [counts](counts.csv) also separate classes by parity minorities,
rank two and absence of a strictly improving single entry change
at positive energy. The [four distant representatives](far.csv)
are extracted from the [full data](classes.csv.gz). Each record in
the latter gives n, E, the two minority sizes, the rank and stall
indicators, the two equal distance bounds, X and a nearest H. Read
X and H as n consecutive hexadecimal row masks, n/4 digits each.
Bit zero is column zero, and a set bit denotes a negative entry.

## Enumeration

Fix the row minority size p and write m = n-p. No p greater than
four is possible, since 8p(n-p) <= E and p <= n/2. Generate all
majority rows before the minority rows. By column signs the first
row can be all positive. The majority rows then have even weight,
and the minority rows odd weight. Row signs can make the high bit
of each row zero. Within every block of columns still identical
on the prefix, put the zeros first from the high end. This sorting
preserves the prefix and the high bit.

An unordered row pair at Hamming distance h contributes

    floor((n/2-h)^2 / 4)

units of excess, each unit worth 32 of energy above the parity
minimum 8pm. Let u be the extra cost of a new row against the
prefix. Require it to have maximal incident cost among rows in its
own part in the enlarged prefix. Every matrix has such an ordering.
Delete a maximum cost minority row repeatedly until none remain,
then do the same for the majority. Reverse this order.

Two consequences give pruning bounds.

1. The new costs u within one part are nondecreasing. The previous
   row still has at least its insertion cost when another row is
   added. Reserve at least u per remaining row in this part. When
   restricting the pool of future candidates, omit one such reserve
   for the candidate being tested and charge its actual cost against
   the current prefix. If the candidate belongs to the later part,
   omitting one reserve only weakens the test.
2. Within a majority prefix of t rows with total cost b, some row
   has incident cost at least ceil(2b/t). The next smaller prefix
   therefore costs at most b-ceil(2b/t), a nondecreasing function
   of b for t >= 2. Iterate from the budget for all m majority rows.

[enumerate.cpp](enumerate.cpp) reduces prefixes using nauty 2.8.9.
There are two vertices for each row or column, one for each sign.
A same-axis edge joins the two orientations of one line. Across
axes join the orientations for which the signed entry is positive.
Colors distinguish axes and refine each by the sum of squared
off-diagonal dot products in that prefix. Thus graph isomorphism
is precisely signed permutation equivalence. Use the first occurrence
of each line in canonical order to select its order and orientation.

Equivalent prefixes have equivalent sets of possible completions.
The parts in a mixed prefix are distinguished by the relative
parities and sizes, except for a tie only at the completed order
eight matrix. Future maximality tests depend on the prefix as a
set of lines. A retained ordering already satisfies all earlier
maximality tests. After transporting a completion one can restore
the sign and column ordering conventions as each new row is added.
All budget tests above are necessary along such a completion.

## Distances and checks

[classify.cpp](classify.cpp) uses the original
[exact distance solver](../../METHODS.md#distance-certificates).
It tests target rows by increasing edit count, breaking ties by
the label, with both possible parities for the target weights.
Heuristic matching and descent provide upper bounds only. Every
representative finished with equal bounds within the configured
probe cap. The program also tests rank two on both axes. For a
nonzero entry A_ab, vanishing of the Schur complement of the
principal submatrix on a,b is exactly

    A_ab A_ij = A_ai A_bj + A_bi A_aj

for every i,j. The zero defect is excluded.

[checks.cpp](checks.cpp) and [summarize.py](summarize.py) verify
that each canonical key is unique, that transposition pairs the
classes with all statistics preserved after switching axes, and
that each target has zero energy and the recorded distance.
They independently count all edits of zero through three entries
at every Hadamard representative, retaining the chosen energy
range. For each order, distance and energy the following sums agree.

* Sum 1/|Aut X| over the enumerated classes at that distance and energy.
* Sum the number of qualifying edit sets at H divided by |Aut H|
  over all Hadamard classes at that order.

This is the orbit counting identity after division by the group
order. The radius three balls are disjoint because distinct
Hadamard matrices differ in at least n entries. The automorphism
groups here include the simultaneous global reversal on both axes.
The comparison uses rational arithmetic on the integer group sizes
reported by nauty, rounded to the nearest integer.

## Reproduction

Run the following from this directory on a machine with Bash,
a C++20 compiler on x86 with POPCNT, curl, make, gzip and Python 3.
Use a scratch directory intended for this run.

    ./run.sh /path/to/scratch

The script builds a private pinned nauty archive, runs five searches
at a time, then verifies the counts and the far examples against
the committed tables. If the archive is already available, put
nauty2_8_9.tar.gz in the scratch directory to work offline.
[nauty.sh](nauty.sh) checks its SHA256. The raw classes, prefix
counts, automorphism orders, edit counts and distance records remain
in the scratch directory. No list of Hadamard matrices is needed.

The separate [Hall calculation](../Distance.md) can also be run
offline from the three Hadamard representatives at order twenty
in the compressed results. From this directory run

    ./hall.sh /path/to/other/scratch

It recovers one class at order twelve and seven at order twenty,
of minimum distances ten and twenty-two respectively. This gives
the same counts as the calculation starting with the published
representatives in [Distance.md](../Distance.md). Independent Lean
proofs give the distances at [twelve](../Twelve.md) and
[twenty](../Twenty.md) for all matrices with the positive Hall cuts.

## Certificates for individual classes

[CensusAudit.lean](../CensusAudit.lean) checks all four distances in
[far.csv](far.csv) with explicit upper witnesses and lower bounds
against every Hadamard target. In the first example all single flips
increase the energy. In the remaining examples one flip reaches a
matching, so the matching lower bound and the triangle inequality
apply. The audit also checks distances two and eight at the order
eight boundary. These checks do not establish class counts or
exhaustion of the census.

[HallCensusAudit.lean](../HallCensusAudit.lean) checks seven inequivalent
Hall representatives at twenty by the [partial pattern test](../Distance.md).
Its lower bound on the number of classes does not require the classification
of the starting Hadamard matrices.
The [marked choice proof](../Marked.md) checks the upper bound of
seven from the classification of the three starting Hadamards. Its
enumeration is independent of the raw inversion count.
