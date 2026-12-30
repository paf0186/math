# Distance for the positive rank two defect

Let X be an n by n sign matrix, with n at least 12 and n congruent to
4 modulo 8. Suppose each Gram defect is +2 across a cut with parts
of size 4 and n - 4, and zero within each part. The nearest Hadamard
distance is at least n - 4 and at most n + 2. It is 10 at order 12
and 22 at order 20. The general bounds are proved below. The [order 20 proof](Twenty.md) uses only the row sums and edits,
independently of the class enumeration below.

## Lower bound

Write m = n - 4. Let H be any Hadamard target and d its distance
from X. The changed rows cover the row cut, since leaving both rows
of a cross pair unchanged leaves their dot product equal to 2.
If d is at most 4, every small row must change. Otherwise all m
large rows must change, which is too many. The same argument for
the column cut shows that each small row and column has exactly
one change, and all changes lie in the small corner.

Consider a small column c whose changed entry is in row i. Every
large row is unchanged. To eliminate each dot product of row i
with a large row j, the product X(i,c) X(j,c) must be +1. Thus c
is constant on the large rows. Two distinct small columns would
have dot product of absolute value at least m - 4, since each is
constant on those m rows. Their prescribed dot product is zero.
This excludes d at most 4.

The energy is 2 times 4m times 2 squared, which is 32m. The lower
energy inequality in [the near-miss study](../THEOREMS.md),
Statement 1, gives d(n - d) at most 4m. Equivalently,
(d - 4)(m - d) is at most zero. Since d is greater than 4,
it follows that d is at least m.

The distance is even. Changing one entry toggles a row dot
product modulo 4 for every pair containing that row. Hence the
parities of the edit counts agree within each part and differ
across the cut. Both parts have even size, so the sum is even.
The possible distances from the general bounds are n - 4,
n - 2, n and n + 2.

## Explicit repair

Use the [Hall normal form](Hall.md) with m = 4q. Its corner is
P = J - 2I, and its two wings repeat P on four fields of size q.
The sum in a row of D across a column field is 2 if the fields
match and 0 otherwise. The corresponding column sums also hold.

Let Q be the 4 by 4 sign matrix with negative masks 0, 6, 12, 10,
listed in row order with the least significant bit in column zero.
Set V to Q with column zero negated. Keep the upper wing and D.
Replace the lower wing by the rows of Q on the same fields and
replace the corner by V.

Both Q and V have row Gram 4I, like P. Thus the changes preserve
the dots within the small part and within the large part.
For a small row i and a large row in field j, the corner contribution
is (V Q^T)(i,j) = -2P(i,j), by the four by four multiplication.
The contribution on the large columns is 2P(i,j), by the field sums.
The repaired rows are therefore mutually orthogonal.
Each large row changes once and the corner changes six times.
The total is m + 6 = n + 2. The transpose gives a repair of
the same cost. Signed permutations preserve entry distance and
the Hadamard property, so transport the repair back through the
normalization.

## The lower bound at order 12

The Hall form excludes distance eight at order 12, leaving ten
as the first possible distance. Each column has both signs on
the small rows. On the large rows, a small column has six plus
signs and two minus signs, with its minus signs in one field.
A large column has five plus signs and three minus signs by
its column sum of two.

Suppose there are eight changes. If the large rows have odd
edit counts, every large row changes once and every small row
is unchanged. An edited column would then have to be constant
on the small rows to cancel all the mixed dots of its changed
row. Each column has both signs there.

The four small rows therefore have odd edit counts. A large
row that changes costs at least two edits, so at most two large
rows change and at least one small row has just one edit.
Its edited column must have the same sign on the six or more
unchanged large rows. Only a small column can do this, and the
common sign must be plus. Both large rows in that column's
negative field must change. This uses four edits and leaves
one edit in every small row. All four small rows must edit that
same column, since the two changed large rows determine its
negative field. The small row with a minus in that column
cannot edit there, because it needs a plus to cancel its mixed
dots. This excludes distance eight.

## Finite checks

The table records the number of matrices retained by each enumeration,
the number of equivalence classes under signed permutations, and
the exact distance in every class.

| Order | Matrices retained | Classes | Distance |
| --- | ---: | ---: | ---: |
| 12 | 128 | 1 | 10 |
| 20 | 52416 | 7 | 22 |

At order 12 each diagonal field block of D is the all-positive
2 by 2 matrix, by its row sums. Each off-diagonal block has row
and column sums zero and hence two possible orientations. The
program enumerates all 4096 orientations and checks both defects.
[OrientationsAudit.lean](OrientationsAudit.lean) independently checks
the count and classification. The field sums force the stated block
forms. Orthogonality of the first row from each field leaves 128
orientations. Each retained form comes from the displayed example by
swapping rows and columns within fields, so both defects are correct.
The proof of `Orientations.one_orbit` starts from arbitrary positive
Hall cuts and derives the labels and a global sign.

At order 20 we use the three Hadamard classes in Orrick,
arXiv:math/0507515v4, Section 6, and the three corresponding
representatives from [McKay's data](https://users.cecs.anu.edu.au/~bdm/data/hadamard/had20.txt),
as used by the near-miss study. The forward repair and Hall converse
ensure that every X is obtained by inverting the repair on a
signed and permuted copy of one of these representatives.
For each representative, the program chooses and orders the
four small rows and tries their sign assignments. These determine
the column parity pattern. The four even columns must be
the corner and are matched up to signs with the columns of V.
Each odd column is signed to have exactly one minus, which
identifies its field. Each remaining row is signed to be
positive in corner column zero, then assigned a field by its
corner vector q_j. Reversing the repair fixes the resulting labels
and gives X. Each output is tested for the required defects.
This enumeration needs no search over the signs on the remaining
lines because the normal form fixes them.

For orbit reduction, the positive complete bipartite defects on
both axes force every allowed signing to be constant on each
axis. The product must be +1 to preserve the positive sums in
the normal form. The cut sizes distinguish the small and large
parts, and P forces the same permutation of the four fields on
both axes. At order 20 the diagonal field blocks each have one
minus per row and column, so relabel the rows in each field to
make these negatives diagonal. Any residual equivalence then
uses the same permutation on the rows and columns of a given
field. At order 12 the row and column permutations within a
field are independent. The orbit test tries all these choices
and checks every block.

For each orbit the program uses the repair to start with a
verified Hadamard target and runs the exhaustive
[near-miss distance search](../METHODS.md#distance-certificates).
The order 12 decision visited 3003 search probes and found a
10-edit target. At order 20 each class needed fewer than
13 million probes to exclude every smaller radius. The program
prints all representatives and their nearest witnesses as hex
row masks.

The [Lean audit](DistanceAudit.lean) checks the general bounds
and repair, the two concrete defect and witness pairs, and the
order 12 lower bound under the stated column counts. Those
counts and the exact distance of the displayed order 12
representative are also checked in Lean. The labelled output count at
twenty comes from the C++ program.
[TwentyAudit.lean](TwentyAudit.lean) proves the order 20 distance
for all inputs satisfying the cuts.
[HallCensusAudit.lean](HallCensusAudit.lean) verifies that the seven
order 20 representatives have the required cuts and lie in different
signed permutation classes. This proves the lower bound of seven
independently of the search. For the upper bound the same audit
checks [the marked choices](Marked.md) using only the classification
of order twenty Hadamard matrices as a hypothesis.

For the inequivalence check, the signs on each axis are constant by
the positive cross defects. Their product is positive by the corner.
The corner and the aligned diagonal then force identical permutations
of the twenty row and column labels. For each pair of representatives,
[Seven.lean](Levels/HallCensus/Seven.lean) specifies a short sequence
of labels in one matrix. Lean tries to map them into the other,
checking equality of fields and both directed entries on each pair of
labels. No such map exists. Every equivalence would give such a map,
as proved by `HallCensus.equivalence` and `Matches.search_ok`.

To reproduce from this directory, supply the order 20 file whose
SHA256 is listed in [the near-miss checksums](../checksums).
The first command builds the census, and the second runs both orders.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic distance_census.cpp -o /tmp/distance_census
/tmp/distance_census ../data/had20.txt
```
