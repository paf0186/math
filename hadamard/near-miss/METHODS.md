# Methods and scope of the computations

The distance search works directly with labelled sign matrices, so its
lower bounds apply even to classes never used to generate a trial. The
class lists supply controls and candidate witnesses. The search tests
orthogonality over the integers.

## Inputs

The [McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/hadamard.html),
section "Equivalence classes of Hadamard matrices", supplies one
representative per class under independent signed row and column
permutations. These are the ordinary classes, with transpose kept
separate. The counts used are as follows. The final column gives the
number of trials in each of the seven fixed-size control groups.

| n | Available | Used | Per group |
| --- | --- | --- | --- |
| 4 | 1 | 1 | 64 |
| 8 | 1 | 1 | 64 |
| 12 | 1 | 1 | 64 |
| 16 | 5 | 5 | 64 |
| 20 | 3 | 3 | 64 |
| 24 | 60 | 60 | 64 |
| 28 | 487 | 487 | 487 |
| 32 | 13710027 | 128 | 128 |

The order 32 classification is due to Kharaghani and Tayfeh-Rezaie
([doi:10.1002/jcd.21323](https://doi.org/10.1002/jcd.21323), abstract).
[sample32.py](sample32.py) streams the entire public gzip, checks the
line count M and takes zero-based indices floor((2j+1)M/256) for
0 <= j < 128. This is a systematic sample in file order. All selected
matrices were checked for orthogonality. The other orders use every
line. [checksums](checksums) identifies the inputs and the subset.

Each row of a matrix is one hexadecimal word, padded on the left to n/4
digits. Concatenate the rows. Bit j from the low end denotes column j,
with a set bit for a minus sign. McKay specifies zero for minus, so this
choice negates every representative, with a consistent column order.
Class numbers in the files start at zero within the selected list.

### Random starts and independent noise

[generate.py](generate.py) uses a separate Python Random instance seeded
with 261211583+n at each order. It draws the following groups in order.

* For `local`, 256 independent matrices, each with n independent uniform
  n-bit words. No Hadamard is consulted in constructing or descending
  these starts. The matrix X studied is the endpoint of strict steepest
  single flips. An already orthogonal endpoint is retained as a hit.
* For `iid5`, `iid10`, `iid14`, 64 trials per probability. Draw a
  representative uniformly with replacement each time. For each entry
  independently draw a uniform integer from 0 through 99 and flip for a
  draw below 5, 10 or 14 respectively. X is the result before any repair.
  The extra [fixed-target controls](kline/README.md) are a separate
  experiment with their own seeds and denominators.

### Fixed-size controls

Cycle through the representative list in file order. For each trial draw
an ordered sample of three distinct rows a,b,c and a uniform column
permutation. The same draws are used for several controls. This pairing
and reuse of representatives mean pooled rows should not be treated as
independent samples from a common distribution.

* `one` and `two` flip the first one or two permuted entries of row a.
* `strip` flips the first n/4 such entries in row a.
* `pair` flips the first n/2 permuted columns on rows a,b.
* `triple` uses rows a,b,c and all columns where the three signs agree.
  There are n/4 of these columns, as checked for each draw.
* `square` uses n/4 freshly sampled distinct rows and the first n/4
  permuted columns. There is no rank restriction on this or `pair`.
* `spread` flips a uniform sample of n/2 distinct cells.

Flips can produce a different Hadamard matrix, notably at small orders.
The records retain E = 0. Repair success means reaching any Hadamard.
Recovery of the specific labelled target is counted separately.

### Algebraic inputs

Each of these has its own group. All targets, including those supplied
by the constructions, are hidden from all repair rules. A supplied
target is used as a distance upper bound.

* `mark` uses the exact masks of Mark, [aiXiv 2611.03103](https://aixiv.online/pdf/2611.03103),
  Theorems 3.2, 3.3 and 7.3, tensored with skew Hadamards of orders
  1, 2 and 4 obtained by the doubling in [Family.md](lean/Family.md).
* `family` uses our skew construction at 8, 16 and 32. `matching12`
  is one matching example from the order 12 census.
* `farrell` uses Farrell, Hexagon 2612.11583, Section 5, Proposition
  `pr:three`, including the indicated repair as a distance witness.
* `stuck` is Banica's bad block (J_5 - 2I_5) tensor (J_4 - 2I_4),
  Hexagon 2612.04791, Section 7, Theorem 7.2, with one group.
* `four` uses the Goethals-Seidel array in Banica, Hexagon 2612.04791,
  Section 9, Theorem 9.1. For each length q from 2 through 8, enumerate
  the 2^q sign words in increasing mask order. Retain the first word
  for each vector of periodic autocorrelations at nonzero shifts.
  Enumerate multisets of four of these vectors, using first encounter
  order to place the words. Minimize the positive squared norm of
  their sum. The array has order 4q and E is 4q times that norm squared.
  Keep every minimizing multiset. This exhausts the multiset objective,
  not every choice of words, array ordering or equivalence class.
  [four.py](four.py) also constructs a comparison Hadamard by minimizing
  word changes subject to a zero vector sum. At each position and for
  each vector, keep its nearest word to the initial one. Enumerate three
  vectors and look up the fourth. Verify the resulting matrix directly.

## Repair rules

Compute E as twice the sum of squared dots over unordered row pairs.
Each accepted move is checked by recomputing E independently of the
move score. All descents stop at the first zero or when the rule finds
no decrease. A tie in a steepest step keeps the first candidate visited.
The rules start independently at X, except that `wide` extends the
path of `rect`. No plateau moves are made.

* `single` takes the most negative entry change in row-major order.
  The score uses Mark, aiXiv 2611.03103, Lemma 3.1.
* `exchange` first tries `single`. At a stall it exchanges two
  opposite signs in one row or one column, taking the steepest exchange.
  Permuting two whole rows or columns preserves E, so a whole-line
  exchange cannot be a strict step. The opposite-sign version tests
  the nontrivial alternative.
* `small` first tries `single`, then takes the steepest reversal on
  a 1 by 2, 1 by 3, either transpose, or an arbitrary 2 by 2 rectangle.
* `rect` first asks whether one rectangle of any size can finish the
  repair. It uses Farrell, Hexagon 2612.11583, Section 5, Theorem
  `th:repair`. Both graphs of nonorthogonal lines must be bipartite.
  On the axis with fewer connected components try all proper two-colourings
  up to complement. With this cut fixed, the split inner products impose
  equal or opposite signs on the other axis, or rule out the cut.
  Propagate these constraints. The cap of 65536 colourings was never
  reached. If direct repair fails, use the `small` rule. At a remaining
  stall through order 12 take the first improving rectangle of any size,
  enumerating both masks up to complement, and repeat.
* `wide` continues this path. At orders 16 and 20 it tries all
  rectangles for improvement. Above 20 it tries all rectangles with
  at least one side of size at most four up to complement. After each
  strict improvement it restarts `rect`. Thus a positive endpoint
  through 20 is certified locally minimal among arbitrary rectangles.
  Above 20 the rule can miss a larger improving rectangle. The matching
  theorem and the separate order 28 check below certify specific exceptions.
* `decoder` is the finite implementation of Kline, Hexagon 2612.07930,
  Part V, with seed 261207930 and the record id. It is a separate comparison,
  without a descent requirement. It receives only id, n and X.
  [DEVIATIONS.md](kline/DEVIATIONS.md) records the finite channel grid,
  two random splits, clipped polynomial updates, numerical optimization
  tolerances and stopping rules. The asymptotic guarantee of Theorem 2
  does not apply to this finite implementation or the local endpoints.

### Rectangle search and certificates

For column set C, put g_ij = X_i dot X_j and let z_ij be the dot on C.
The weight w_ij = z_ij(g_ij-z_ij) gives the decrease divided by eight
on an unordered row pair crossing the row cut. This follows by replacing
g by g-2z, as in Farrell, Section 5. Complementing either set preserves
the resulting energy. The small-order enumeration adds one vertex at
a time to the cut, subtracting twice its weight to the previous set
from its full weighted degree.

[wide.hpp](src/wide.hpp) visits column subsets by size and mask. A
positive edge can be paid for by reserving an equal amount of absolute
negative weight on each edge of paths of length two joining its ends.
Every cut using that positive edge must cut at least one edge of each
path. Reserved capacity is removed before handling the next edge.
If this certifies all positive edges, no improvement is possible.
Otherwise branch on the two sides for each row in the original graph,
fixing the first row outside. Bound the possible gain by the current
gain, plus each unassigned row's better contribution against assigned
rows, plus all positive weights between unassigned rows. This overcounts
what a joint assignment can gain, so pruning at a nonpositive bound is
safe. The first positive complete cut suffices.

For the 27 order 28 arrays in `four`, [check28.py](check28.py) checks
each row and column has exactly two nonzero off-diagonal dots, both of
absolute value four. The wide search excludes all cuts with a smaller
side through four. For the rest, use the congruences in
[Matching.md](lean/Matching.md). At odd column size each crossing dot
has new square at least four. At row cut sizes r and s = 28-r, the old
total across the cut is at most 32r for r <= s. The script checks
4rs >= 32r, and transposition handles odd row size. For even sizes the
pairs changing by four modulo eight form two blocks of dimensions
a by b and (r-a) by (s-b). The script tries every r from 5 through 14
and all possible block sizes. An x by y block has at most
min(xy,2x,2y) old nonzero dots. In every even case the combined area
is at least twice the sum of these bounds. The old and new squares sum
to at least 16 per cell there. Squares outside cannot decrease.
This verifies the remaining sizes for these inputs.

## Distance certificates

Each upper bound is the Hamming distance to the actual matrix in
`witness`. Candidate sources include the supplied target, any successful
repair and alternating signed assignments. The latter use up to 24
restarts from random representatives, with a row permutation and column
signs drawn from mt19937_64 seeded by 2100000+id. Alternate exact signed
row and column matchings by the Hungarian algorithm for up to eight
rounds, stopping on lack of progress. These are only upper bounds.
After the budgeted search, successful wider repairs and decoder results,
the four-circulant witnesses and signed assignments from
[polish.cpp](src/polish.cpp) can tighten them. For the unresolved
algebraic cases the latter tests 100 starts of 2000 column sign or
exchange mutations with a fresh optimal signed row assignment each
time. It uses integer acceptance probabilities and seed 1000000+id.

[distance.hpp](src/distance.hpp) begins with the lower bound in
[Theorems](THEOREMS.md). For distinct rows, the changes k_i,k_j
must also obey 2(k_i+k_j) >= |g_ij| by Mark, Section 2 following
Proposition 2.4. Target rows have a common parity of negative counts
since their mutual distances equal the even number n/2. For each of
the two possible parities first reserve zero or one edit per row.
From the remaining pair requirements greedily add positive residuals
on disjoint pairs, largest first. Take the smaller bound over the two
parities, then the larger of this and its column analogue. This proves
`graph_lo`. It need not be the best packing.

An upper witness at h <= n/2 is optimal by separation of Hadamard
matrices. More generally, any smaller candidate distance l must satisfy
l+h >= n, 8l(n-l) <= E and the parity of h. Every target has an even
total negative count since n is even and its row parities agree.

For the remaining distances try increasing allowed radii l. For each
target parity, assign orthogonal target rows in increasing order of
(k_i,i). Each target has such an ordering. No nearest target needs a
row with k_i > n/2 because negating that row would shorten the distance.
For each unassigned row compute a floor from the last assigned pair,
orthogonality to every assigned target row and the chosen parity.
Specifically, a dot g with an already fixed row costs at least |g|/2
edits in this row. Add residual requirements on disjoint unassigned
pairs again. If this sum exceeds the budget, prune. The next cost k
times the number of remaining rows cannot exceed the budget, and
indices smaller than the proposed index need at least k+1. Enumerate
every mask of weight k meeting these conditions and check all assigned
dots exactly. Only an exhausted radius raises the lower bound.
A stopped search returns an interval including the unfinished radius.

One probe is a nonterminal search node or a tested change mask.
The initial per-input budgets are 10^9 through 12, 3 million at 16,
and 200000 above. Rerun unresolved cases at 16 with 60 billion probes.
For larger orders rerun unresolved `four`, `stuck` and `iid5` with
6 billion. The files report the last budget's probe counter, including
the probe that triggered a stop. All distance searches use integer arithmetic
apart from the independent decoder. [test.cpp](src/test.cpp) independently
enumerates every orthogonal row set up to row permutation and sign at
orders 4 and 8. It compares subset assignment and sphere search on 128
examples per order. It also checks move detection and direct repair
against brute force on 32 examples at each order.

## Exhaustive census

[census.cpp](src/census.cpp) covers all sign matrices up to signed
permutations at order 8, E <= 288 at 12, and E <= 256 at 16.
The upper limit at 8 is 8^3(8-1), attained by identical rows.
The search retains duplicates. Its counts are neither counts of
inequivalent matrices nor probabilities under random starts.

Use costs in units of E/8. A pair at Hamming distance h costs
(n/2-h)^2. Choose an anchor row of minimum total incident cost and
negate columns to make it positive. Its incident cost cannot exceed
twice the budget divided by n. Negate the remaining rows as necessary
to keep the high bit zero, representing a positive first column.
At each depth take a row with minimum cost against the prefix,
breaking ties by minimum row word over all remaining rows and column
permutations preserving the prefix. Identical prefix columns form
contiguous groups. Within each, the chosen word must put zeros first
from the high end. The `adj` mask checks exactly these adjacent ties.

For coverage, perform those choices on any completion. Every later
permutation preserves the earlier prefixes. A later row in its final
orientation was an available choice at each previous prefix, so its
key there cannot be smaller than the chosen key. This justifies
filtering the pool on cost and word before adding its cost against
the new row. If the next cost is u, each remaining row costs at least u.
For a particular future row with updated cost w the budget must
therefore accommodate the new row, that row at w, and all other
remaining rows at least at u. These necessary bounds and the anchor
bound retain at least one representative per orbit.

Every final leaf is tested for strict single improvement. For every
positive single stall, [check_traps.cpp](src/check_traps.cpp) tests
arbitrary rectangles by the matching theorem or full enumeration
and runs the distance search with a 100 million probe budget.
All these distances closed. At E <= 16n every other leaf has a
steepest single path to a Hadamard within n/2 edits, checked on each
leaf. Separation certifies its distance. Existence of a stall, its
distance, and whether a strict improvement exists are invariant under
signed permutations. The particular order of tied moves need not be.
