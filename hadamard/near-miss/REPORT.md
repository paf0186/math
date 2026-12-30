# Near misses and repair in real Hadamard matrices

Small positive Gram error guarantees that strict single-entry descent
will repair a sign matrix. The guarantee ends where the nonorthogonal
pairs can form a matching on both axes. For n divisible by four and at
least 16, the sharp uniform cutoff is **E < 16n**.

Here E is the squared Frobenius norm of XX^T - nI, so each unordered
pair of distinct rows contributes twice its squared dot product.
Distance is the least number of entries to change to obtain any
Hadamard matrix, with row and column labels fixed. Equivalently,
minimize over all representatives and all signed row and column
permutations. No assumption of prior existence is needed for the
low-error result.

## The cutoff

Below the cutoff a positive error determines the exact distance.
These are the only possibilities in the stated range.

| E | Distance | Strict entry flips to zero |
| --- | --- | --- |
| 8(n-1) | 1 | 1 |
| 16(n-2) | 2 | 2 |

Every choice of improving entry works, and the resulting Hadamard
matrix is unique within distance two. For infinitely many orders, at
E = 16n there are examples at distance n with no strictly improving
rectangle of any size. A single entry and an exchange of opposite
signs within a line are special cases. Whole row or column exchanges
preserve E. The result concerns strict descent. It leaves paths using
equal or increasing steps open.

Thus the normalized cutoff is 16/n. In particular no fixed positive
bound on E/n^2 forces a bounded number of edits in all orders. At the
boundary even nearest distance n occurs, although E/n^2 tends to zero.
The theorem does not produce a matrix below the cutoff at an order
where existence is unknown.

[Theorems and proofs](THEOREMS.md) give the parity argument, equality
case and construction. The key distinction is between two exceptional
rows, whose flip scores force an improvement, and homogeneous partitions,
where all dots are multiples of four. The construction makes each
Gram defect four times a perfect matching. It works at order 4q
whenever q >= 2 admits a skew Hadamard matrix, including all powers
of two from order eight. Each paired set of rows requires two edits,
and the explicit witness attains the sum of these requirements.

For any particular Hadamard target at distance d we also obtain

    8d(n-d) <= E <= 8d(n+d-2).

The upper inequality supplies a lower bound on distance using only E.
The lower inequality rules out some larger candidate distances.
[Sharp.lean](lean/NearMiss/Sharp.lean) includes a stronger upper
inequality using the second moment of the edits per row.

## Finite checks of the boundary

The [exhaustive census](TABLES.md#exhaustive-low-error-census)
first finds a positive single-flip stall at 16n at each of orders
8, 12 and 16. At that error every stalled leaf has a matching on
both axes, nearest distance n and no improving rectangle. At the
same error there are improvable matrices only two entries from a
Hadamard matrix. At order 8 distance four also occurs there.

Below 16n the order 12 census gives the same two levels as the theorem.
Order 8 has the extra level E = 120 at distance three. The search
covered the full range at 8, through 288 at 12 and through 256 at 16.
It retains multiplicities, so the counts measure search leaves.
The existence or absence of a stall is exhaustive within these ranges.
At order 4 there are no positive single stalls by Mark, aiXiv
2611.03103, Section 3 after Theorem 3.3. We did not repeat his
normalized landscape enumeration.

Order 8 has no other positive rectangle-stall energy. At order 12,
E = 256 already has rectangle stalls at distances eight and ten.
At E = 280 even distance seven can occur with and without an improving
rectangle. [Stall types](results/traps.csv) supplies a witness and an
example for each combination. Finding a local minimum only tests the
absence of an immediate strict improvement.

## Independent starts

For each order we descended from independent uniform signs by steepest
single flips. Each nonzero endpoint was then given to every repair
rule. The [per-order table](TABLES.md#independent-random-starts)
uses 256 starts per order. The [energy bands](TABLES.md#error-dependence-within-positive-stops)
separate the positive endpoints by E/n^2.

At order 8 most starts reached zero directly. At order 16 only two
did. Arbitrary rectangle descent then repaired 18 of the 254 remaining
cases. At order 20 all starts stalled. Although many accepted further
rectangle improvements, none reached zero under the specified rule.
The exact search found no improving rectangle even at the starting
stop for 38 of these 256. Each of those 38 was at least 22 entries
from every Hadamard matrix. At larger orders the limited search also
found no repair on random stops. There a failed search does not in
general certify a minimum over all rectangles.

The association between E and repair is not monotone. For example,
at order 12 the three stops at the smallest observed error, 192, all
resisted every rectangle. In the next occupied band, 1.5 <= E/n^2 < 2,
37 of 62 stops reached zero by rectangle descent. At order 16 the mean
exact distance increased from 13.73 in that band to 23.13 for
3 <= E/n^2 < 3.5. The bands include all stops, irrespective of whether
repair succeeded. Sparse bands have very small denominators.

## Controls and algebraic examples

The clearest comparison holds E fixed. A flip in one row on n/4
columns and a flip on three rows and their n/4 columns of agreement
both give E/n^2 = 1.5. Yet all sampled strips repaired by single flips,
whereas at orders 12, 20 and 28 none of the triples did. Their exact
distances were n/4 and 3n/4 respectively. At orders 16, 24 and 32
the triple group contained both distances. See the
[paired controls](TABLES.md#controls-at-identical-error). These
frequencies describe the selected representatives and draws.

The direct test of Farrell, Hexagon 2612.11583, Section 5,
repaired all 5973 positive inputs made by one rectangle in one step.
This is a check on the implementation. It can return another labelled
Hadamard. All 999 controls with n/2 distinct cells flipped also repaired
by strict single flips in this sample. The exact nearest distance there
is n/2 by separation.

The [four-circulant inputs](TABLES.md#algebraic-inputs-from-four-circulants)
use the array of Banica, Hexagon 2612.04791, Section 9. Each of the
58 chosen inputs is a certified rectangle stall. At orders 20 and 28
they have E = 32n. At order 20 four have distance 20 and two have
distance 32. At order 24 they attain E = 16n and distance 24.
At order 32 all have E = 16n. Ten have distance 32 and the other
seven have distance at least 38. Thus even among these boundary
examples the distance need not equal n. The first positive error of
the array construction is a restricted minimum. We do not determine
the first stall in the full space at 20 or 28.

[Individual examples](results/algebraic.csv) include Banica's order 20
bad block at E = 1280. The search certifies no improving rectangle
and bounds its distance between 38 and 56. Farrell's order 8 example
excluding two reversals has distance five and did repair by strict
single flips. For Mark's tensor family the repair of Theorem 7.3 is
optimal for every factor of order m. Four disjoint column pairs per
layer force distance 7m^2. This is a theorem, with a
[separate proof and audit](THEOREMS.md#the-tensor-examples-of-mark).

## Random corruption versus local stops

The finite variant of Kline's decoder recovered the original on every
5 percent independent-noise trial at orders 20 through 32, but returned
no Hadamard matrix on the random stops at those same orders. At order
12 it returned a Hadamard on 114 of 213 positive stops, exceeding the
90 reached by the specified rectangle path. At 16 the corresponding
counts were 14 and 18. A decoder can leave a strict local minimum
because it need not decrease E at each operation.

The [noise table](TABLES.md#independent-entry-noise) distinguishes any
Hadamard from exact recovery of the hidden labelled matrix. The
[separate fixed-target experiment](kline/README.md) uses more trials
and more flip rates. Neither experiment tests the asymptotic theorem
itself. In particular the finite correlation grid, clipping, splits
and numerical tolerances differ from Kline's construction.

## Relation to previous work

The new results relative to the papers checked here are the converse
and descent guarantee through the next level, the matching obstruction
and its equality family, the two-sided distance calculation, and the
optimality certificate for Mark's tensor repair. The computations add
distance and repair classifications to the small-order energy lists
and compare the same repair policies on independent starts, algebraic
examples and perturbations. These comparisons concern the cited
versions. They are not a claim of priority over every possible source.

* Henriksson, [Zenodo 24491094 v1](https://doi.org/10.5281/zenodo.24491094),
  Theorem 1.1, proves one-entry recovery for 0 < E < 16(n-2).
  Proposition 4.1 gives examples at equality. Theorems 1.2 to 1.4
  treat minimum covers, the determinant gap and orthogonal rounding.
  Corollary 1.5 gives existence equivalences. Section 9 lists energies
  below 64, 152 and 192 at orders 4, 8 and 12. We use the overlap as a
  check on a search for distances and stalls. Question 10.2 asks which
  next levels still imply bounded repair distance. The cutoff and
  equality examples give a sharp uniform answer.
* Kline, [Hexagon 2612.04862](https://hexagonmath.org/2612.04862),
  Theorem "Local count" (`thm:main`), bounds the count near any sign
  centre by exp(Cd/log n) for n <= d <= n^2. Lemma 5.1 gives the
  separation n. A count upper bound alone does not supply a target.
  Kolpakov's [decoding-radius note](https://github.com/sashakolpakov/butson_towers/blob/9ad9e0eeefec5fe48694106ed279ad5c1dbf553b/theory/proofs/hadamard_decoding_radius.md),
  section "Recognizing and recovering individual rows", gives recovery
  from fewer than n/2 edits. Our hypothesis is on Gram error.
* Farrell, [Hexagon 2612.11583](https://hexagonmath.org/2612.11583),
  Section 5, Theorem `th:repair` and Proposition `pr:three`, treats
  one-step rectangle repair and the obstruction from five pairwise
  nonorthogonal rows to two reversals. Our obstruction rules out
  even a strict decrease for a different class of inputs.
* Mark, [aiXiv 2611.03103](https://aixiv.online/pdf/2611.03103),
  Theorem 2.2, Lemma 2.3 and the discussion after Proposition 2.4,
  gives one-entry recovery at E = 8(n-1), energy 8A(n-A) for
  rank-one rectangular damage of area A and a weighted graph lower
  bound. Lemma 3.1 and Theorems 3.2 and 3.3 analyze entry moves and
  traps. Theorem 7.3 supplies the tensor witness used here.
* Banica, [Hexagon 2612.04791](https://hexagonmath.org/2612.04791),
  Sections 6 to 8, studies sign search, simultaneous strict optima
  for several objectives and escape costs. Theorems 7.2 and 9.1
  supply the bad group and the four-circulant construction.
* Kline, [Hexagon 2612.07930](https://hexagonmath.org/2612.07930),
  Theorem 2 and Part V, Sections 1 to 4, treats random sign flips for
  a fixed target. Our implementation and deviations are documented
  [separately](kline/DEVIATIONS.md).
* Suksmono, [arXiv:1606.03815](https://arxiv.org/pdf/1606.03815),
  equation (6), uses absolute correlations for simulated annealing.
  His [Entropy paper](https://doi.org/10.3390/e20020141), equation
  (10) and the subsequent algorithm, studies simulated quantum
  annealing. Suksmono and Minato, [arXiv:1902.07890](https://arxiv.org/pdf/1902.07890),
  equation (8), use squared correlations over unordered pairs, E/2
  here, in a quantum annealing formulation. Lv and Xiao,
  [arXiv:2610.14416](https://arxiv.org/pdf/2610.14416), Example 2,
  formulate prescribed-entry Hadamard construction as binary orthogonal
  optimization. These objectives and feasible sets matter when comparing
  search results. We did not rerun the annealing or smoothing benchmarks.
