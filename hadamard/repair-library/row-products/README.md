# Recovery from sparse row products

A labelled Hadamard matrix can be recovered from independent erasures
and sign errors when the product of three rows has a sparse expansion
in the row basis. The same decoder works if a small absolute mass lies
outside the main terms. It learns the expansion from the observations
without a tensor factorization or a switch history. It uses an arbitrary
fixed order of the row labels to form groups and voting blocks. The
order can come from the array indices and carries no information about
how H was constructed.

## Recovery theorem

Write H for the fixed sign square of order n with orthogonal rows, and
let T(i,a,b,k) be the inner product of the pointwise product of rows
i,a,b with row k, divided by n. Let s be a positive integer. For each
distinct i,a,b, assume there is a set of at most s coefficients outside
which the sum of their absolute values is at most 1/16. In particular,
this includes exact support at most s. Observe a cell with probability
p, and flip an observed sign with probability (1-rho)/2. All choices
are independent, with 0 < p,rho <= 1.

There is an absolute constant K such that, for n >= 4 and

    n p^4 rho^8 >= K s^2 log n,

a polynomial time decoder recovers all n^2 labelled signs with
probability at least 1 - O(n^(-2)). The bounds are uniform over the
targets with the stated coefficient condition. The algorithm below
uses p, rho and s and takes polynomially many real arithmetic
operations and comparisons. For rational parameters it has polynomial bit
complexity in the input size, including the parameter lengths.

### Estimate the expansions

For a target column j, let Z be the observed array with zeros for
erasures. For four distinct rows set

    E(i,a,b,k;j) = sum over l != j of Z(i,l) Z(a,l) Z(b,l) Z(k,l)
                   / (n p^4 rho^4).

The expectation omits one term of magnitude 1/n. Each unscaled
summand is independent across l, lies in [-1,1], and has second
moment p^4. For its centered version Y, and |t| <= 1/2, the estimate
exp(tY) <= 1 + tY + t^2 Y^2 follows from the series on [-1,1].
Therefore the expectation of exp(tY) is at most exp(t^2 p^4).
Apply exponential Markov in both directions with
t = rho^4/(64s). The probability of a centered scaled error exceeding
1/(32s) is at most 2 exp(-n p^4 rho^8/(4096 s^2)). The rate assumption
gives n >= 32s for sufficiently large K. A union bound over at most
n^5 estimates bounds the probability that any error exceeds
1/(16s) by O(n^(-2)).

If one index is repeated, the repeated signs square to 1 and the
coefficient is the normalized dot product of the remaining two
rows. In particular, for distinct i,a,b the coefficients at i,a,b
vanish. Set those estimates to zero.

### Threshold and pack the estimates

Keep estimates of magnitude at least 1/(8s), setting the rest to
zero. Call the resulting coefficients w. Fix a witness set S of at
most s main coefficients in an expansion. On a column with every
estimation error at most 1/(16s), each retained true coefficient
has magnitude at least 1/(16s). The tail budget permits at most s
such coefficients outside S, so there are at most 2s retained terms.
This count also bounds the number of true coefficients of magnitude
at least 1/(16s) in any distinct triple.

Each main coefficient costs at most 3/(16s) in absolute error,
even when dropped. Outside S the error is bounded by the original
tail budget 1/16 plus the at most s retained estimation errors.
Thus the total absolute error is at most 5/16.

For a fixed i and j take one group for each unordered pair a,b
avoiding i. A group contains a,b and its retained output indices.
Every group has at most 2s+2 <= 4s members. A vertex k is an
endpoint of at most n-2 groups. If k is a retained output, then
T(i,a,b,k) has magnitude at least 1/(16s). For each choice of a,
the same coefficient occurs as T(i,a,k,b) by symmetry, so there
are at most 2s choices of b. Thus each vertex occurs in at most
3ns groups. When a greedy selection takes a group, at most 12ns^2
groups intersect it, including itself. There are (n-1)(n-2)/2
initial groups. For n >= 4, at least n/(64s^2) disjoint groups
are selected.

### Decode the target column

Condition on all observations outside column j. The retained weights
and groups are then fixed. Use the score

    Y = Z(a,j) Z(b,j) sum over k of w(k) Z(k,j) / (p rho)^3

from each selected group. All three factors use disjoint cell sets,
and scores from distinct groups are independent. Write
x = sum over k of w(k) H(k,j). Then E[Y] = H(a,j) H(b,j) x.
The exact expansion gives x = H(i,j) H(a,j) H(b,j) before
thresholding or estimation error, so H(i,j) E[Y] is at least 11/16.

The normalized true coefficients have squared sum 1 by Parseval.
The absolute error bound shows that both the Euclidean norm of w
and |x| are at most 21/16. Independence gives the exact second
moment

    E[Y^2] = ((1-p rho^2) sum over k of w(k)^2 + p rho^2 x^2)
             / (p^3 rho^6).

In particular, the second moment is less than 2/(p^3 rho^6).
Take consecutive blocks of ceil(80/(p^3 rho^6)) scores, ignoring an
incomplete block. Chebyshev bounds the probability that a block
average has the wrong sign or is zero by 1/16. The averages are
independent. With B full blocks, the sign of their median is wrong
with probability at most 2^B (1/16)^(B/2) = 2^(-B), counting
ties as possible errors. The rate assumption implies
n p^3 rho^6 / s^2 >= K log n, so a sufficiently large K makes
B at least 4 log_2 n.

This bound conditions only on the other columns for each cell.
Apply it on the event that the estimates for that column are
accurate, then sum over the cells and add the probability of any
inaccurate estimate. Conditioning on accuracy of all columns at
once would destroy the independence needed for the scores.

All estimates can be formed with at most O(n^5) elementary operations
by reusing four-row sums when omitting a column. The estimate
threshold can be compared to the integer sum by multiplication.
The common positive normalization cancels from the final sign
comparisons. Group formation, packing and block voting each take
polynomial time.

## Structural examples

In the Walsh square the product of rows indexed by x,y,z is the
row indexed by x+y+z in the binary group. The expansion has one
term. For a tensor A x B the coefficient is the product of the
coefficients of A and B, by factoring the column sum. Tensoring
Walsh with a fixed Hadamard square of order b gives support at most b.

Let H' = M H, where M is orthogonal with at most h nonzeros in
each row and column, and H' is a sign square. The product of
three new rows expands into at most h^3 products of old rows.
Each old product has an expansion with at most s terms, including
repeated triples because s >= 1 and their product is a single row.
Every old row expands into at most h new rows via M^T, so the
new support is at most h^4 s.

For a closed quadruple, pick a field and a column in it. Let u
be that column's four signs on the quadruple. On this block the
switch is the reflection I - uu^T/2. In any column the four
signs v have the same product as u. The number of disagreements
is even, so either v = +/-u or u^T v = 0. The reflection negates
exactly the chosen field. Outside the block it acts as identity.
A round of disjoint such switches uses a matrix with h <= 4.
After d row rounds a bound is min(n,256^d s). Arbitrary column
switches between these rounds do not satisfy this argument.

## Computation

The script counts nonzero coefficients over all unordered triples,
checks every single closed row quadruple switch on each input, and
tests the decoder with independent simulated erasures and flips.
It uses exact integer signs and rational channel parameters. Give it
a file with one matrix per line, each row a hexadecimal word, as in
McKay's catalogue. For the five order 16 representatives, run

    curl -fsS https://users.cecs.anu.edu.au/~bdm/data/hadamard/had16.txt -o had16.txt
    python3 check.py had16.txt
    python3 check.py had16.txt --p 7/8 --rho 7/8 --trials 20

The first matrix has support 1 on all 560 triples. The other four
have maximum support 4, with respectively 256, 384, 448 and 448
triples of support 4. The column histograms match the row histograms
on these representatives. Every one-switch output has maximum
support 4 except 16 outputs from the second input, which have
support 1. The no-noise decoder recovered all five matrices.
At p = rho = 7/8, none of the 100 trials recovered the whole
matrix, and the cell error counts ranged from 92 to 143. This
setting falls below the theorem's sufficient sample size. The script takes the number of equal voting
blocks as a parameter so small experiments can use one block.

## Sources and scope

Kline, Hexagon 2612.07930, Theorems 1 and 2, treats arbitrary
preselected targets at constant rates for separate erasure and
flip models. Part G, Section 1, and the section "Scope and open
problems" specify the score-model restrictions and discuss vanishing
density. The decoder here uses fitted four-row interactions and
selects groups of rows before readout. Kline, Hexagon 2612.04862,
Theorem 1.1 and the noise remark in Section 1, gives uniqueness
for general fixed targets in the vanishing-density regime of that
paper. The local stability and trade results discussed in Hexagon
2612.11970, Sections 2 to 4, and Hexagon 2612.11583, Sections 3 and
6, concern structured near misses or different observations.
Orrick, arXiv:math/0507515v4, Section 3.2 and Proposition 3.2,
gives the closed-quadruple switch. Section 5.1 describes how
switching connects the order 16 classes. McKay's catalogue supplies
the five representatives, as also used in Hexagon 2612.01003v1,
Section 5. [Orrick](https://arxiv.org/abs/math/0507515v4),
[McKay](https://users.cecs.anu.edu.au/~bdm/data/hadamard.html),
[Kolpakov](https://hexagonmath.org/2612.01003v1).

This decoder leaves open efficient recovery at vanishing density
for arbitrary fixed Hadamard matrices, a sharp rate for the sparse
class, and coefficient support under alternating row and column
switches.

Can one replace the expansion tail bound by a gap between closed
and nonclosed quadruples and a supply of disjoint closed triples
through each target row? A closed quadruple gives an exact product
identity. The question is whether selecting and combining those
votes can give polynomial recovery at vanishing observation density
even when the tail bound is too large.

## Lean

From this folder, source the repository's tools/lean-env.sh, then run

    lake exe cache get
    lake build
    lake env lean Audit.lean
    lake env lean ExamplesAudit.lean
    lake env lean WorkAudit.lean

The project imports the rational Hadamard definition from the
repository's after-Young port at the shared Lean and Mathlib pins.
Sign entries and their exact coefficients are rational. The audit
casts them to real numbers for thresholding, the sign margin and
group selection, where the decoder's estimates may be real. The
packing bound applies to every selection meeting all groups. The
audit lists greedy_pack_properties for disjointness and coverage,
and greedy_row_groups for the size bound attained by the greedy
scan in any order of the candidate pairs.

The audit also prints the row expansion, its norm, the structural
coefficient bounds and the switch on a column. The observation law is
a finite product over columns and rows, with erased, kept and flipped
outcomes at each cell. The audit checks the bias and concentration
of each estimate, and the exact moments and independence of scores
from disjoint groups. The selected group count is at least
n/(64 s^2). The vote uses the sign of the lower median, assigning -1
to a zero median. The probability bound counts ties as possible
errors.

The recovery_success_bound theorem gives probability at least
1 - 3/n^2 of recovering every labelled sign when
n p^4 rho^8 >= 65536 s^2 log n, with natural logarithms.
The decoder takes the observations, p, rho, s and a fixed order of
the row labels. The bound holds for every such order. For a target
column, estimation and packing use only the other columns. The proof
averages the bound for each cell over its accurate off-column
observations, then adds the probability of any inaccurate estimate.


[WorkAudit.lean](WorkAudit.lean) checks the integer implementation for
p = a/b and rho = d/e. Each channel parameter is represented by positive
integers. The block length uses integer ceiling division. The threshold
test multiplies through by a common positive denominator. The same
normalization cancels from the block signs. Theorem `integer_decode_eq`
proves equality to the original decoder, and `integer_recovery_bound`
gives the success guarantee directly for the integer version.

The count in `estimate_table` is 9 n^5 arithmetic operations and
index comparisons for the table once the common denominator is ready.
It tabulates each four-entry product once, sums over all columns, then
subtracts the omitted term. The integer version omits the division.
The scan in `scan_correct` maintains the occupied rows and produces the
same selection as the greedy definition. In this model
`decoder_work_le` bounds the shared numerator work, threshold decisions,
row tests and marks, score arithmetic, block additions and sign tests
by 13 n^5 + 4 n^4. It counts each threshold comparison as one decision
and takes indexed table reads as given.

For ternary inputs, partial numerator sums have magnitude at most n,
partial score sums at most n^2 and full or partial block sums at most
n^4. The bound on complete blocks uses their existence, so the ceiling
in the block length need not be small on arbitrary inputs. The operands
of the threshold comparison are bounded by explicit products of n, s
and fixed powers of the channel integers. Converting these bounds to
bit running time with ordinary integer arithmetic and array indexing
is the remaining implementation argument on paper.

`ExamplesAudit.lean` checks the binary Walsh row product, its exact
support and the tensor support bound. It also checks the passage from
distinct to arbitrary triples. `Round` assigns the same four rows and
field column to every member of a switched block. Empty blocks leave
the row unchanged. The mixing matrix is orthogonal and has at most
four nonzero entries in every row and column. `switched_support`
proves the bound after d rounds for exact support.

The proposal is Section 4 of the repair brainstorm dated December
29, 2026, written by a Codex agent running gpt-6.3-astra.
