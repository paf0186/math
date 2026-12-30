# Packing disjoint blocks in a fixed mask

For every sufficiently large power of two n, a mask with more than
C n^2/(log n)^2 hidden cells contains disjoint blocks whose side lengths
and number are powers of two and whose total area is n. The degree-rank
partition makes one of the two kinds of line deletions cheap in each
band. The blocks have the shape used by the trade embedding.

## Averaging over distinct columns

Let the two vertex sets have sizes at most R, and let the edge count be
at least q R^2. Take an integer b > 0 with b <= q R/2. For a row i of
degree d_i, put z_i = max(d_i - b, 0). The number of ordered b-tuples of
distinct neighbors of i is at least z_i^b, since every factor of the
falling factorial is at least z_i. Write r for the number of rows,
v = q R/2 and u = (sum_i z_i)/r. Then

    r u = sum_i z_i >= q R^2 - r b >= R v.

Since r <= R, this gives u >= v. By the power mean inequality and b >= 1,

    sum_i z_i^b >= r u^b >= R v^b.

Count the ordered column tuples with one of their common rows marked.
There are at most R^b column tuples, so some tuple has at least
R (q/2)^b common rows. This argument includes padding with isolated rows
or columns. It uses truncated natural subtraction only inside z_i.

One cannot omit any restriction on the sample size. For
R = b = 2, the two edges of the diagonal matching have density p = 1/2,
but the pair of distinct columns has no common row, even before
deletion. This is the smallest case with 1 <= b <= R where the raw
bound R(p/4)^b can fail under the half-density assumption. When b = 1,
some column has at least pR/2 neighbors by averaging.

## Degree ranks and the deletion budget

Write L = log n, T = n/L, and e for the total hidden-cell count. Sort
both sides by decreasing degree and use ranks starting at 1. A vertex
of rank k has degree at most e/k, since the first k vertices have
degree at least as large as its own.

Use the square of ranks at most r = ceil(KT) for a fixed K >= 1.
The j-th shell has larger endpoint rank in (R/2,R], where R = 2^j r
and j starts at 1. Split by the endpoint of larger rank, with ties
assigned to rows. Let J be the first index for which 2^J r >= n.
For large n, r <= n, and the last radius is at most 2n. Each oriented
band has at most R vertices per side, even at the last padded radius.

In the row orientation, the original degree cap on every incident row
is 2e/R, and the column cap is n. In the column orientation, transpose
the graph. For band edge count m, put x = R/T and p = m/R^2, so p <= 1.
If p < x^(-3), then m < T^2/x.

In a dense band, take a, b and l with lab = n as below. While at least
m/2 edges remain, use q = p/2 in the averaging bound. If b <= pR/4 and
a <= R(p/4)^b, this gives an a by b block. Deleting its rows and columns
costs at most a(2e/R) + bn edges, and both original degree caps still apply
to the residual graph. A sufficient budget for l disjoint blocks is

    m >= 2 l (a(2e/R) + bn).

This reserves half the edges for averaging and includes the budget for
the last deletion. Lean uses the integer degree cap floor(2e/R).
With lab = n, absence of a packing bounds the band by

    m <= 4 e n/(bR) + 2 n^2/a.

## Uniform choices and rounding

Assume p >= x^(-3). Throughout the dense bands, 1 <= x <= 2L, and

    pR >= n/(x^2 L) >= n/(4 L^3).

Take n = 2^k and a = 2^floor(k/4), so a <= n^(1/4) <= 2a. Put
D = log(4/p), y = L/(8D) and take b to be the greatest power of two
at most y. We have D >= log(4) >= 3/4 and D <= 3 log(4x) <= 3 log(8L).
For all sufficiently large n, L >= 1, 24 log(8L) <= L and 16 L^4 <= n.
Thus 1 <= y <= L, and b <= y < 2b. In Lean the exponent of b is the
natural base-two logarithm of floor(y). Since the next power of two is
an integer strictly above floor(y), the upper endpoint remains strict
after undoing the floor.

The inequality 16 L^4 <= n gives b <= L <= pR/4. Also L <= n^(1/4),
so ab <= n^(1/2) <= n and l = n/(ab) is a power of two. Since b D <= L/8,

    R(p/4)^b >= R n^(-1/8) >= n^(5/8) >= a.

Here R >= n/L >= n^(3/4) since x >= 1. Finally y < 2b gives
L < 16 b D. Hence 4n/(bR) <= 64 D/x <= 192 log(4x)/x,
and 2n^2/a <= 4 n^(7/4). These estimates hold for every dense band
at the same sufficiently large n.

## Summation

For x_j = 2^j r/T, we have x_j >= 2^j K. The function
log(4x)/x decreases on x >= 1. The combined coefficient of e over the
two orientations is bounded by

    384 sum_{j >= 1} log(4*2^j*K)/(2^j*K)
      = 384 (log(4K) + 2 log 2)/K.

The two geometric sums have values 1 and 2, respectively. For example,
K = 2^20 as in the paper makes this coefficient less than 1/2. The sum of sparse
charges is at most 2T^2/K. The dense error is at most 8J n^(7/4).
Since 2^J r <= 2n and r >= 1, we may bound J by 1 + log_2 n. The ratio
of this error to T^2 tends to zero by the elementary logarithm versus
power estimate. The central square contributes at most (K+1)^2 T^2
when T >= 1. Thus failure to pack would imply

    e <= e/2 + ((K+1)^2 + 2/K + 1) T^2

for all sufficiently large n. This bounds e by an absolute constant
times T^2. Every rank is covered, including the final incomplete shell.

## Lean files

`Masks/PackFinite.lean` proves the common-row estimate, deletion
budget and disjoint packing. `Masks/Pack.lean` proves the rank bounds
and assembles the shells into `Masks.packing` with the two numerical
inputs made explicit in `Masks/PackScales.lean`.
`Masks/BandChoice.lean` proves the uniform choice input.
`Masks/BandSum.lean` proves the summation input by bounding the
logarithms directly as in the paper. The two inputs are applied
in `Masks.dyadic_packing` in `Masks.lean`. See `PackAudit.lean`
and `Audit.lean` for the corresponding axiom checks.
