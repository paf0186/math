# Searching for signs on a fixed imaginary support

Working calculations for the [quaternary question](README.md), on
paper with Python 3.10 or later for the finite checks. No Lean check.

## A general matrix

Put $r=2m$ with $m$ odd. Multiply rows and columns of a quaternary
Hadamard matrix by fourth roots to make the first row and column
all ones. Write the remaining entries as $(-1)^{T_{jk}}i^{B_{jk}}$,
where $T,B$ are binary of order $N=r-1$. In this section use
$\mathbb F_2$ for matrix equations.

First the support must satisfy

$$
 B\mathbf1=B^T\mathbf1=0,\qquad BB^T=B^TB=I+J.
$$

Indeed a core row of imaginary weight $w$ has even $w$ and full
row product $(-1)^{m-w/2}$ by comparison with the first row.
Thus by the quotient count in [Section 1](README.md#1-at-most-three-imaginary-entries-per-row)
two core rows overlap oddly on their imaginary positions. Transpose
for the column statement.

Put $q_j=\mathrm{wt}(B_j)/2\bmod2$ for rows $B_j$.
The sign matrices surviving all row and column balances modulo four
are exactly

$$
 T=J+FB,\qquad F=F^T,\quad F\mathbf1=0,\quad
 \operatorname{diag}F=q.
$$

This means both parts of every off-diagonal Gram entry are divisible
by four. Exact zero still needs to be tested.

For $2u$ signs to sum to zero modulo four the number of minus
signs must equal $u$ modulo two. Comparison with the first row
gives $T\mathbf1=\mathbf1$ and $T_j\cdot B_j=q_j$. For rows $j,l$
put $x=T_j+T_l$ and $d=B_j+B_l$. The real quotient positions require

$$
 x\cdot(\mathbf1+d)=m-\mathrm{wt}(d)/2\pmod2.
$$

The first coordinate contributes no minus sign. The right side is
$q_j+q_l$ since the overlap is odd. Thus $F=TB^T$ is symmetric.
The imaginary condition follows since the negative imaginary count
has parity $(x+B_l)\cdot d=q_j+q_l+1=\mathrm{wt}(d)/2\bmod2$.
Now $F\mathbf1=0$ and $FB=T(I+J)=T+J$. Conversely the displayed
choice of $T$ gives $TB^T=F$ and all these congruences.

For columns the analogous symmetric matrix is $B^TFB$ with zero
row sums and diagonal $B^Tq$. Its $l$th diagonal entry equals half
the weight of column $l$ modulo two. Indeed, sum the rows of $B$
selected by this column over $\mathbb F_2$. The sum is $\mathbf1+e_l$
of weight $N-1$ divisible by four. For even-weight vectors the
half-weight of a sum modulo two is the sum of their half-weights
plus all pairwise overlaps. Here the overlap term is
$\binom{\mathrm{wt}(B_{\cdot l})}{2}$, proving the assertion.

The sum of the $q_j$ is zero by this same rule applied to all rows,
since their sum is zero and $\binom N2$ is even. Choose all bits
strictly above the diagonal and away from the last column of $F$
freely. Fill the last column by row parity. The last row parity
follows automatically. Thus there are exactly $(N-1)(N-2)/2$
free bits for each admissible mask.

Run `python3 -B check_core.py` for the order-six check.
[The checker](check_core.py) enumerates the two possible core mask
shapes up to row and column permutations. On each, it generates
64 sign choices by this rule and checks every row and column dot
modulo four. Exactly 12 of the 64 give zero off-diagonal entries
over the Gaussian integers. Thus even at order six the congruences
alone do not suffice.

## Periodic pairs

Write $x_j=i^{a_j}(-1)^{s_j}$ and $y_j=i^{b_j}(-1)^{t_j}$ for
$j\in\mathbb Z/m\mathbb Z$. If for all nonzero $h$,

$$
 \sum_j(x_{j+h}\overline{x_j}+y_{j+h}\overline{y_j})=0,
$$

then the [two-circulant array](../matching-quaternary/README.md)
with blocks $X,Y;-Y^*,X^*$ gives a quaternary Hadamard matrix.
The off-diagonal block vanishes by commutation and the displayed
sums give the diagonal blocks.

In $\mathbb F_2[z]/(z^m-1)$ write $f^*(z)=f(z^{-1})$. Rotate
the phase of $y$ by $i$ if necessary to make the combined mask
weight odd. Then two necessary conditions are

$$
 aa^*+bb^*=1,\qquad sa^*+as^*+tb^*+bt^*=0.
$$

For any nonzero shift the product of the $2m$ quotients is one.
By the quotient count there are $d$ occurrences of each of $i,-i$
with $d$ odd. Thus the overlap sum of the two masks with their
shifts is even, proving the first identity. With all signs positive
the imaginary contributions already sum to zero because each
sequence changes type equally often in each direction. Negating
terms must preserve this sum modulo four. Thus among positions
of different type the count of changed signs is even. For $x$
this count modulo two is $\sum_j(s_j+s_{j+h})(a_j+a_{j+h})$.
Including $y$ gives the second identity.

The complete solution of the second identity, assuming the first, is

$$
 (s,t)=\lambda(a,b)+\mu(b^*,a^*),\qquad \lambda^*=\lambda,
$$

with arbitrary $\mu$. Indeed the two displayed generators have
determinant one, and $\lambda=sa^*+tb^*$. This leaves $(3m+1)/2$
sign bits before fixing the two overall signs. Individual masks
need not be invertible.

### A family to test

For any symmetric $b$ omitting zero take $a=1+b$ in the group
ring. Then $aa^*+bb^*=1$. Varying $b$ allows arbitrarily large
weights. Summing the periodic correlations gives
$|\sum x|^2+|\sum y|^2=2m$. A uniform bound on both imaginary sums
would leave a fixed finite list of shifts of $2m$ that must include
a sum of two squares. The sieve in the
[matching notes](../matching-quaternary/README.md#density-and-the-repair-threshold)
again gives density zero.

At $m=17$ compare these supports of $b$. Both pass the binary
support equation and have the same size.

| Indices in $b$ | Outcome for this two-circulant array |
|---|---|
| $\pm1,\pm2,\pm3,\pm4$ | No signing |
| $\pm1,\pm2,\pm3,\pm6$ | A signing exists |

Run `python3 pairs.py` here. [The script](pairs.py) represents
a polynomial by the integer whose bit $j$ is coefficient $j$.
It stores the first sequence's autocorrelations by the value of
$sa^*+as^*$, and searches the corresponding bucket for the negatives
of the second sequence's correlations. Each sequence has its first
sign fixed positive. Only half the nonzero shifts are needed since
opposite shifts give conjugates. The search is exhaustive for the
two specified mask pairs, not over all arrays of order 34. A separate
check constructs the full matrices and takes integer inner products
for orders 18, 22, 26, 30, 34 and 38. These are tests at known orders.
No asymptotic construction follows from the sample.
