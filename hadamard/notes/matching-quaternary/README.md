# Matching squares and quaternary supports

Let $m>1$ be odd, $n=4m$ and $r=2m$. Can a matching square of order
$n$ give a quaternary Hadamard matrix of order $r$? The two questions
about Gram error and quaternary matrices in Farrell,
[2612.12670v1, Section 6](https://hexagonmath.org/2612.12670v1),
ask for constructions on a positive proportion of odd $m$.
Matching squares occur only on a set of density zero. Even where one
exists, passing to a quaternary matrix requires changing at least $r$
positions between real and imaginary. Sometimes $r$ suffice.

These are working notes. The arguments are on paper, with finite
checks in [check.py](check.py). There is no Lean verification of the
new arguments or computations.

## The proposed construction

In a matching square each row has exactly one nonorthogonal partner,
with inner product $4$ or $-4$, and likewise for columns. By Farrell,
[2612.12644v1, Theorem 4.1](https://hexagonmath.org/2612.12644v1),
up to signed row and column permutations the matching squares are
exactly

$$
\begin{pmatrix} A+B & A-B \\ A-B & A+B \end{pmatrix},
\qquad AA^T=(m+1)I,\quad BB^T=(m-1)I,
$$

where $A,B$ are ternary squares of order $r$. At each position
exactly one of them has a sign and the other has zero.

The matrix $A+iB$ has fourth roots of unity as entries. Its Gram
matrix is $rI+i(BA^T-AB^T)$. Amicability $AB^T=BA^T$ would make this
a quaternary Hadamard matrix. It would also give
$(A+B)(A-B)^T=2I$. Each sign determinant is divisible by $2^{r-1}$
by subtracting the first row from all the others. Their product
cannot be $2^r$ for $r>2$.

## A lower bound allowing arbitrary signs

Write $D=|B|$ entrywise. For any quaternary Hadamard matrix $Q$ of
order $r$, let $C$ be the binary matrix marking its imaginary entries.
Count one switch wherever $C$ differs from $D$. All signs may change
freely. This cost measures only the supports.

For two distinct rows of $Q$, the entrywise quotients contain $a$
copies each of $1,-1$ and $b$ copies each of $i,-i$ by orthogonality.
Thus $a+b=m$, the ratio of the row products is $(-1)^a$ and the two
rows of $C$ differ in $2b$ places. In particular all row weights of
$C$ have the same parity.

Two unchanged rows of $D$ have weight $m-1$ and even overlap by
$BB^T=(m-1)I$. Hence $b$ is even and $a$ odd. Their row products in
$Q$ must be opposite, so at most two rows can be unchanged.

If the row weights of $C$ are even, at least $r-2$ rows each cost at
least two switches. This costs more than $r$ since $r\ge6$. If odd,
every row costs at least one switch. The same argument applies to
columns since $B^TB=(m-1)I$. The lower bound is therefore $r$, with
equality requiring one switch per row and column. It applies after
arbitrary row and column permutations and fourth-root phase changes
of $Q$.

## A necessary symmetry at equality

Suppose the row weights of $C$ are odd. Write them as $2k_u+1$ and
the corresponding products of entries of $Q$ as $i(-1)^{p_u}$. For
distinct rows $u,v$ with overlap $h=(CC^T)_{uv}$ we have

$$
b=k_u+k_v+1-h,\qquad p_u+p_v\equiv m-b\pmod 2.
$$

Thus $h\equiv c_u+c_v\pmod 2$ for $c_u=p_u+k_u\pmod 2$.

At cost $r$, permute columns of both supports so the switches lie on
the diagonal. Over $\mathbb F_2$, $C=D+I$ and $DD^T=0$, giving

$$
D_{uv}+D_{vu}\equiv c_u+c_v\pmod 2.
$$

So $Z=J-2D$, with $J$ all ones, becomes symmetric after this column
permutation and multiplying row $u$ by $(-1)^{c_u}$. In particular
the multisets of absolute inner products of distinct rows and of
distinct columns must agree.

## Three examples

The three records in `cases` in [check.py](check.py) give $A,B$ and,
in the first two cases, $Q$. Each string gives two first rows $x,y$
in the alphabet `. + - i j` for $0,1,-1,i,-i$. The square they encode is

$$
\begin{pmatrix}X&Y\\-Y^*&X^*\end{pmatrix},\qquad
X_{kl}=x_{l-k},\quad Y_{kl}=y_{l-k}\quad (k,l\bmod m),
$$

where $*$ denotes conjugate transpose and indices start at zero.

| Case | Matching order | Quaternary order | Switches |
| --- | ---: | ---: | ---: |
| A | 36 | 18 | Minimum 18 |
| B | 68 | 34 | Minimum 34 |
| C | 68 | 34 | At least 38 |

Cases A and B attain the bound by direct computation. Case A uses
the [order 36 input](../../near-miss/levels/completion/odd/pair3.txt)
of Farrell, [2612.12644v1, Theorem 4.4](https://hexagonmath.org/2612.12644v1).
No choice of one row per matched pair in that square extends to a
Hadamard matrix. Our support changes need not preserve those rows.
Cases B and C show that attainability depends on the input even at
a fixed order.

### Why case C requires at least 38

The largest absolute inner product of distinct rows of $Z$ is 14,
while 17 disjoint column pairs have absolute inner product 22.
This rules out 34 switches by the symmetry test.

Below 38 switches, the row and column weights of $C$ must be odd,
since even weights would cost at least 64. The total cost is even.
At cost 36 one row and one column have three switches each and all
others have one each. After discarding switches on those two lines,
$s\ge30$ switches remain, each alone in its row and column.

Permute rows and columns so these switches occupy the first $s$
diagonal positions. For pairs of these rows the same overlap
calculation applies, since each changed only on its diagonal. The
leading $s$ by $s$ submatrix of $Z$ is symmetric up to row signs.
Within it, absolute row inner products are at most $14+(34-s)$,
so the same holds for columns. If $s>30$, at least one of the 17
pairs survives and has absolute inner product at least $22-(34-s)$,
which exceeds the bound.

If $s=30$, call a row a minority row for a pair when its contribution
opposes the sign of the full column inner product. By computation
any four rows together are minority rows for at least six of the 17
pairs. Apply this to the four omitted rows. At most four pairs lose a
column. Some surviving pair therefore loses at least one opposing
contribution. Its absolute inner product is at least $22-3+1=20$,
above the bound of 18. This argument allows any target $Q$.

### Repeating the finite checks

From this folder run

```sh
python3 check.py ../../near-miss/levels/completion/odd/pair3.txt
```

The checker uses only Python 3 and integer arithmetic. It verifies
the complementary supports and weighing identities, compares case A
with the cited input, checks the two quaternary witnesses and their
switch counts, and checks the inner products and all four-row choices
used for case C. It does not determine the exact minimum for case C.

## Density and the repair threshold

Let $W$ be integral of order $2m$ with $WW^T=wI$ for a positive
integer $w$. For every prime $p\equiv3\pmod4$, $v_p(w)$ is even.
To see this, suppose $e=v_p(w)$ is odd. Take Smith form
$UWV=\operatorname{diag}(d_i)$ with $U,V$ unimodular. The valuations
$a_i=v_p(d_i)$ in increasing order pair to $e$, since
$wW^{-1}=W^T$ has the same Smith factors as $W$ and its diagonal
form has entries $w/d_i$ in reverse divisibility order.

Divide each of the first $m$ rows of $UW$ by its $p^{a_i}$. The
rows remain integral and independent modulo $p$, as multiplication
by $V$ shows. Their inner products vanish modulo $p$ since
$(UW)(UW)^T=wUU^T$ and $a_i+a_j<e$ for these indices. Extend them
to a basis over $\mathbb F_p$. Its Gram matrix has the form

$$
\begin{pmatrix}0&R\\ R^T&S\end{pmatrix}
$$

with determinant $(-1)^m\det(R)^2$, a nonsquare since $m$ is odd.
A basis Gram determinant must be a nonzero square.

Applying this to both $A,B$ shows that $m+1$ and $m-1$ must each
be a sum of two squares by the two-square theorem. Even the condition
on $m-1$ alone gives density zero among odd $m$. For every finite set
of primes $p\equiv3\pmod4$, excluding valuation one in $m-1$ leaves
a proportion $\prod_p(1-1/p+1/p^2)$ by the Chinese remainder theorem.
These products tend to zero since the sum of $1/p$ over these primes
diverges. Indeed, for $s>1$ the Euler product for
$\zeta(s)/L(s,\chi_4)$ is
$(1-2^{-s})^{-1}\prod_{p\equiv3\pmod4}(1+p^{-s})/(1-p^{-s})$,
where $\chi_4$ is the nonprincipal character modulo four. The ratio
diverges as $s$ decreases to one since $0<L(s,\chi_4)\le1$ by the
alternating series. A convergent reciprocal sum would bound the product.

Consequently, for almost all odd $m$, every sign square $X$ of order
$n=4m$ with $\|XX^T-nI\|_F^2\le16n$ is within two entries of a
Hadamard matrix. Below $16n$ this follows from Farrell,
[2612.11970v1, Theorem 1.1](https://hexagonmath.org/2612.11970v1)
(the zero case is immediate). At equality apply Farrell,
[2612.12644v1, Theorem 2.1](https://hexagonmath.org/2612.12644v1),
since the matching alternative has density zero.

This gives no construction of such sign squares. Whether a matching
square always implies a Hadamard matrix at the same order remains
unresolved here.
