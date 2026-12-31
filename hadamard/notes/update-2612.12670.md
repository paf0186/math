# Update on Recent progress on the Hadamard conjecture

31 December 2026. Working notes following Patrick Farrell,
[Recent progress on the Hadamard conjecture, Hexagon 2612.12670v1](https://hexagonmath.org/2612.12670v1),
Sections 3, 4 and 6.

For odd $m$ put $n=4m$. Section 6 asks, among other things, whether
a positive proportion of odd $m$ admit a sign square of order $n$
with Gram error $O(n)$, and whether a positive proportion admit a
quaternary Hadamard matrix of order $2m$. A pair of periodic sequences
gives a way to study both questions with the same error measure.

**Bounded total periodic error would suffice for the first question.
Zero would suffice for the third.** There is a gap between them.
Every nonzero error in this construction gives real Gram error at
least $32n$, already above the $16n$ threshold of Section 4.1.
No positive-proportion result follows yet.

## What changed since the note

* **Repair at equality.** For almost all odd $m$, Gram error at most
  $16n$ guarantees repair within two entries. The exceptional case
  in [2612.12644v1, Theorem 2.1](https://hexagonmath.org/2612.12644v1)
  requires a matching square. Its two weighing matrices force both
  $m-1$ and $m+1$ to be sums of two squares. This gives density zero.
  The [matching square calculations](matching-quaternary/README.md)
  also show why putting the two matrices into the real and imaginary
  parts fails. At the order-36 example with no completing transversal,
  changing 18 positions between real and imaginary and choosing the
  signs afresh does work. This counts positions in an order-18
  quaternary array, not edits in the original real square.
* **Which quaternary constructions could reach positive density?**
  Write $Q=R+iS$. If each row has at most three imaginary entries
  and $2m>20$, one of $2m-1,2m-5,2m-9$ must be a sum of two
  squares. There is a separate density-zero argument whenever the
  eigenvalues of $S^TS$ all belong to one fixed finite list as $m$
  varies. In particular it rules out a fixed bound on the component
  sizes of the bipartite graph of imaginary positions. See the
  [two density arguments](quaternary/README.md).

## Two sequences, two questions

Take $x,y$ of length $m$ over $\{1,-1,i,-i\}$ with indices modulo
$m$. Write

$$
 c_h=\sum_j(x_{j+h}\overline{x_j}+y_{j+h}\overline{y_j}),
 \qquad P=\sum_{h\ne0}|c_h|^2 .
$$

For the circulants $X_{jk}=x_{k-j}$ and $Y_{jk}=y_{k-j}$ form

$$
 Q=\begin{pmatrix}X&Y\\-Y^*&X^*\end{pmatrix}.
$$

The blocks are circulant. The entire array need not be circulant,
so the circulant obstruction cited in Section 3 does not apply to
this construction in general. Commutation makes the off-diagonal
Gram blocks zero. Both diagonal Gram blocks are $XX^*+YY^*$,
with diagonal $2m$ and the remaining entries given by the $c_h$.
Thus $\|QQ^*-2mI\|_F^2=2mP$.

For any complex matrix $Z$ put

$$
 \rho(Z)=\begin{pmatrix}\Re Z&-\Im Z\\\Im Z&\Re Z\end{pmatrix}.
$$

The real expansion $H=\rho((1+i)Q)$ has sign entries. Since
$\rho$ preserves products, takes adjoints to transposes and doubles
the squared Frobenius norm,

$$
 E(H)=\|HH^T-nI\|_F^2=8\|QQ^*-2mI\|_F^2=4nP.
$$

For each shift, within either sequence the number of changes of
type between real and imaginary is even. Thus both parts of $c_h$
are even. Nonzero shifts come in distinct conjugate pairs since $m$
is odd. Hence $8\mid P$. This is sharp already for $m=3$ with
$x=(1,1,1)$ and $y=(-1,1,1)$.

## Separating positions from signs

Write $x_j=i^{a_j}(-1)^{s_j}$ and $y_j=i^{b_j}(-1)^{t_j}$.
The binary sequences $a,b$ mark the imaginary positions. In
$\mathbb F_2[z]/(z^m-1)$ let $f^*(z)=f(z^{-1})$. After normalizing
the combined weight of the two masks to be odd, an exact pair needs

$$
 aa^*+bb^*=1,\qquad sa^*+as^*+tb^*+bt^*=0.
$$

One can choose any symmetric $b$ omitting zero and set $a=1+b$.
Here $1$ is the single position at zero. This gives $2^{(m-1)/2}$
mask pairs before identifying symmetries. For any pair passing
the first equation, all solutions of the second are

$$
 (s,t)=\lambda(a,b)+\mu(b^*,a^*),\qquad \lambda^*=\lambda,
$$

leaving $(3m+1)/2$ binary choices of coefficients before fixing
overall signs. See [the derivation](quaternary/signs.md#periodic-pairs).

These two tests also affect repair. Before applying signs, a nonzero
shift gives $2d$ imaginary terms, equally split between $i$ and $-i$.
Here $d$ is the combined mask weight minus the sum of the two
overlaps with that shift, so the first test makes $d$ odd.
The real contribution $2(m-d)$ is then divisible by four. The
second test says an even number of imaginary terms change sign.
The total number of terms changing sign is even, since a sequence
and its shift have the same sign product. So an even number of
real terms change sign too. Both parts of $c_h$ are now multiples
of four. For pairs passing both tests, $32\mid P$, and a nonzero
error gives $E(H)\ge128n$. At $m=3$, $x=(1,1,1)$ and $y=(i,1,1)$
give $P=32$.

**A search for small positive error can miss its best candidates
if it imposes all the tests for zero error.**

## A comparison at length 17

With $a=1+b$, moving one symmetric pair changes the answer.

| Imaginary positions of $y$ | Signing with $P=0$ |
|---|---|
| $\pm1,\pm2,\pm3,\pm4$ | None for these masks |
| $\pm1,\pm2,\pm3,\pm6$ | Exists |

Both supports pass the first binary test. Both permit the same sums
at frequency zero because they have equal sizes. The distinction
comes from the other shifts. The [search](quaternary/pairs.py)
and an [independent enumeration](quaternary/direct.py) agree.
These are tests at a known order. The exclusion concerns one mask
pair in this construction only.

## Questions to pursue

1. Which symmetric supports admit signs giving exact cancellation?
   A test distinguishing the two length-17 cases before enumerating
   signs would be useful. Compare overlap counts, Fourier magnitudes
   and the balance equations modulo eight.
2. Can the two sums be chosen first? Summing the correlations gives
   $|\sum x|^2+|\sum y|^2=2m$ for an exact pair. This specifies four
   integer squares. Keeping both imaginary sums bounded would force
   one of finitely many shifts of $2m$ to be a sum of two squares,
   again a density-zero condition.
3. For each support, what is the least positive $P$? Can one reach
   $P=0$ by coordinated changes of signs or positions? Count the
   changes in the two sequences separately from real entry edits.
   A bounded $P$ on a positive proportion would answer the first
   question in Section 6 even without a repair procedure.

## Status and checks

These are paper arguments and finite computations. The new deductions
have no Lean verification. The linked notes give the proofs and the
scope of each computation. Run from the repository root with Python
3.10 or later.

```sh
python3 -B hadamard/notes/matching-quaternary/check.py hadamard/near-miss/levels/completion/odd/pair3.txt
python3 -B hadamard/notes/quaternary/check_core.py
python3 -B hadamard/notes/quaternary/pairs.py
python3 -B hadamard/notes/quaternary/direct.py
```
