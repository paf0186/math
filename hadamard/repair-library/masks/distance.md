# Masks retaining nearly the full minimum distance

Fix $0<\epsilon<1$. For all sufficiently large $n$, there is a
fixed mask with at least $c_\epsilon n^2/\log^2 n$ hidden cells,
where $c_\epsilon>0$, such that every two distinct labelled real
Hadamard matrices disagree in at least $(1-\epsilon)n$ visible
cells. At powers of two the order of the hidden area is optimal
by [the mask paper](paper/main.tex), Theorem 1, since any such
mask is safe.

Consequently $e$ errors and $h$ additional erasures on the visible
part permit unique identification when $2e+h<(1-\epsilon)n$.
Indeed, two candidates consistent with the received data up to
$e$ errors could disagree only at the erased cells and in the
union of their two error sets. We give no efficient decoder here.

## Restricting the affected lines

Let $l\ge2$ be an integer with $1/l\le\epsilon$. Confine the
hidden cells to a fixed square of side
$r=\lfloor n/(64l\log n)\rfloor$, and set $s=lr$. We will
retain distance at least $(1-1/l)n$.

Consider the support of a difference, of weight $d>0$, meeting
$u$ rows. Each affected row has at least $n/u$ differences by
Farrell, Hexagon 2612.11583, Section 3. Indeed the half-difference
$x$ on that row has $k>0$ nonzero signs and is perpendicular to
every unchanged row. Thus $nk=\|Hx\|^2\le uk^2$, where we write
$x$ as a column and $H$ is the first square. In particular $d\ge n$.
If $u\ge s$, the rows outside the square already contribute
at least $(u-r)n/u\ge(1-1/l)n$ visible disagreements. The same
argument applies to columns. A violating support can therefore be
padded into some $s$ by $s$ square.

By Proposition 3 of [the mask paper](paper/main.tex), the number
of supports to consider at a fixed weight $d\ge n$ is at most

$$
 \binom ns^2(2n^2+1)^{2\lfloor sd/n\rfloor}
 \le n^{2s}(2n^2+1)^{2sd/n}\le 2^d .
$$

Indeed $\log(2n^2+1)\le4\log n$, so the logarithm of the middle
expression is at most $10sd\log(n)/n\le10d/64$.

## Choosing the hidden cells

Colour the $r$ by $r$ square independently and uniformly with
$L=2^{3l}$ colours. If hiding a single colour violates the bound
on a support of weight $d$, it hides more than
$d-(1-1/l)n\ge d/l$ of its cells. For each specified colour
and support, there are at most $2^d$ choices of a subset of
at least $d/l$ cells inside the square. Each such subset has the
specified colour throughout with probability at most
$L^{-d/l}=2^{-3d}$. Including the support count, the chance that
any colour fails at any weight is at most

$$
 L\sum_{d=n}^{n^2}2^d 2^d 2^{-3d}\le L n^2 2^{-n}=o(1).
$$

Take a colouring for which no colour fails and hide a largest
class. Its size is at least $r^2/L$, which gives the claim.
