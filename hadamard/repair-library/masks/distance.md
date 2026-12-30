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

## A finite bound

Let $n\ge2$, $l\ge1$ and $0\le r\le n$ be integers. Write
$s=lr$ and $L=2^{3l}$. Assume
$$
 s\le n,\qquad 64s\log n\le n,\qquad Ln^2<2^n .
$$
There is a mask of size at least $r^2/L$ leaving at least
$(1-1/l)n$ visible disagreements for every distinct pair.
This is the conclusion of `Masks.exists_finite_visible_mask` in
[DistanceAudit.lean](DistanceAudit.lean). In the construction
below we can also choose the mask inside a prescribed square
$A\times A$ with $|A|=r$. This location of the witness is a
detail of the paper proof.

## Restricting the affected lines

Suppose the hidden cells lie in $A\times A$.
Consider the support of a difference, of weight $d>0$, meeting
$u$ rows. Each affected row has at least $n/u$ differences by
Farrell, Hexagon 2612.11583, Section 3. Indeed the half-difference
$x$ on that row has $k>0$ nonzero signs and is perpendicular to
every unchanged row. Thus $nk=\|Hx\|^2\le uk^2$, where we write
$x$ as a column and $H$ is the first square. In particular $d\ge n$.
If $u>s$, the rows outside the square already contribute
at least $(u-r)n/u\ge(1-1/l)n$ visible disagreements. The same
argument applies to columns. A violating support therefore meets
at most $s$ rows and at most $s$ columns. Pad the two label sets
to size $s$.

There are at most $n^{2s}$ choices of the two label sets.
By Proposition 3 of [the mask paper](paper/main.tex), the number
of supports to consider at a fixed weight $d\ge n$ is at most

$$
 n^{2s}(2n^2+1)^{2\lfloor sd/n\rfloor}\le 2^d .
$$

Indeed $\log(2n^2+1)\le4\log n$, so the logarithm of the left
side is at most $10sd\log(n)/n\le10d/64$.

## Choosing the hidden cells

Colour the cells of $A\times A$ independently and uniformly
with $L$ colours. If hiding a single colour violates the bound
on a support of weight $d$, it hides more than
$d-(1-1/l)n\ge d/l$ of its cells. For each specified colour
and support, there are at most $2^d$ choices of a subset of
at least $d/l$ cells inside the square. Each such subset has the
specified colour throughout with probability at most
$L^{-d/l}=2^{-3d}$. Including the support count, the chance that
any colour fails at any weight is at most

$$
 L\sum_{d=n}^{n^2}2^d 2^d 2^{-3d}\le L n^2 2^{-n}<1.
$$

Take a colouring for which no colour fails and hide a largest
class. Its size is at least $r^2/L$, proving the finite bound.

For the asymptotic assertion take $l\ge2$ fixed with
$1/l\le\epsilon$ and $r=\lfloor n/(64l\log n)\rfloor$.
The hypotheses hold for all sufficiently large $n$. Then
$r\ge n/(128l\log n)$, so we can take
$c_\epsilon=1/(L(128l)^2)$.
