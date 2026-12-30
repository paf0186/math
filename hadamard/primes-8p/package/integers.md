# Odd integers without a zero hypothesis

Young's divisor estimate gives the signed construction on a set of
odd integers of relative density $11/12$. This use of the estimate
requires no hypothesis about zeros. The integer count gives no bound
for prime predecessors.

More precisely, consider odd $m>1$ such that
$$
        m-1\ne 4^h(8t+1)\qquad(h\ge1,\ t\ge0).
$$
All but $o(x)$ such $m\le x$ have $Q(4m)$, and hence $T(8m)$
by [the orientation rule](transfers.md). No nonexistence is asserted
on the omitted classes.

## The analytic input

Use Young 2612.10047, Sections 2.1 and 8 to 11. We spell out the
divisor conclusion stated at the start of Section 9 and proved in
Section 11 in the proof of Theorem 1.1. The final real matrix
existence assertion alone would lose the required congruence.

Take a common dyadic packet order $B\ge8$ through length $4X$, with
$\log B=O(11^{\log^* X})$. Put $g=16^{6B}$, $G_0=64g$, $D=2gG_0$,
$M=Dg$, and $\mathcal L=\log X$. The divisor set consists of primes
$r\equiv1\pmod M$ in $(R,2R]$ for dyadic $R$ with
$\exp(\mathcal L^{9/10})\le R$ and $2R\le X^{1/10}$. Let $\mu$ be
their reciprocal sum. Young, Section 11, gives
$$
 \mu=\frac{(1/10)\log\log X+O(1)}{\varphi(M)}
     =(\log\log X)^{1-o(1)} .
$$
Outside $O(X/\mu)$ odd integers $m\in[X,2X]$ some such $r$ divides
$m$ and the cofactor $n=m/r$ passes the Section 8 test. Explicitly,
put $Y=R^{1/100}$, $H=\lfloor Y/\mathcal L^4\rfloor$ and
$z=H\lfloor n/H\rfloor$. There are primes $p,e$ with
$$
    z-4H\le p<z-3H,\qquad Y<e\le2Y,\qquad Me\mid 2n-1-p .
$$
This is the only analytic input needed here.

## Using the test

Fix an integer $A\ge1$ before choosing the packet order. Arrange
$2^{A+3}\mid M$ by taking the maximum of the original order and a
fixed large enough dyadic order, since $M=2^{7+72B}$. Direct sums of
packets permit this increase (Young 2612.10047, Section 2.1). It
changes $\log B$ by at most a constant depending on $A$, so the
required growth bound and $M=(\log\log X)^{o(1)}$ still hold.
Use that one choice throughout the divisor estimate. No uniform
estimate as $A$ varies is needed.

For a success we have $n\equiv m\pmod M$ and
$k=n-p\equiv1-n\equiv1-m\pmod M$. Suppose $v=v_2(m-1)\le A$.
After division by $2^v$ we have
$$
        k/2^v\equiv -(m-1)/2^v\pmod8 .
$$
The right hand side is odd, so $v_2(k)=v$. By the three-square
criterion in [counting.md](counting.md), a positive $k$ fails exactly
when $v=2h$ is even and $(m-1)/2^v\equiv1\pmod8$.
Since $m$ is odd we have $v\ge1$, so this is exactly the exclusion
in the statement within the cutoff.

For the remaining successes Young 2612.10047, Section 8, gives the
size conditions on $u=k-1$ and $L=De$. In particular the cost
$CB^3L^{14}\ll B^3(2D)^{14}R^{14/100}=o(R)$ fits for every fixed
$C$. The factor $B$ used for signed padding is included here.
Also $r\equiv1\pmod M$ supplies $H(4r)$ by Young, Section 2.2.
Indeed $B\mid r-1$ and the packet at length $(r-1)/B$ with its
Walsh fill gives $H(r-1)$, to which Farrell 2612.11821, Section 8,
equation (8), applies at scale one. Thus [the signed
lemma](../signed-lemma/proof.md) gives $Q(4m)$.

For fixed $A$ the sum of the analytic exceptions is $o_A(x)$ by
summing dyadic blocks meeting $[\sqrt x,x]$ and adding at most
$\sqrt x$ smaller integers. Among all $m\le x$, the discarded
valuations require $m\equiv1\pmod{2^{A+1}}$ and cost at most
$x/2^{A+1}+1$. Divide by $x$, take the upper limit and then let
$A$ grow.

## Relative density

For a fixed $h\ge1$ the excluded integers lie in the one class
$1+4^h$ modulo $8\cdot4^h$. These classes are disjoint, since
$v_2(m-1)=2h$. For $h>H_0$ they are contained in
$1\bmod 4^{H_0+1}$, whose upper relative density among odd integers
is at most $2/4^{H_0+1}$. The finite sums thus pass to the limit.
The total excluded relative density among odds is
$$
      \sum_{h\ge1}\frac{2}{8\cdot4^h}=\frac1{12}.
$$
Removing $m=1$ has zero density, which gives the stated proportion.
