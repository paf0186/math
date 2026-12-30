# The odd part and the prime sample

The same signed construction works for almost all odd integers and
for the odd parts of almost all prime predecessors. The second assertion
needs a count in the prime sample, because an exceptional set of density
zero among integers could contain that whole sample.

Use (G) of Farrell 2612.11821, Section 1. For each power of two $q$,
including one, and each Dirichlet character $\chi$ modulo $q$,
$L(s,\chi)\ne0$ when $\Re s>1/2$, apart from the principal pole at
one. This includes imprimitive characters. Under (G),

* all but $o(x)$ odd $m\le x$ have $Q(4m)$ and hence $T(8m)$,
* for all but $o(x/\log x)$ odd primes $P\le x$, write
  $P-1=2^jm$ with $m$ odd. Then $Q(4m)$ and all the applicable
  conclusions of [the table](transfers.md) hold simultaneously.

In particular we get $H(32P)$ on the full prime sample, and
$Q(P-1)$, $T(2(P-1))$ and $H(8P)$ for $P\equiv1\pmod4$ outside
the same exceptional set. The positive relative density of this class
follows from Farrell 2612.09452, Theorem 3.4. The new classes modulo
32 compared to Theorem 1 of the draft are 5, 13 and 21.

## Test and filling prime

On a dyadic block $X\le m<2X$ put $\mathcal L=\log X$. Choose
a common dyadic packet order $B\ge8$ through length $8X$ as in
Farrell 2612.11821, Section 3. Put
$$
 g=16^{6B},\quad G_0=64g,\quad D=2gG_0,\quad M=Dg=2^{7+72B}.
$$
Then $M=(\log\log X)^{o(1)}$ and $64\mid M$. Use dyadic $R$ with
$2R\le X^{1/10}$ and either the original lower cutoff
$\exp(\mathcal L^{9/10})$ or the extended one $\mathcal L^{4000}$.
Write $N=X/R$, $Y=R^{1/100}$ and $H=\lfloor Y/\mathcal L^4\rfloor$,
where $H$ without an argument denotes a length.

A prime $r\in(R,2R]$ dividing $m$ gives $N/2\le n=m/r\le 2N$.
Use the cofactor test of Farrell 2612.11821, Section 5. With
$z=H\lfloor n/H\rfloor$, require primes $p,e$ such that
$$
 z-4H\le p<z-3H,\qquad Y<e\le2Y,\qquad Me\mid w=2n-1-p.
$$
Primality of $e$ and its oddness for large $X$ make the last condition
equivalent to the two divisor tests for $M$ and $e$ there.

Fix a sufficiently large threshold $b$ for the block parameter.
Declare blocks below $b$ misses. Following Farrell 2612.11821,
Sections 6, 8 and 9.3, call $r\equiv1\pmod8$ eligible if, with $r$
as target prime, the original test succeeds on the odd part of $r-1$.
That test uses the original grid and divisors congruent to one modulo
the modulus of its own block. It supplies a real Hadamard matrix of
order eight times that odd part. Since $8\mid r-1$, Walsh
multiplication gives $H(r-1)$, and equation (8) at scale one gives
$H(4r)$. This choice does not depend on success of the signed test.
Under (G), Proposition 2 gives (SI), so Section 9.3 bounds original
misses by
$$
 O_b\big((x/\log x)\exp(-\sqrt{\log\log x})\big).
$$
The reciprocal sum of the omitted primes converges, since the tail
integral after partial summation is bounded by a constant times
$\int_1^\infty \exp(-\sqrt t)\,dt$.

## Width and residues

For a passing odd cofactor put $L=De$, $Q_0=w/L$, $u=n-1-p$ and
$k=u+1$. As in Farrell 2612.11821, Section 6, $g\mid Q_0$,
$w=n+u\le4X$, $p=w-2u-1$ and $3H\le u\le5H-2$.
In particular $u$ is odd, since the interval lies above two and
$n$ is odd. At the bottom of the extended grid $Y\ge\mathcal L^{40}$
and $H\gg\mathcal L^{36}$. Uniformly on both grids,
$L/u\ge D\mathcal L^4/5$, so $L\ge100(u+1)$,
$L\ge u\log^3u$ and $\min(u,L-u)\ge8gG_0^2$ eventually.
For every fixed $C$,
$$
 CB^3 L^{14}\le CB^3(2D)^{14}R^{14/100}
              =R^{14/100+o(1)}<R<r .
$$
Here even $\log M=o(\log R)$ uniformly, by the stated lower
cutoffs. Thus the [signed width and filling](../signed-lemma/proof.md)
apply with $H(4r)$ once $k$ is a sum of three squares. The resulting
order is $Q(4nr)=Q(4m)$.

We have $k\equiv1-n\pmod M$. The Gauss and Legendre theorem on
three squares says that a natural number is such a sum precisely
when it is not $4^h(8t+7)$ with $h,t\ge0$. See Traverso Gianini,
*The three squares theorem*, revision
`783ec66b0db2ff2acf75cc2cd22a9e69737411b5`,
`ThreeSquaresLib/Main.lean`, `ThreeSquares.sum_three_sq_iff`.
For the qualitative assertion use just two sets of eligible divisors,
one for each of $r\equiv1,9\pmod{16}$. Since $9^2\equiv1\pmod{16}$,
the two possible values of $n$ modulo 16 differ by eight.

* If $m\equiv3\pmod4$, either choice makes $k\equiv2\pmod4$.
* If $m\equiv5\pmod8$, choose $n\equiv13\pmod{16}$. Then
  $k\equiv4\pmod{16}$, so $k/4\equiv1\pmod4$.
* If $m\equiv1\pmod8$, choose $n\equiv9\pmod{16}$. Then
  $k\equiv8\pmod{16}$.

An odd valuation or an odd part congruent to one modulo four rules out
the forbidden form in every case.

## Counting the two sets

Use the extended grid. For either set $T$ of eligible divisors,
partial summation as in Farrell 2612.11821, Section 7, equation (7),
and Section 9.3 gives
$$
 S=\sum_{r\in T}\frac1{r-1}
  =\frac18(\log\log X-\log\log\log X)+O_b(1).
$$
Indeed the contribution for $9\bmod16$ is the difference of those
for $1\bmod8$ and $1\bmod16$. The lower cutoff has double logarithm
$\log\log\log X+\log 4000$, the upper one $\log\log X-\log 10$.
Rounding the endpoints to full dyadic blocks costs $O(1)$.
Dropping ineligible primes and replacing $1/(r-1)$ by $1/r$ both
cost $o(1)$ on this interval. Thus both reciprocal sums diverge.

Here is the moment argument for the prime sample, as in Farrell
2612.11821, Section 7.1. Fix $j\ge1$, put $a=2^j$, and take all odd
$m$ in the block with $P=am+1$ prime. For $d=1$, a member of $T$,
or the product of two distinct members, $d\mid m$ selects a reduced
class of $P$ modulo $2ad$, specified by $P\equiv a+1\pmod{2a}$
and $P\equiv1\pmod d$. Its count is $T_j/\varphi(d)+E_d$ where
$$
 T_j=\frac{\operatorname{Li}(2aX+1)-\operatorname{Li}(aX+1)}
               {\varphi(2a)}\sim X/\log X.
$$
The moduli are distinct and at most $2aX^{1/5}$. Farrell 2612.09452,
Theorem 4.2, at both endpoints gives $\sum_d|E_d|\ll_j X/\mathcal L^5$,
including at most $O(X^{1/5})$ endpoint corrections. For the number
$W$ of divisors in $T$, the first two unnormalized moments are
$T_jS$ and $T_j(S^2+S-\sum_{r\in T}(r-1)^{-2})$ up to this error
times at most two. Consequently the sum of $(W-S)^2$ is at most
$T_j S+O_j((1+S)^2X/\mathcal L^5)$. At most $o_j(X/\mathcal L)$
sample points miss $T$ entirely.

For odd integers in the block the count of odd multiples of each
odd $d$ is $X/(2d)+O(1)$. The same expansion with $1/r$ and $X/2$
gives a total centered second moment at most
$(X/2)\sum_{r\in T}1/r+O((1+S)^2 X^{1/5})$. At most $o(X)$ odd
integers miss $T$. Apply each estimate twice on the full sample and
take a union. This permits the choice of set to depend on $m$.

By Farrell 2612.11821, Sections 5, 7.2 and 9.1, failures of the
cofactor test on the extended grid cost $O(N/\mathcal L^4)$ per
scale in the interval of cofactors. Counting pairs before imposing
primality costs at most
$$
 O\left(\sum_R\sum_{R<r\le 2R}\frac{X}{R\mathcal L^4}\right)
 \ll \frac{X}{\mathcal L^4}\sum_{r\le X}\frac1r
 \ll X/\mathcal L^3 .
$$
Here the inner sum can include all positive integers. A miss with
a divisor in the required set contributes at least one such pair.
This proves the two block estimates. Equivalently for the prime
upper bound one can apply Section 9.2, equation (10), to each set
and use the same bad pairs. This latter route uses the upper sieve
already formalized in `PrimeOrders/Primes/Upper.lean`.

Summing dyadic blocks meeting $[\sqrt x,x]$ gives the integer result,
since the relative errors tend uniformly to zero there and the sum
of lengths is $O(x)$. For fixed $j$ use blocks up to $x/2^j$ and
discard $m\le\sqrt x$. This gives $o_j(x/\log x)$ exceptions.
For any fixed $J$ the primes with $j\ge J$ lie in $1\bmod 2^J$,
of relative density $1/\varphi(2^J)$ by Farrell 2612.09452,
Theorem 3.4. Let $J$ grow after taking the upper limit, as in
Farrell 2612.11821, Section 8. The transfer table therefore holds
outside a single exceptional set of the asserted size.
