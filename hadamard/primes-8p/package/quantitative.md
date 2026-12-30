# Upper bounds for missed orders

Keeping all the eligible residue classes certified by the gap modulo
64 saves a power of the logarithm in both counts. The estimate counts
misses of a sufficient test, so it gives only an upper bound on
failures of matrix existence.

Assume (G) and use the notation of [counting.md](counting.md). Put
$$
       f(x)=\left(\frac{\log\log x}{\log x}\right)^{3/16}.
$$
At most $O(xf(x))$ odd integers $m$ up to $x$ fail to have both
$Q(4m)$ and $T(8m)$. For odd primes up to $x$ the joint exceptional set
for the odd part, the predecessor when $j\ge2$ and
[the entire table](transfers.md) has size $O((x/\log x)f(x))$.

## The residue choice

Fix the block threshold $b$ large enough for the signed fill in
[counting.md](counting.md). For each odd residue $a$ of $m$ modulo
64 choose the following test. For $r\equiv1\pmod8$ put
$u=r\bmod64$. Its inverse modulo 64 is $66-u$, since
$u(2-u)=1-(u-1)^2$. Thus $n=m/r$ lies in the class $a(66-u)$.
The map from the eight possible classes of $r$ to the eight classes
of $n$ over $a\bmod8$ is a bijection. The table records which
cofactors to retain and the resulting number of divisor classes.

| Class of $a$ | Classes retained for $n$ | Number |
| --- | --- | --- |
| $3\bmod4$ | All | 8 |
| $5\bmod8$ | All except $5\bmod32$ | 6 |
| $1\bmod8$ | $9\bmod16$, $33\bmod64$ or $49\bmod64$ | 6 |

Indeed $k\equiv1-n\pmod{64}$. In the first row $v_2(k)=1$.
In the second, $k/4$ is odd, and only $5\bmod32$ gives
$k/4\equiv7\pmod8$. In the third row the first two choices give
valuations three and five, respectively. The last gives
$k/16\equiv1\pmod4$. All retained classes exclude the three-square
obstruction. For instance, the class $n\equiv1\pmod{64}$ does not decide
whether the gap is forbidden. We discard that class.

## Reciprocal sums

Let $T_a$ consist of the eligible primes in the retained classes on
the extended grid for the block $X\le m<2X$. Write $\mathcal L=\log X$.
By Farrell 2612.09452, Theorem 3.4, and partial summation, the sum
of $1/r$ over a single reduced class modulo 64 between $y$ and $z$
is $(\log\log z-\log\log y)/32+O(1)$ uniformly for $3\le y\le z$.
Apply partial summation with weight $1/(t\log t)$ to the estimate
for the sum of $\log r$ over these primes. The error $O(t/\log^2t)$
gives bounded endpoint terms and an integral bounded by a constant
times $\int_3^\infty dt/(t\log^3 t)$.

On the full dyadic blocks the two endpoints are within a factor
two of $\mathcal L^{4000}$ and $X^{1/10}$. Ineligibility costs
$o(1)$ by Farrell 2612.11821, Section 9.3. Since
$\sum_{r>y}1/(r(r-1))=O(1/y)$ even over integers, both sums
$\sum_{r\in T_a}1/r$ and $S_a=\sum_{r\in T_a}1/(r-1)$ are at least
$$
       \frac{6}{32}(\log\mathcal L-\log\log\mathcal L)-O_b(1).
$$
In particular $\exp(-S_a)\ll_b f(X)$ uniformly over $a$.

## Avoidance

For odd $m$ with $2^jm+1$ prime and $2^j\le\mathcal L^3$,
Farrell 2612.11821, Section 9.2, equation (10), gives the upper
bound $O((X/\mathcal L)\exp(-S_a))$ for missing $T_a$ entirely.
Apply it to the full sample with $T_a$ fixed. Restriction to
$m\equiv a\pmod{64}$ can only decrease this count.

For integers the upper half of equation (11) there already suffices.
Group the primes in bands $X^{1/(10\cdot4^{i+1})}<r\le X^{1/(10\cdot4^i)}$
for $i\ge0$. Each nonempty band has mass at most $0.4$ for large
$X$ with independent divisibility probabilities $1/r$,
since these are smaller than $1/(r-1)$. With the same cutoffs
$k_i=2(i+1)$ the model expectation of the product of upper weights
is at most
$$
 \exp\left(\sum_{i\ge0}
 \frac{0.4^{2i+3}}{0.6(2i+3)!}\right)
 \prod_{r\in T_a}(1-1/r)\ll_b f(X).
$$
Indeed the independent model has probability of no divisor in a band
at least $0.6$, and the expected excess is at most the corresponding
factorial moment. Each monomial for a squarefree product $d$ counts
$X/d+O(1)$ multiples on the whole block. The same product occurs at
most once by unique factorization and the disjointness of the bands.
The bound $d\le X^{41/90}$ of Section 9.2 leaves a total error
$O(X^{41/90})=o(Xf(X))$.

One can also use the arithmetic large sieve, Farrell 2612.09452,
Theorem 2.5. Put $l=\lfloor X^{1/10}\rfloor$ and take level $l^5$,
with excluded class zero at each $r\in T_a$. The full product of
denominator weights is $\prod_{r\in T_a}(1+1/(r-1))$. Its reciprocal
is $\prod_{r\in T_a}(1-1/r)\ll_b f(X)$. Under the normalized product
weights the mean of $\log d$ is $\sum_{r\in T_a}(\log r)/r\le2\log l$
for large $l$ by Farrell 2612.09452, Theorem 3.4. By Markov's inequality
the weight lost at $l^5$ is at most $2/5$ of the total. The numerator is $O(X)$
by the $O(X+Q^2)$ form of Theorem 2.5.

## Missed cofactors and summation

For each $a$ the bad pairs cost $O(X/\mathcal L^3)$ by Farrell
2612.11821, Section 9.1, before imposing primality. Take the union
of the avoidance and bad pair bounds for the 32 possible $a$. This
gives the block bounds $O_b(Xf(X))$ for integers and
$O_b((X/\mathcal L)f(X))$ for primes in the stated range of $j$.

For the prime count discard $2^j>(\log x)^2$ as in Farrell
2612.11821, Section 9.3. Those primes are one modulo the first power
of two above $(\log x)^2$, costing $O(x/\log^2 x)$. The remaining
$m\le\sqrt x$ cost $O(\sqrt x\log\log x)$. On all remaining blocks
$\log X\asymp\log x$, $2^j\le\mathcal L^3$ for large $x$ and
$f(X)\ll f(x)$. The sum of block lengths is
$O(\sum_{j\ge1}x/2^j)=O(x)$. For integers discard $m\le\sqrt x$
and sum the remaining blocks directly. The discarded terms are
smaller than the respective bounds since $1/\log x=o(f(x))$.
