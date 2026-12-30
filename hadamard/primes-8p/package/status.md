# Lean coverage

Lean proves the joint prime table and the odd integer orders with
the quantitative bounds under dyadic nonvanishing (G) alone. The
separate integer argument without (G) uses Young's published divisor
estimate as an explicit hypothesis. Its proof is on paper. The
signed fill, the three-square theorem, the transfers and the
relative density of the admissible set have no analytic hypothesis.

## Checked declarations

The new namespace is `Young.SignedOrders`.
[FinalAudit](Package/FinalAudit.lean) lists the main theorems with
the definitions of their matrix orders, samples, and hypotheses. The
individual audits below also check the supporting lemmas. They allow only
`propext`, `Classical.choice` and `Quot.sound`.

At `88d05406918049548942c3ae78df3551ed3f8de2` all 14 audits passed.
Their 65 reports cover the 46 public theorems in the package and
10 imported results. [Axioms.txt](Axioms.txt) contains one report
per distinct declaration. The final audit repeats nine of them.

| File and statement | Scope | Audit |
| --- | --- | --- |
| [Hits](Package/Hits.lean), [Targets](Package/Targets.lean) | Definitions of the cofactor test, both samples and the prime table. The imported results include the signed fill, Traverso Gianini's three-square theorem and the prime estimates from Farrell 2612.11821, Sections 4 to 9. | [InputsAudit](Package/InputsAudit.lean) |
| [Count](Package/Count.lean), `count` | Under (G), for each fixed threshold, successful divisors for almost every odd integer and for the odd parts of almost all odd prime predecessors. | [CountAudit](Package/CountAudit.lean) |
| [Gap](Package/Gap.lean), `threeSquares_of_safe`, `eventually_quaternary_of_pass`, `of_hit` | The congruence gives a three-square gap. Above one threshold every odd integer with a hit gives $Q(4m)$. | [GapAudit](Package/GapAudit.lean) |
| [Cells](Package/Transfers/Cells.lean), `cellsOfQuaternary`, `tiledOfQuaternary`, `realOfTiled` | $Q(q)$ gives a real matrix in rotation cells and $T(2q)$, which gives $H(2q)$. | [CellsAudit](Package/CellsAudit.lean) |
| [Determinant](Package/Transfers/Determinant.lean), `determinantTransfer` | For a prime $r$ congruent to one modulo four, $Q((r-1)/2)$ gives $Q(2r)$. The same audit checks the complex labelled fill. | [PatternAudit](Package/PatternAudit.lean) |
| [Scale](Package/Transfers/Scale.lean), `scaleTransfer`, and [Transfers](Package/Transfers.lean), `tableOfOddPart` | $Q(s(P-1))$ gives $Q(4s^2P)$ at scales one and two. The prime table follows from $Q(4m)$ at the odd part. | [TransfersAudit](Package/TransfersAudit.lean) |
| [Orders](Package/Orders.lean), `signedPredecessorOrders`, `signedOrders` | Under (G) only, $Q(4m)$ and $T(8m)$ for both samples. One prime exceptional set covers $H(32P)$, the table and, for $j$ at least two, $Q(P-1)$, $T(2(P-1))$ and $H(8P)$. | [OrdersAudit](Package/OrdersAudit.lean) |
| [Young](Package/Young.lean), `young_almost_odd`, `young_almost_odd_tiled`, `young_admissible_density` | The divisor estimate gives $Q(4m)$ and $T(8m)$ outside $o(x)$ exceptions in the admissible set. The relative density $11/12$ is proved without an assumption. | [YoungAudit](Package/YoungAudit.lean) |
| [Screen](Package/Screen.lean), `of_class_hits` | The fixed residue tests cover all odd targets. | [ScreenAudit](Package/ScreenAudit.lean) |
| [Mass](Package/Mass.lean), `rateMass` | Under (G), every fixed filter has the reciprocal sum needed for the exponent $3/16$. | [MassAudit](Package/MassAudit.lean) |
| [IntegerRate](Package/IntegerRate.lean), `integerRate` | With (G) and the preceding estimate, the signed test misses $O(xf(x))$ odd integers. | [IntegerRateAudit](Package/IntegerRateAudit.lean) |
| [PrimeRate](Package/PrimeRate.lean), `primeRate` | With the same inputs, the signed test at the odd part misses $O((x/\log x)f(x))$ primes. | [PrimeRateAudit](Package/PrimeRateAudit.lean) |
| [RateOrders](Package/RateOrders.lean), `signedRateOrders` | Under (G) alone, both quantitative bounds for the full conclusions of `signedOrders`, including the joint prime table. | [RateOrdersAudit](Package/RateOrdersAudit.lean) |
| [Closed](Package/Closed.lean), `signedPredecessorOrdersClosed`, `signedOrdersClosed`, `signedRateOrdersClosed` | The predecessor, joint prime table and quantitative order theorems without (G), using `dyadicG` and Alpoge and contributors' theorem `LFunction_ne_zero_of_half_lt_re` in the [pinned GRH package](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean). | [ClosedAudit](Package/ClosedAudit.lean) |

The signed construction retained from the [finite project](../signed-lemma/README.md)
is the theorem `Young.Eight.Rows.Signed.quaternary`. Its three-square
premise is discharged in this package. The original draft's
`ShortWidth`, `AllSI` and `Counting` do not occur in these results.

## Proof choices

The paper calculation in [counting.md](counting.md) presents the two
moments. The Lean proof of `count` uses the same two divisor sets and
the same charge for bad pairs. For the prime upper bound it imports
the upper sieve and dyadic summation from the frozen
`PrimeOrders/Primes` project. For integers it uses the arithmetic
large sieve of Farrell 2612.09452, Theorem 2.5, with residue zero
excluded at every prime in the set. Keeping just the prime denominators
in that sieve gives a denominator at least $\sum_{r\in T}1/(r-1)$.
The set of possible integers is the whole block in this estimate.
Neither count requires restricting the sample to a chosen residue
before sieving.

## Quantitative estimates

In [Rates](Package/Rates.lean), `factorRate` is
$f(x)=(\log\log x/\log x)^{3/16}$. The upper bounds in `RateOdd`
and `RatePrime` use the same samples as the qualitative statements.
The auxiliary `RateMass` estimate is proved for each threshold and
each residue in `rateMass`. No additional prime distribution
hypothesis is needed.

The [paper calculation](quantitative.md) adds at least six classes.
Lean subtracts at most two classes from the eligible sum for
$1\bmod8$. To bound a removed class it compares its count with the
count for $1\bmod64$ by `Young.Analytic.bvSingle`, then uses discrete
partial summation. The error $O(n/\log^2n)$ in the count gives a
bounded error in the sum of $1/(r-1)$ because the weight drops by
$1/(n(n-1))$ and, for $n>2$,
$$
 \frac{1}{n\log^2n}\le
 \frac{1}{\log(n-1)}-\frac{1}{\log n}.
$$
For odd integers Lean uses the arithmetic large sieve argument
of [quantitative.md](quantitative.md) at level
$\lfloor X^{1/10}\rfloor^5$. For primes the frozen upper sieve
is uniform in the exponent $j$. Lean keeps $2^j\le\sqrt{x}$, then
sums blocks above $x^{1/4}$. There $f(X)/\log X$ is at most
$16 f(x)/\log x$ for $X\le x$ and sufficiently large $x$.

## Young's input

The only analytic hypothesis of `young_almost_odd_tiled` is
`YoungDivisorEstimate`. It quantifies over every schedule having
dyadic packet order $B(X)\ge8$ at all positive lengths through $4X$
for every natural $X$, with $\log B(X)=O(11^{\log^* X})$. For each
such schedule it requires the exponent form
$\mu(X)=(\log\log X)^{1-\epsilon(X)}$, where $\epsilon(X)\to0$,
and $O(X/\mu(X))$ odd integers in $[X,2X]$ with no successful divisor
in the test of Young 2612.10047, Section 8. Both estimates hold for
all sufficiently large natural $X$. Their constants, thresholds and
error sequence may depend on the schedule.

Young 2612.10047, Section 11, gives a sharper mass formula implying
the exponent form. The Lean premise keeps only the exponent form
and the failure bound stated at the start of Section 9. In Sections 8 to 11
the packet order enters the divisor count only through the common
dyadic modulus and its size bound from Section 2.1. [The schedule check](integers.md#dependence-on-the-packet-order)
and the proof of the analytic input are on paper. Lean chooses the
enlarged packet order and proves the width, gap, high valuation tail,
density and matrix deductions without (G).

## Reading the statements

`AlmostOdd` counts odd integers in $[1,x]$ for natural $x$.
`AlmostPrime` counts odd primes in the same interval for real $x$.
The bounds are relative to $x$ and $x/\log x$, respectively. In
`signedOrders` the equality $P=2^jm+1$ and oddness of $m$ determine
$j$ and $m$. In particular $j\ge2$ is the class $P\equiv1\pmod4$.

`Tiled q` indexes each axis by $q$ pairs, so its real order is $2q$.
The real blocks of `Cells q` have the form
$\left(\begin{smallmatrix}a&b\\-b&a\end{smallmatrix}\right)$.
They have determinant $+2$. The proof of `determinantTransfer`
reverses each output column pair to put the cells of determinant
$-2$ into this convention. See [transfers.md](transfers.md).

The [notes for the writer](draft-notes.md) concern the earlier draft.
They include the stronger tiled conclusion of the old lift on paper.
The new package obtains that tiling from a quaternary matrix.
