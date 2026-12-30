# Lean coverage

The proofs in this package distinguish a count of successful divisors
from the conversion of a success to a matrix. The count uses the
dyadic nonvanishing statement (G). The signed fill and the
three-square theorem have no analytic hypothesis.

## Checked declarations

The new namespace is `Young.SignedOrders`. The audit files below
are in [Package](Package). The integration checks so far allow only
`propext`, `Classical.choice` and `Quot.sound`.

| File and statement | Scope | Audit |
| --- | --- | --- |
| [Hits](Package/Hits.lean), [Targets](Package/Targets.lean) | Definitions of the cofactor test, both samples and the prime table. The imported results include the signed fill, Traverso Gianini's three-square theorem and the prime estimates from Farrell 2612.11821, Sections 4 to 9. | [InputsAudit](Package/InputsAudit.lean) |
| [Count](Package/Count.lean), `count` | Under (G), for each fixed threshold, successful divisors for almost every odd integer and for the odd parts of almost all odd prime predecessors. | [CountAudit](Package/CountAudit.lean) |
| [Gap](Package/Gap.lean), `threeSquares_of_safe`, `eventually_quaternary_of_pass`, `of_hit` | The congruence gives a three-square gap. Above one threshold every odd integer with a hit gives $Q(4m)$. | [GapAudit](Package/GapAudit.lean) |
| [Cells](Package/Transfers/Cells.lean), `cellsOfQuaternary`, `tiledOfQuaternary`, `realOfTiled` | $Q(q)$ gives a real matrix in rotation cells and $T(2q)$, which gives $H(2q)$. | [TransfersAudit](Package/TransfersAudit.lean) |
| [Young](Package/Young.lean), `young_almost_odd`, `young_almost_odd_tiled`, `young_admissible_density` | The divisor estimate gives $Q(4m)$ and $T(8m)$ outside $o(x)$ exceptions in the admissible set. The relative density $11/12$ is proved without an assumption. | [YoungAudit](Package/YoungAudit.lean) |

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

## Young's input

The deduction in [integers.md](integers.md) assumes
`YoungDivisorEstimate`. This is the divisor conclusion of Young
2612.10047, Section 9 opening paragraph and Section 11. For each
common packet schedule with the growth bound of Section 2.1 it
includes the size of the reciprocal sum and the bound on failures
of the original Section 8 test. The proof of that estimate is on
paper. The Lean proof chooses the enlarged packet order and proves
the width, gap, high valuation tail, density and matrix deductions.
It uses no (G) in this argument.

## Outstanding verification

The joint assembly and the determinant and scaled transfers are
still being integrated. [The transfer calculation](transfers.md)
gives the paper proof. The [notes for the writer](draft-notes.md)
concern the earlier draft.
