# Gram error of truncations and sign completions

[Draft](paper/main.pdf) | [Source](paper/main.tex) | [Lean audit](Audit.lean) | [Tail calculations](TAILS.md)

Truncation gives the smaller error if no rows are prescribed.
Keeping Kline's rows changes the problem because the new rows must
have small inner products with a fixed array.

For a square sign matrix of order $n$, write $E$ for the sum of
squared inner products over ordered pairs of distinct rows. The two
constructions put this error in different places.

* Delete $r$ rows and $r$ columns from a Hadamard matrix of order $n+r$.
  If $C$ is the deleted corner, the error is $nr(n-r)+E(C)$.
  Each retained row contributes between $nr-r^3$ and $nr$.
  Kolpakov (Hexagon 2612.00445v3, Corollary 2) gives
  $E \le n^2(\log n)^\varepsilon$ at every sufficiently large order
  for each fixed $\varepsilon>0$.
* Keep Kline's two-block rows (Hexagon 2612.07897v1, Sections 3 to 5)
  with first-prime parameter $\varepsilon/2$. Write
  $F=n^{7/3}(\log n)^\varepsilon$. The completion in the note satisfies
  $F/7680 \le E \le 11F/4$. Each new core uses the same one of Kline's
  two directions in all its blocks. For these cores the old rows
  against the new rows already force the lower bound for every choice
  of tails. Some pairs of new rows have identical cores. Parseval
  bounds the sum of squares even when one such pair has a large dot
  product.

Both assertions for Kline's arrays refer to completing the base
array before taking a Walsh tensor. For large powers of two dividing
the order, Kline's Section 7.1 supplies a full Hadamard order.
The note makes no claim about completing the modified arrays of that
section. The best completion allowing arbitrary new cores is open here.
[Further calculations](TAILS.md) give a second obstruction for mixed
directions when the first cores form a basis and the surplus is large.

The [Lean inventory](../near-miss/levels/LEAN-STATUS.md) lists the audited statements,
checked computations and remaining external inputs.

## Lean

Use Lean `v4.38.0-rc2` and Mathlib `3b556f8`. The Lake manifest pins
[Kline's library](https://github.com/jeff-kline/partial-hadamard-two-thirds/tree/42d729495962e2d005167b3faf8e6cb9a8712eeb/lean).
The project imports the pinned [after-Young port](../../submitted-lean/hadamard-orders-after-young-v2/after-young)
from this repository. From this directory run

```sh
. ../../tools/lean-env.sh
lake exe cache get
lake build Completions
lake env lean -j2 Audit.lean
```

[Audit.lean](Audit.lean) prints the definitions, statements and axioms.
The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.
The paper's appendix maps the numbered results to the original declarations.

* [Truncation](Completions/Truncation.lean) and
  [Profile](Completions/Profile.lean) prove the identity and the
  row bounds from the Hadamard block equations.
  [Kolpakov](Completions/Kolpakov.lean) proves `unrestricted` from the
  logarithmic consequence of Corollary 2, stated as `Kolpakov`.
  [GapSource](Completions/GapSource.lean) proves `Kolpakov`
  unconditionally. It imports `Young.threeLogSmooth` for the smooth
  summands, and the packet and logarithm arguments of the after-Young
  port for Kolpakov 2612.00445v3, Corollary 2.
* [Rows](Completions/Rows.lean), [Patterns](Completions/Patterns.lean),
  [Energy](Completions/Energy.lean) and [Bounds](Completions/Bounds.lean)
  give the finite calculations. [Completion](Completions/Completion.lean)
  constructs the sign rows in `complete` and proves `lower` for any
  separated rows. The prescribed array is the first part of `stack`.
* [Orders](Completions/Orders.lean) proves `kline_completion` and
  `any_tails` for each supplied set of parameters and tensor factor.
  The theorem `all_orders` assumes `Kline`, the alternative of a full
  Hadamard order or parameters with the required auxiliary orders.
  [KlineSource](Completions/KlineSource.lean) defines
  `KlineSmallBranch` as a supply of abstract `KlineWidths` data.
  Given a common packet width, it asks for one successful first
  prime in each range for all sufficiently large orders in the small
  power of two case. The data include the second prime congruence
  modulo 16K, the spacing bound 4tK <= Delta/8 and a `KlineArray`
  for every second width in the specified coset modulo 4tK within
  the window. The hypothesis omits the abundance of successful primes,
  the choices and bounds for the multiplicities, and the explicit
  construction from Paley and Walsh matrices and signed shifts.
  Showing on paper that Kline (Hexagon 2612.07897v1, Sections 3 to 5)
  supplies these data also uses the block identities in Hexagon
  2612.07927v1, Section 2. The residue equations in
  `KlineResidues` imply both p = 3 modulo four and divisibility of
  the second width by g. The first width bound follows from the
  prime interval and spacing. The same file derives the common packet
  width and the large power of two branch.
  [KlineParameters](Completions/KlineParameters.lean) derives
  `Parameters` for each supplied array, including both auxiliary
  orders, and proves `Kline` from `KlineSmallBranch`. It uses Kline's
  published Lean proofs of the finite maximality criterion and the
  Bulutoglu and Kaziska tensor lemma. The combined conclusions are
  `unrestricted_proved` with no construction hypothesis and
  `all_orders_from_source` with only `KlineSmallBranch`. The latter
  gives the upper bound for some square at each sufficiently large
  multiple of four. The two-sided result for each supplied array is
  `kline_completion`.
* [CompletionDetails](Completions/CompletionDetails.lean) gives the
  separate row cost, the old-row multiplicities and the exact tail
  corner contribution. [RandomCompletion](Completions/RandomCompletion.lean)
  computes the finite expectation for independent uniform new rows.
  [TruncationProfile](Completions/TruncationProfile.lean) proves the
  uniform relative row and column cost and the partner count.
* [PermutedPatterns](Completions/PermutedPatterns.lean) gives the exact
  repeated-pair counts and contributions. It proves the Parseval sum,
  the all-ones example and the upper bound for every permutation and
  every selection of distinct surplus patterns.
* [TailBounds](Completions/TailBounds.lean) checks the projection and
  surplus calculations and the parity estimates in [TAILS.md](TAILS.md).
  [TailSpecialization](Completions/TailSpecialization.lean) proves the
  mode target norm, the two width limits and the surplus scale.
  [MixedGeometry](Completions/MixedGeometry.lean) identifies the actual
  principal core block and proves the lower bound for every choice of
  tails with the prescribed first bank and a large surplus.

The separate [pattern](PatternAudit.lean) and [tail](TailAudit.lean)
audits are optional. The combined audit includes their results.
