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

## Lean

Use Lean `v4.38.0-rc2` and Mathlib `3b556f8`. The Lake manifest pins
[Kline's library](https://github.com/jeff-kline/partial-hadamard-two-thirds/tree/42d729495962e2d005167b3faf8e6cb9a8712eeb/lean).
The project also imports [Young.Widths](../../submitted-lean/hadamard-orders-after-young-v2/after-young/Young/Widths.lean)
from this repository. From this directory run

```sh
. ../../tools/lean-env.sh
lake exe cache get
lake build Completions
lake env lean -j2 Audit.lean
```

[Audit.lean](Audit.lean) prints the definitions, statements and axioms.
The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.
The paper's appendix maps the numbered results to the declarations.
The key distinction is between the finite statements and the supply
of inputs.

* [Truncation](Completions/Truncation.lean) and
  [Profile](Completions/Profile.lean) prove the identity and the
  row bounds from the Hadamard block equations.
  [Kolpakov](Completions/Kolpakov.lean) proves `unrestricted` from the
  logarithmic consequence of Corollary 2, stated as `Kolpakov`.
* [Rows](Completions/Rows.lean), [Patterns](Completions/Patterns.lean),
  [Energy](Completions/Energy.lean) and [Bounds](Completions/Bounds.lean)
  give the finite calculations. [Completion](Completions/Completion.lean)
  constructs the sign rows in `complete` and proves `lower` for any
  separated rows. The prescribed array is the first part of `stack`.
* [Orders](Completions/Orders.lean) proves `kline_completion` and
  `any_tails` for each supplied set of parameters and tensor factor.
  The theorem `all_orders` assumes `Kline`, the alternative of a full
  Hadamard order or parameters with the required auxiliary orders.
  The prime estimates and production of those inputs are on paper.
* [TailBounds](Completions/TailBounds.lean) checks the projection and
  surplus calculations and the parity estimates described in
  [TAILS.md](TAILS.md). The geometric identification of the Gram blocks
  and the further deductions about unrestricted rows there are on paper.

The separate [pattern](PatternAudit.lean) and [tail](TailAudit.lean)
audits are optional. The combined audit includes their results.
