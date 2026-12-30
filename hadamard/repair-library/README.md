# Repair and recovery library

Techniques for repairing a sign matrix to a real Hadamard matrix and for
recovering a Hadamard matrix from partial or corrupted information. Each
entry has its own README, Lean project and audit file. None is deposited.
The [identification inventory](LEAN-STATUS.md) lists the formal
claims, the audit declarations and the remaining inputs for masks,
listing, row products and whole lines. The earlier statement checks
predate the extensions in that inventory.

| Entry | Question | Main result |
|---|---|---|
| [masks](masks/README.md) | How many entries can a fixed mask hide and still distinguish every labelled Hadamard matrix of order n? | At least $n^2/(4608(\log n)^2)$ for all $n\ge2$, with matching order at powers of two. A fixed mask can also retain nearly the full minimum distance |
| [list-repair](list-repair/README.md) | Can one list every Hadamard matrix within $Cn$ entries of a sign matrix? | A nested completion search gives quasipolynomial listing. Fresh observations distinguish the candidates without a row product assumption |
| [tensor-repair](tensor-repair/README.md) | Does repairing many copies at once, after tensoring, cost less per copy? | Yes: for the all-ones square of order 8 the cost per copy falls from 22 to 64/3, the value of a linear program, attained by a design of order 96. In Lean |
| [row-products](row-products/README.md) | Can a Hadamard matrix be recovered from sparse, noisy observations when products of rows have sparse expansions? | Lean proves simultaneous recovery under the stated independent observation model |
| [whole-lines](whole-lines/README.md) | After losing random whole rows and columns, which completions remain? | At the fourth-root scale the classes correspond with high probability to independent sets of the graph on lost closed quadruples |

The near-miss work in [../near-miss](../near-miss/README.md) and the
Gram error of explicit constructions in
[../kline-completions](../kline-completions/README.md) are closely related.
