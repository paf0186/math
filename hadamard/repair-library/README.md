# Repair and recovery library

Techniques for repairing a sign matrix to a real Hadamard matrix and for
recovering a Hadamard matrix from partial or corrupted information. Each
entry has its own README, Lean project and audit file. None is deposited.
For each, an independent agent compared the Lean statements with the
README's claims and found them to match; the parts each README marks as
on paper have not been reviewed.

| Entry | Question | Main result |
|---|---|---|
| [masks](masks/README.md) | How many entries can a fixed mask hide and still distinguish every labelled Hadamard matrix of order n? | Of order $n^2/(\log n)^2$: at least $n^2/(4608(\log n)^2)$ for every $n\ge2$, and at most a constant times that at powers of two. Fully in Lean, with a paper draft |
| [list-repair](list-repair/README.md) | Can one list every Hadamard matrix within $Cn$ entries of a sign matrix? | A quasipolynomial algorithm, on paper, with its finite estimates and the reduction to masks in Lean |
| [tensor-repair](tensor-repair/README.md) | Does repairing many copies at once, after tensoring, cost less per copy? | Yes: for the all-ones square of order 8 the cost per copy falls from 22 to 64/3, the value of a linear program, attained by a design of order 96. In Lean |
| [row-products](row-products/README.md) | Can a Hadamard matrix be recovered from sparse, noisy observations when products of rows have sparse expansions? | A decoder at the proposed rate; the probability argument is on paper, the finite estimates in Lean |
| [whole-lines](whole-lines/README.md) | After losing random whole rows and columns, when is the completion unique? | The critical law, governed by closed quadruples, on paper, with its finite lemmas in Lean |

The near-miss work in [../near-miss](../near-miss/README.md) and the
Gram error of explicit constructions in
[../kline-completions](../kline-completions/README.md) are closely related.
