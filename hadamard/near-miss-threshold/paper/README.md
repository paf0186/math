# Sign matrices with Gram error below $16n$ are within two entries of a Hadamard matrix

[Paper](main.pdf) | [pdfLaTeX source](main.tex) | [Lean proofs](../../../submitted-lean/near-miss-threshold/) | [Hexagon 2612.11970](https://hexagonmath.org/2612.11970v1)

Let $n\ge12$ be a multiple of four. If a sign matrix $X$ of order $n$
has Gram error $0<\|XX^T-nI\|_F^2<16n$, then the error is $8(n-1)$ or
$16(n-2)$, a unique Hadamard matrix lies one or two entries from $X$,
and every sequence of single-entry changes that lowers the error
reaches it. So a Hadamard matrix of order $n$ exists exactly when
some sign matrix has error strictly between $0$ and $16n$. This
extends Henriksson's bound $16(n-2)$, and the statement fails at
order 8.

A skew Hadamard matrix of order $q$ gives a sign matrix of order
$n=4q$ with error exactly $16n$ that differs from every Hadamard
matrix in at least $n$ entries and that no rectangle reversal
improves. So $16n$ is the threshold at these orders, which include
every power of two from 16. The note also proves
$8d(n-d)\le E\le8d(n+d-2)$ for the distance $d$ to a Hadamard matrix,
and shows that Mark's repair of his tensor traps changes the fewest
possible entries. Every numbered result is proved in Lean. The
results give no Hadamard matrix at an order where none is known.

## Submitted version

Submitted to Hexagon on 29 December 2026 by Patrick Farrell under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The
[source](main.tex) is the exact file deposited. The [PDF](main.pdf)
was compiled locally by running `pdflatex main.tex` twice.

The [standalone Lean project at the cited commit](https://github.com/paf0186/math/tree/b2a4a7fba6166440d81215a1f6e7c37fc1a3e674/submitted-lean/near-miss-threshold)
contains the proofs, build instructions and axiom audit. Its audit
prints 40 axiom lists, each exactly `propext`, `Classical.choice` and
`Quot.sound`. This snapshot stays fixed.
