# Minimum trades in Hadamard matrices

[Paper](main.pdf) · [pdfLaTeX source](main.tex) · [Lean proofs](../../../submitted-lean/minimum-trades/) · [Hexagon 2612.11583](https://hexagonmath.org/2612.11583v1)

When the order $n$ is four modulo eight, the smallest change taking
one real Hadamard matrix of order $n$ to another changes exactly $n$
entries. The paper lists every change of that size: negating a
rank-one rectangle of area $n$, exchanging two rows or two columns
with signs, or negating the diagonal of a matrix that is skew after
a signed permutation. At these orders the binary span
of the rectangular trades misses every three-cycle of rows, which
answers Question 3 of O Cathain and Wanless in the negative. At order
20 every rectangular trade keeps the matrix in its equivalence class.

The paper also tests whether one rectangle reversal can repair a
sign matrix, and finds the rectangle when both side lengths are odd.
Five pairwise nonorthogonal rows rule out repair by two reversals,
and an example of order eight needs exactly three. It classifies the smallest erasure sets with three
completions and improves the lower bound for five. For complex
weighing matrices it proves the weight bound on distance and
describes the pairs attaining it. Every numbered result is proved in
Lean.

## Submitted version

Submitted to Hexagon on 29 December 2026 by Patrick Farrell under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The
[source](main.tex) is the exact file deposited. The [PDF](main.pdf)
was compiled locally by running `pdflatex main.tex` twice.

The [standalone Lean project at the cited commit](https://github.com/paf0186/math/tree/eeed27deb12e57cad0e1b1f34b55248b2541fc3b/submitted-lean/minimum-trades)
contains the proofs, build instructions and axiom audit. Its audit
prints 221 declarations: four use only `propext`, and the rest use
`propext`, `Classical.choice` and `Quot.sound`. This snapshot stays
fixed.
