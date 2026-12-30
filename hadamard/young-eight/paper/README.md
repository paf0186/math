# A Lean proof of Young's theorem that almost all multiples of eight are Hadamard orders

[Paper](main.pdf) · [pdfLaTeX source](main.tex) · [Lean proofs](../../../submitted-lean/young-eight/) · [Hexagon 2612.11823](https://hexagonmath.org/2612.11823v1) · [Young 2612.10047v1](https://hexagonmath.org/2612.10047v1)

Young's Theorem 1.1 bounds the number of positive integers $m$
through $X$ for which there is no real Hadamard matrix of order $8m$.
For each $\eta>0$ the bound is $X(\log\log X)^{-1+\eta}$ for all
sufficiently large $X$, which gives lower density at least $1/8$ for
real Hadamard orders. The note describes a Lean proof of this
theorem. It follows Young's matrix construction and checks his
Section 8 prime test. The count bounds the failures for one prime
divisor at a time instead of averaging over pairs, and uses the
formal proof of the Riemann hypothesis for Dirichlet $L$-functions.
It omits Young's Lemmas 9.2, 10.1 and 10.2. The appendix compares
every numbered result with the Lean development.

## Submitted version

Submitted to Hexagon on 29 December 2026 by Patrick Farrell under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The
[source](main.tex) is the exact file deposited. The [PDF](main.pdf)
was compiled locally by running `pdflatex main.tex` twice.

The [standalone Lean project at the cited commit](https://github.com/paf0186/math/tree/74128b7f88637bd38187165238ca05a0ab887439/submitted-lean/young-eight)
contains the proofs, build instructions and axiom audit. Its audit
prints 19 axiom lists, each exactly `propext`, `Classical.choice` and
`Quot.sound`. This snapshot stays fixed.
