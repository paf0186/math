# Hadamard orders $4P$ for almost all primes $P\equiv1\pmod8$ via Young's construction

[Paper](main.pdf) · [pdfLaTeX source](main.tex) · [Lean proofs](../../../submitted-lean/prime-orders/) · [Hexagon 2612.11821](https://hexagonmath.org/2612.11821v1)

Write $P-1=2^jm$ with $m$ odd. For almost all odd primes $P$ there
is a real Hadamard matrix of order $8m$. So there are Hadamard
matrices of order $64P$ for almost all primes, $16P$ for almost all
primes congruent to one modulo four, and $4P$ for almost all primes
congruent to one modulo eight. The paper applies Young's construction
to the odd part of $P-1$. A mean square estimate for primes in short
intervals bounds the number of cofactors where the construction
fails. That estimate uses the Riemann hypothesis for Dirichlet
$L$-functions only at power-of-two moduli, taken from Alp&ouml;ge's proof
and its Lean development.

The paper also counts, up to constant factors, the primes missed by
the stated divisor test, and gives a second sufficient condition
that does not use the Riemann hypothesis. All five numbered results
are proved in Lean.

## Submitted version

Submitted to Hexagon on 29 December 2026 by Patrick Farrell under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The
[source](main.tex) is the exact file deposited. The [PDF](main.pdf)
was compiled locally by running `pdflatex main.tex` twice.

The [standalone Lean project at the cited commit](https://github.com/paf0186/math/tree/65fe0153924fe938e47c79dcf58db51ceca0dbca/submitted-lean/prime-orders)
contains the proofs, build instructions and axiom audit. Its audit
prints 26 axiom lists, each exactly `propext`, `Classical.choice` and
`Quot.sound`. This snapshot stays fixed.
