# Hadamard orders 8P for almost all primes P congruent to 29 modulo 32

[Draft for contributor review](main.pdf) | [pdfLaTeX source](main.tex) | [Lean proofs](../) | [Audit](../Audit.lean)

For almost all primes $P$ in this class the draft constructs a
Hadamard matrix of order $2(P-1)$ with fixed row and column pairs
meeting in Hadamard blocks. Kline's theorem (Zenodo 24597897 v0.1.0,
Theorem 1) gives order $8P$. This halves the multiplier in Farrell,
Hexagon 2612.11821v1, Theorem 1, for this class. The proof uses
Dirichlet nonvanishing for all moduli as stated in (D).

Appendix A lists the Lean results. The interval bound from (D) and
the counting argument are proved on paper. The formal density theorem
also takes the width bound from Farrell, Hexagon 2612.10590v1,
Lemma 2, as an explicit input.

Build the PDF by running `pdflatex main.tex` twice in this directory.
