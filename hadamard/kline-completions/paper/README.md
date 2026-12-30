# Gram error of truncations and sign completions

[Paper](main.pdf) | [pdfLaTeX source](main.tex) | [Lean proofs](../) | [Axiom audit](../Audit.lean)

Truncation distributes the Gram error nearly evenly over the retained
rows. In a sign completion of Kline's maximal arrays, the old rows
stay orthogonal. The note gives a completion and shows why changing
the tails alone cannot improve its exponent.

Deleting $r$ rows and columns from a Hadamard matrix of order $n+r$
leaves error $nr(n-r)+E(C)$, where $C$ is the deleted corner.
Kolpakov (Hexagon 2612.00445v3, Corollary 2) therefore gives
$n^{2+o(1)}$ as an upper bound at every large order. For Kline's
two-block arrays (Hexagon 2612.07897v1, Sections 3 to 5) the note
obtains $n^{7/3+o(1)}$ while preserving the given rows.
The matching lower bound assumes each added core uses a single
direction and that the Walsh tensor follows completion.

## Draft for contributor review

Run `pdflatex main.tex` twice in this directory to build the PDF.
The [project README](../README.md) gives the Lean commands and states
which inputs from the literature remain hypotheses.
