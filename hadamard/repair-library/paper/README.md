# Identifying Hadamard matrices from partial and damaged data

[Paper](main.pdf) | [pdfLaTeX source](main.tex) | [Lean proofs](https://github.com/paf0186/math/tree/f5d9634084ce767976500efdcf063629171c38c8/hadamard/repair-library) | [Lean inventory](../LEAN-STATUS.md) | [Hexagon 2612.12646](https://hexagonmath.org/2612.12646v1)

At powers of two, one fixed observation mask can hide
$\Theta(n^2/\log^2 n)$ cells while distinguishing every labelled real
Hadamard matrix of order $n$. Masks of this size can retain almost the
full minimum distance. The upper bound changes with the factors of
the order. At Hadamard orders congruent to four modulo eight, masks
that have to meet only minimum trades can hide a fraction tending
to $1/\sqrt2$.

All Hadamard matrices within a fixed linear Hamming radius of a sign
square can be listed in quasipolynomial time. Fresh observations with
retention probability $p$ and conditional flip probability
$(1-\rho)/2$ distinguish the target at the scale
$np\rho^2\asymp \log^2 n$ in the worst case with genuine noise.
Sparse row product expansions also permit polynomial recovery from
independent noisy observations without a damaged copy.

After $O(n^{1/4})$ random row and column deletions on each axis, the
completion classes usually correspond to independent sets of a graph
on lost closed quadruples. For Walsh matrices the limiting graph has
independent Poisson side sizes and conditional edge probability $3/8$.
The paper gives the classification relative to the original square.
Polynomial listing from the surviving rectangle is open.

The appendix identifies the formal statements and the paper proofs of
algorithmic bit complexity and the remaining limits. Rebuild the PDF by
running `pdflatex main.tex` twice from this directory.

## Submitted version

Submitted to Hexagon on 30 December 2026 by Patrick Farrell under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) as
[2612.12646v1](https://hexagonmath.org/2612.12646v1). The [source](main.tex) is
the exact file deposited, from commit 5027b8a. The [PDF](main.pdf) was
compiled locally by running `pdflatex main.tex` twice.

The Lean proofs are at commit f5d9634 of this repository, in `hadamard/repair-library`. The [Lean at that commit](https://github.com/paf0186/math/tree/f5d9634084ce767976500efdcf063629171c38c8/hadamard/repair-library) stays fixed; later work
in this repository does not change it.
