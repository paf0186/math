# Sign matrices near Hadamard matrices: levels, stalls and repair

[Paper](main.pdf) | [pdfLaTeX source](main.tex) | [Lean proofs and audit inventory](../../near-miss/levels/LEAN-STATUS.md) | [Predecessor, Hexagon 2612.11970](https://hexagonmath.org/2612.11970v1) | [Hexagon 2612.12644](https://hexagonmath.org/2612.12644v1)

At Gram error $16n$, a sign square of order $n \ge 12$ divisible by
four has either a unique Hadamard target two entries away or signed
matching defects on both axes. The matchings force every repair to
change at least $n$ entries. If a repair in $n$ edits exists, the
smallest peak along a path of single entry changes is $2n^2+32$.
The paper gives a three-edit test above the threshold and classifies
repairs from a cut of four rows at the upper endpoint $32(n-4)$.

The first matching sign square, among multiples of four from eight,
for which no choice of one row per pair completes has order 32.
Tensoring with the same choice in every block row multiplies the
number of addable rows by the factor order. Without prescribed rows,
joint tensor repair can save edits. An order-twelve factor lowers
the normalized cost for the all-ones square of order eight from
$22$ to $64/3$.

The paper also bounds the Gram error of Hadamard truncations and of
separated completions of supplied two-block arrays. The appendix
specifies the supply hypothesis for the all-order Kline conclusion.
It maps the numbered results to declarations and audits at
[commit 4639c1c](https://github.com/paf0186/math/tree/4639c1c1ab370a61d6800783bf4d81f86a7eaec1).
The external small-order census is described with its own scope.
The PDF is built by running pdflatex main.tex twice in this directory.

## Submitted version

Submitted to Hexagon on 30 December 2026 by Patrick Farrell under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) as
[2612.12644v1](https://hexagonmath.org/2612.12644v1). The [source](main.tex) is
the exact file deposited, from commit a38c921. The [PDF](main.pdf) was
compiled locally by running `pdflatex main.tex` twice.

The Lean proofs are at commit 4639c1c of this repository, in `hadamard/near-miss/levels`, `hadamard/repair-library/tensor-repair` and `hadamard/kline-completions`. The [Lean at that commit](https://github.com/paf0186/math/tree/4639c1c1ab370a61d6800783bf4d81f86a7eaec1/hadamard) stays fixed; later work
in this repository does not change it.
