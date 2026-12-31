# Quaternary Hadamard orders $4m$ for almost all odd $m$

[Version 2](v2/main.pdf) ([source](v2/main.tex)) | [Version 1](v1/main.pdf) ([source](v1/main.tex)) | [Lean proofs](../package/) | [Signed construction](../signed-lemma/) | [Hexagon 2612.12647](https://hexagonmath.org/2612.12647v2)

A signed symmetry in Young's construction gives fourth-root Hadamard
matrices of order $4m$ and tiled real matrices of order $8m$ for
almost all odd $m$. Both exist also at the odd part $m$ of $P-1$ for
almost all primes $P$. The prime table gives real order $32P$ for
almost all primes, order $8P$ for almost all primes
$P\equiv1\pmod4$, and order $4P$ for almost all primes
$P\equiv1\pmod8$. The two exceptional counts are
$O(xf(x))$ and $O((x/\log x)f(x))$, with
$f(x)=(\log\log x/\log x)^{3/16}$. These results use the
power-of-two case of Alpoge's theorem on Dirichlet $L$-functions.

A second proof uses Young's divisor estimate (Hexagon 2612.10047v1,
Sections 9 and 11) without using Dirichlet GRH. It gives both matrices
for all but $o(x)$ odd $m\le x$ with $m>1$ and with $m-1$ outside the
forms $4^h(8t+1)$ for $h\ge1$, $t\ge0$. These admissible integers
have relative density $11/12$ among odds.

Appendix A maps the numbered statements to their Lean declarations
and audits at the cited revisions. Build a version's PDF by running
`pdflatex main.tex` twice in its folder.

## Changes in version 2

Version 2 adds a note after the abstract: a closely related result,
by a different method, was posted independently the same day as
version 1 ([Hadamard Lab preprint](https://github.com/hadamard-matrix-notes/hadamard/blob/569a714050d8bc02ae95cb0a46d81c3202256f4a/research/BH4m.pdf)).
The sentence claiming that Theorem 1 is the first result giving $Q(4m)$
for almost all odd $m$ is reworded to refer to it. The mathematics is
unchanged.

## Submitted version

Submitted to Hexagon on 30 December 2026 by Patrick Farrell under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) as
[2612.12647v1](https://hexagonmath.org/2612.12647v1). The [source](v1/main.tex) is
the exact file deposited, from commit 21ce4ae. The [PDF](v1/main.pdf) was
compiled locally by running `pdflatex main.tex` twice.

The Lean proofs are at commit da4a5a6 of this repository, in `hadamard/primes-8p/package` and `hadamard/primes-8p/signed-lemma`. `Package/Closed.lean` states the main theorems with the GRH theorem applied. The [Lean at that commit](https://github.com/paf0186/math/tree/da4a5a65c2271205ebeb6f59d888e97b6b073339/hadamard/primes-8p) stays fixed; later work
in this repository does not change it.

Version 2 was submitted on 31 December 2026 as
[2612.12647v2](https://hexagonmath.org/2612.12647v2), from
[v2/main.tex](v2/main.tex) at commit 9b9f588.
