# Quaternary Hadamard orders $4m$ for almost all odd $m$

[Paper](main.pdf) | [pdfLaTeX source](main.tex) | [Lean proofs](../package/) | [Signed construction](../signed-lemma/)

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
and audits at the cited revisions. Build the PDF by running
`pdflatex main.tex` twice in this directory.
