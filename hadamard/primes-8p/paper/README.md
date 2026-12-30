# Quaternary Hadamard orders $4m$ for odd $m$ and real Hadamard orders $8P$ for primes

[Paper](main.pdf) | [pdfLaTeX source](main.tex) | [Lean proofs](../package/) | [Signed construction](../signed-lemma/)

A signed symmetry in Young's construction gives fourth-root Hadamard
matrices of order $4m$ and tiled real matrices of order $8m$. Using
Young's divisor estimate (Hexagon 2612.10047v1, Sections 9 and 11), the
paper obtains both matrices for all but $o(x)$ odd $m\le x$ with
$m>1$ and $m-1$ outside the forms $4^h(8t+1)$ for $h\ge1$, $t\ge0$.
These admissible integers have relative density $11/12$ among odds.
The paper uses Young's unconditional estimate. Lean takes its
exponent form as the premise YoungDivisorEstimate.

Under dyadic Dirichlet nonvanishing, the matrices exist for almost
all odd $m$, and also at the odd part $m$ of $P-1$ for almost all
primes $P$. The resulting prime table gives real order $32P$ for
almost all primes, order $8P$ for almost all primes
$P\equiv1\pmod4$, and order $4P$ for almost all primes
$P\equiv1\pmod8$. The two exceptional counts are
$O(xf(x))$ and $O((x/\log x)f(x))$, with
$f(x)=(\log\log x/\log x)^{3/16}$.

Appendix A maps the numbered statements to their Lean declarations
and audits at commit ac78e390c7c2e45bfda0fa94bb4d613d35b9fe67.
Build the PDF by running `pdflatex main.tex` twice in this directory.
