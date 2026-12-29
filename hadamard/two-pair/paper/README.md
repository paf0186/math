# Two pairs of reversal masks for Hadamard matrices of orders 20m and 28m

[Six-page paper](main.pdf) · [pdfLaTeX source](main.tex) · [Lean statements](../../../submitted-lean/two-pair-masks/TwoPair.lean) · [Schumer, version 2](https://hexagonmath.org/2612.04079v2)

Take four complementary sign functions on a finite abelian group of order $m$. For one reflection $x\mapsto h-x$, write $r_i(x)=f_i(x)f_i(h-x)$. If $r_0=r_1$ and $r_2=r_3$, then both Hadamard orders $20m$ and $28m$ exist. These conditions are also necessary for each of the two **fixed** block constructions in the note. The theorem leaves existence of suitable inputs at a given length open.

The key observation comes from the even and odd labels of Schumer's coupled arrays in §9. Each incidence graph has two connected components. Within each component, one mask determines where to use the even parts and where to use the odd parts. The length-11 example satisfies the resulting condition even though no triple can share a mask after independent translations. Schumer's separate $3+1$ question for arrays of orders 40 and 56 remains open here.

The length-19 result separates existence within a specified multiplier class. The Golay examples at lengths $2^k+1$, $k\geq 1$, work with two pairs but have no common mask at any shared reflection. The border theorem gives orders $20(m+1)$ and $28(m+1)$ when the off-peak sum is $-4$.

## Submitted version

Submitted to Hexagon on 19 December 2026 by Patrick Farrell under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [source](main.tex) is the exact file deposited. The [PDF](main.pdf) was compiled locally by running `pdflatex main.tex` twice. The source includes attribution for Austin Schumer’s tables and a statement describing the use of AI.

The [standalone Lean project at the cited commit](https://github.com/paf0186/math/tree/9088efd8199fadb8e7b5b52d16ea3eda0fd1917b/submitted-lean/two-pair-masks) contains the formal proofs, build instructions, axiom audit, and independent Python checks of the arrays and examples. This snapshot stays fixed. Later research uses the separate development project in [hadamard/two-pair](../).
