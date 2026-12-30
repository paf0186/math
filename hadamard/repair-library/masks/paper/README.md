# Fixed observation masks for Hadamard matrices

[Draft](main.pdf) | [pdfLaTeX source](main.tex) | [Proof project](../)

A single set of observed positions must distinguish every labelled
Hadamard matrix. At powers of two one can omit a number of cells of
order $n^2/(\log n)^2$. Even if only pairs at minimum distance need
to be separated, one cannot omit more than a constant times this
many. The construction of a safe mask works at every Hadamard order.

The proof counts differences using two sparse bases. For the opposite
bound it finds disjoint rectangles among the omissions and realizes
them as a minimum trade. All numbered results are checked in Lean. The
[main audit](../Audit.lean) lists their statements and axioms.

Run `pdflatex main.tex` twice to rebuild the draft.
