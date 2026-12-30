# Balanced counts, row pairs and orientation signs

Equal counts for complementary patterns suffice to pair the actual
rows, including repeated patterns. A fixed label distinguishes the two
rows in each pair, so independent bijections between complementary
fibres describe every matching.

For a fixed matching and fixed fill blocks, the successful orientations
can be found by solving equations on a graph. At order congruent to
four modulo eight, at most $2^{2N}$ orientations succeed out of the
$2^{Nb}$ possibilities. The bound counts choices of signs before any
identification of equivalent matrices.

## From counts to a labelled weighing matrix

I checked the definitions and the final passage from counts to rows in
Young 2612.10047, Section 2 and the end of Section 7. I also checked why
Farrell 2612.10590, Sections 1 and 2, keeps the matrix and its matching.
The survey correctly described the hypotheses of the existing Lean
theorems. I built and audited both of them. This argument uses no
enumeration or survey script.

Here and below theorem names are in the Lean namespace `Young`.
Let $J,L$ be finite types and $S:J\to\mathcal P(L)$, represented by
`J -> Finset L`. Write $F_T=\{j:S(j)=T\}$ and $c(T)=|F_T|$.
The predicate `BalancedCounts S` says $c(T)=c(T^c)$ for all $T$.

Given balance, $z\in L$ and $|J|=2k$,
`BalancedCounts.exists_pairs` gives a bijection
$e:\mathrm{Fin}(k)\times\mathrm{Bool}\to J$ with
$$
 z\in S(e(i,\mathrm{false})),\qquad
 S(e(i,\mathrm{true}))=S(e(i,\mathrm{false}))^c .
$$

For each $T$ containing $z$, choose a bijection $m_T:F_T\to F_{T^c}$.
Use $(T,j)$ with $j\in F_T$ as a pair index. At false return $j$,
and at true return $m_T(j)$. Each row containing $z$ occurs once on
the first side. Given a row $x$ omitting $z$, take $T=S(x)^c$ and
recover $j=m_T^{-1}(x)$ on the second side. This proves bijectivity.
Counting gives $k$ indices. [Balance.lean](../pairing/Pairing/Balance.lean)
exports `assemble` for supplied bijections and a noncomputable choice
from the counts. No matrix or pattern size assumption enters this step.

Suppose $N>0$, $|J|=2Nb$ and $|L|=2N$. The type
of `Pattern.finish_of_balanced` after these hypotheses is
$$
 \mathrm{Pattern}\ N\ (j,l\mapsto l\in S(j))\ \Longrightarrow\
 \mathrm{BalancedCounts}\ S\ \Longrightarrow\ R(2N,b).
$$
Here `Pattern` supplies a square weighing matrix $W$ of weight $N$,
with labelled columns. The sum of the squares in row $j$ over the
columns labelled $l$ is the indicator of $l\in S(j)$. Thus each seen
label occurs once in the support, and the row sees $N$ labels.
The target $R(2N,b)$ requires one sign of every label in every row.

Choose $z$ using $|L|>0$ and take $k=Nb$. The imported
`Pattern.reindex` uses $e$ on both matrix indices and transports the
column labels. The imported `Pattern.finish` now applies. Its pair
operation takes sums and differences. Disjoint labels give disjoint
supports and the operation doubles the Gram matrix. See
[Pairing.lean](../pairing/Pairing.lean). The proof of
`Pattern.empty_finish` constructs the empty matrix and applies this
same theorem at $b=0$.

## All matchings and their signs

[Matching.lean](../pairing/Pairing/Matching.lean) represents a matching
by an involution $p$ on $J$ with $S(pj)=S(j)^c$. A label $z$ rules out
fixed points. Restricting $p$ to $F_T$ gives a bijection to $F_{T^c}$
with inverse the restriction in the other direction. For $T$ containing
$z$ these restrictions invert the construction above. Thus
`Matching.iff_balanced` proves necessity and sufficiency, and
`Matching.classify` and `Matching.count` give the following type
equivalence and count under balance.
$$
 \mathrm{Matching}(S)\simeq
 \prod_{T\ni z}\mathrm{Equiv}(F_T,F_{T^c}),\qquad
 |\mathrm{Matching}(S)|=\prod_{T\ni z}c(T)! .
$$
The count is on named rows, with no ordering of the pairs.

In [Signed.lean](../pairing/Pairing/Signed.lean), an orientation is a
bit on each row that changes across every pair. Restrict to the first
rows and extend by negation on their partners. This proves
`Matching.orient` and gives $2^k$ orientations by
`Matching.orientation_count`. Write $s_i$ for the corresponding sign
and set $T_{i,p(i)}=s_i$, with all other entries zero. Its action is
$(TA)_i=s_i A_{p(i)}$. Therefore $T^t=-T$, $T^2=-I$ and $T^tT=I$.

## Exact fill criterion

[Retained.lean](../pairing/Pairing/Retained.lean) keeps $W$ and its
labels as data. The theorem `Witness.iff_pattern` identifies existence
of this data with the original `Pattern` hypothesis. Each column has
square sum $N$ since $W^tW=NI$. Each label occurs in one row of every
pair, so it has $Nb/N=b$ columns by `Witness.width`. For any matching
and orientation, let $K=W^tTW$. Then
$$
 K^t=-K,\qquad K^tK=N^2I,\qquad K_{xy}=0\quad
 \text{if columns }x,y\text{ have equal labels}.
$$
The first two identities follow by multiplication. In the third, no
term can use the same label in both rows of a pair.

The following is Farrell 2612.10590, Section 4, the proposition on the
exact filling problem, with general width $b$ in place of $2r$.
Let $U,V$ be square matrices on the original columns, with signs
within each label block and zeros between blocks. Put
$A=WU+TWV$. Then [Fill.lean](../pairing/Pairing/Fill.lean) proves
`Witness.fill_iff`,
$$
 A\text{ is Hadamard}\quad\Longleftrightarrow\quad
 U^tU+V^tV=2bI\quad\text{and}\quad U^tKV=V^tKU .
$$
Exactly one summand contributes a sign at each entry. Expanding gives
$A^tA=N(U^tU+V^tV)+U^tKV-V^tKU$. The first term is block diagonal.
The difference vanishes within every label block by the last identity
for $K$. Comparing blocks proves both directions, including empty width.

## Choosing the orientation

The next results use the row Gram matrix to solve for the signs.
Keep $W,p,U,V$ fixed. Write $X=WU$, $Y=WV$, $d=|J|$ and precompute
$B=XX^t$, $C=YY^t$ and $D=XY^t$. For rows $i,j$ test each
$t\in\{1,-1\}$ against
$$
 B_{ij}+tC_{p(i),p(j)}=d[ i=j ],\qquad
 D_{i,p(j)}+tD_{j,p(i)}=0 .
$$
[Edges.lean](../pairing/Pairing/Edges.lean) proves
`Witness.edge_iff`. An orientation succeeds exactly when
$t=s_i s_j$ passes every test. Indeed, reversing all signs negates
$K$, so it preserves the fill criterion. Add and subtract the row
Gram equations for $X+TY$ and $X-TY$. The even part gives the first
test. Multiply the odd part by $s_j$ to obtain the second. Conversely
the tests give the row Gram equation for $A$, whose entries are signs.

Reject if a test admits neither sign. Join $i$ to $p(i)$ with required
product $-1$. Add an edge for each forced product and keep all
constraints, including loops. Propagate signs along a spanning forest
and check the remaining edges. A conflict is impossible to repair by
changing a root sign because the two endpoints change together.
This takes quadratic work in $d$ after the matrix products.

Let $c$ be the number of connected components. Relative to any
solution, the set of changed signs must be constant along each edge.
Conversely, reversing any union of components preserves all tests.
[Components.lean](../pairing/Pairing/Components.lean) proves this
bijection in `Witness.componentEquiv`. The number of solutions is
zero or exactly $2^c$ by `Witness.solution_count`.

## Bound at orders congruent to four modulo eight

Suppose $Nb=2(2k+1)$. Then $c\le |L|$, even before assuming
feasibility. For this statement join rows whenever the test fails for
at least one sign, including when it fails for both. Hence
`Witness.solution_bound` gives at most $2^{2N}$ successful
orientations when $|L|=2N$.

To prove the bound, take any orientation. For rows $i,j$ in different
components both products pass, so $B_{ij}=D_{i,p(j)}=0$. Thus
$X_i$ is orthogonal to $A_j$. Since $X_i$ agrees with $A_i$ on the
columns labelled by $S(i)$ and is zero elsewhere, those parts of
$A_i,A_j$ are orthogonal. On these $Nb$ columns the signs disagree
$2k+1$ times. Their products are opposite.

Choose a row $i$ omitting $z$ in each component, possible since it
contains the mate of every row in it. Let $v_i(l)$ be the product
of the entries of $A_i$ with label $l$. On the set $S(i)$ the product
of $v_i$ is opposite to that of each other representative. Fix a base
representative $r$ if the graph is nonempty. Replace $v_j$ by
$v_jv_r$ coordinatewise, then set its coordinate at $z$ to $-1$ for
$j=r$ and $+1$ otherwise. For $i\ne r$ the product on $S(i)$ now
reads $-1$ precisely on vector $i$. The singleton $\{z\}$ does this
for $r$. Consequently all subset products of these vectors are
distinct. There are $2^c$ products in a space of $2^{|L|}$ sign
vectors. This proves the bound. See [Signs.lean](../pairing/Pairing/Signs.lean)
and [Bound.lean](../pairing/Pairing/Bound.lean).

The bound is attained at order four. This example leaves open
sharpness for widths greater than two. Take $W=I$ on pairs of bits,
label each column by its second bit, and put the order two Walsh
matrix on both diagonal blocks of $U=V$. Each singleton pattern occurs
twice, giving two matchings. The local Gram condition holds and the
cross equation is automatic. For either matching all four orientations
work. [Example.lean](../pairing/Pairing/Example.lean) checks this in
`Repeated.two_matchings` and `Repeated.sharp`.

## Scope

I stopped after solving and bounding the orientation choices for fixed
blocks and a fixed matching. The original counts describe all matchings
but do not specify which to use. Changing the matching changes the
indices of $C$ and $D$ in the tests. Changing the fill blocks changes
the three products themselves. The graph test does not choose these
inputs or give a new Hadamard order.

## Build and audit

The project imports the ten Young modules it uses from the Lean
snapshot for version 2 of Farrell 2612.09452, in
[`submitted-lean/hadamard-orders-after-young-v2/after-young`](../../submitted-lean/hadamard-orders-after-young-v2/after-young/),
through the `srcDir` entry of its lakefile. It uses Lean 4.38.0-rc2
and Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Run these
commands from `hadamard/pairing`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The clean build passed. [Audit.lean](../pairing/Audit.lean) prints
the types and axioms of the two imported theorems and 54 declarations
here. All 56 reported exactly `[propext, Classical.choice, Quot.sound]`.
The [ASCII transcript](../pairing/audit.txt) uses `~=` for equivalences,
`x` for product types and `^c` for complements. The Lean source of
`exists_pairs` spells out the type of the existential variable that
the pretty printer leaves implicit.
