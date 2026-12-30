# Listing completions of nested holes

The repair algorithm needs a completion routine only for partial
squares whose sets of holes in the rows are ordered by inclusion.
In fact, if $a_i,b_j$ count marks in row $i$ and column $j$ of the
intermediate set $U$, the final holes are exactly

$$
 G=\{(i,j):32a_i b_j\ge n\}.
$$

Order columns by decreasing $b_j$. Every row now has a prefix of
holes, even if all the guesses in the record were wrong. The
algorithm rejects records with more than $Bn$ holes, where the
positive integer $B$ depends only on the radius constant.

We give a direct proof for this pattern. Hexagon 2612.04791,
Section 5, Lemma 5.1, uses the dimension estimate for one row.
Theorem 5.5 and Proposition 5.6 there give a sharper count and a
listing algorithm for arbitrary patterns. Nesting lets us use a
single row order and bound the branching on every path.

## The nested case

For $n\ge1$ and $B\ge1$, a partial sign square with nested row
holes and at most $Bn$ holes has at most $2^{16B^2}$ labelled
Hadamard completions. A deterministic search lists them in
$2^{O(B^2)}n^{O(1)}$ bit operations, including on inconsistent
inputs.

Process rows in increasing order of the number of holes, breaking
ties by label. Check the complete rows for mutual orthogonality.
At every later node keep only mutually orthogonal sign rows that
extend the given entries. Write $f_i$ for the number of holes in
row $i$. For each power of two $t\le n$, take the rows with
$t\le f_i<2t$ as a group. Put

$$
 R_t=\#\{i:f_i\ge t\},\qquad J_t=\{1,\ldots,\min(2t,n)\},
 \qquad k_t=\lfloor 2tR_t/n\rfloor .
$$

At the start of this group let $A$ consist of the $n-R_t$
accepted rows. Let $V$ be the space of vectors supported on
$J_t$ and perpendicular to all rows of $A$. Its dimension is at
most $k_t$. Indeed, $I-A^T A/n$ projects orthogonally onto the
kernel of $A$ and has every diagonal entry $R_t/n$. The projection
onto $V$ has no larger diagonal entries, since the subspace is
smaller, and has zero diagonal off $J_t$. Its trace is therefore
at most $2tR_t/n$. This argument requires no completion of $A$.

As more rows are accepted, append them to $A$ and shrink $V$
accordingly, keeping $J_t$ fixed. For the next row solve the affine
system given by its prescribed entries and orthogonality to $A$.
Reject an inconsistent system. Its direction space lies in $V$,
so at most $k_t$ free coordinates determine the row. Try all
signs on these coordinates, solve for the rest and keep precisely
the sign solutions. Each gives one child. Every completion follows
one path, and every path completing the last row gives a Hadamard
matrix because its rows are orthogonal signs.

If there are two feasible rows $x,y$, then $x-y\in V$ and
$x^T(x-y)=2d_H(x,y)>0$, with $d_H$ Hamming distance. Thus
accepting $x$ strictly lowers the dimension. The same argument
works for any child by choosing a different feasible row. There
are at most $k_t$ nodes with more than one child along a path
through this group. Each has at most $2^{k_t}$ children. Hence
each incoming node gives at most $2^{k_t^2}$ leaves, counting
also paths that stop early.

A row with $f_i>0$ contributes $\sum_{t\le f_i}t<2f_i$ to
$\sum_t tR_t$, where both sums run over powers of two. Thus

$$
 \sum_t k_t\le \frac2n\sum_t tR_t\le4B,\qquad
 \sum_t k_t^2\le16B^2 .
$$

Multiplying the leaf bounds proves the count. The tree with only
feasible children has depth at most $n$, so at most
$(n+1)2^{16B^2}$ nodes. Including failed trials costs another
factor at most $2^{4B}$ per node. Rebuild each system from sign
rows and coordinate constraints. Fraction-free elimination and
back substitution take polynomial bit cost, since minors of
these integer systems have $O(n\log(2n))$ bits by the determinant
bound. No rational output of an earlier elimination is needed as
input at a later node.

## Application to the repair list

Use $B=\texttt{erasureBudget}(D)$ for the fixed integer radius
bound $D$. The coverage proof in [the entry](README.md) supplies
a surviving record for every positive-distance target. Each
accepted record gives at most $2^{16B^2}$ completions. For $n>1$
add the centre itself as a candidate for distance zero. At order
one just check the two signs. If $N$ is the number of records,
$2+N2^{16B^2}$ bounds the raw candidate count at every order.
Verification and pairwise duplicate removal are polynomial in
this count and $n$. Since $N=\exp(O_D(\log^2(2n)))$, the same
bound holds for the time and the list size. This argument does
not call a general erasure solver.

## Relation to the Lean statements

[NestedAudit.lean](NestedAudit.lean) checks the pivot and trial
bounds, the dimension drop and the count of partial extensions
within one group. Theorems `nested_completion_card_le` and
`erasedProblem_nested` give the bound on distinct completions
and the inclusion order of the holes for every record.

In [Listing.lean](ListRepair/Listing.lean), the solver correctness
step of `mem_repairList_iff` is used only on accepted records. One
can extend the nested routine by exhaustive search on all other
inputs to meet the general correctness interface. This also gives
the conclusions of `repairList_exists`, `repairList_real_radius`,
`repairList_empty_iff` and `repairList_nearest`. Theorem
`repairList_nested_card_bound` replaces the general count used in
`repairList_card_bound` with exponent $16B^2$ in place of $2B^2$. It
bounds the distinct output by $1+N2^{16B^2}$ even at order one,
since $N$ is positive.

Theorem `exhaustive_repairList_growth` combines this count with
the exact membership statement for a finite exhaustive solver.
It makes no efficiency claim for that solver. In the direct
search each completion of one record is produced once, so the
raw bound above also controls the proposal loops of
[SearchWork.lean](ListRepair/SearchWork.lean). A general correct
solver could return the same completion many times.

The machine assertions in `repairList_erasure_work`,
`listing_quasipolynomial` and `listing_at_cutoff` include an
encoded Turing machine and step limits. The nested count alone
does not prove these assertions. The time argument here gives the
corresponding algorithmic conclusions on paper. It proves neither
of the two general hypotheses in
[ErasureListing.lean](ListRepair/ErasureListing.lean).
