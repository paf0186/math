# The repair route to Hadamard matrices: working notes

Working notes from 29 December 2026. Each result says how it was
checked. The Lean statements have had an independent statement check;
the computations and the written arguments have not been reviewed.
The Lean proofs of the first six results in the table below are in
[submitted-lean/near-miss-threshold](../../submitted-lean/near-miss-threshold/),
the snapshot for the note
[Sign matrices with Gram error below 16n are within two entries of a Hadamard matrix](../near-miss-threshold/paper/README.md)
([Hexagon 2612.11970](https://hexagonmath.org/2612.11970v1)), which
extends the first result to $n=12$. The computations cited below are
not in this repository.

## The idea

Build a sign matrix that is nearly Hadamard. Then show that a Hadamard
matrix of the same order lies close to it and can be reached by a few
local changes. If both steps worked at every multiple of four, the
Hadamard conjecture would follow.

Throughout, $X$ is an $n\times n$ sign matrix with $4\mid n$, and
$E(X)=\|XX^T-nI\|_F^2$ is its Gram error. Distance means Hamming
distance: the number of entries in which two matrices differ.

## Where it stands

Plain stability ("small $E$ means close to a Hadamard matrix") is now
settled at infinitely many orders. For $n\ge 12$, every sign matrix
with $E<16n$ is within two entries of a Hadamard matrix; this is
proved in Lean (first table row below). At $E=16n$ there are matrices at distance $n$ from
every Hadamard matrix, at infinitely many orders. So the answer to
Henriksson's Question 10.2 at those orders is $16n$: below $16n$ a
bounded number of changes suffices, and at $16n$ it does not.

For the conjecture, only existence matters, not distance. The family
lives at orders where Hadamard matrices exist, so it does not show
that a near miss with $E$ just above $16n$ could occur at an order
with none. It shows that a proof above $16n$ cannot work by finding
the Hadamard matrix a few entries away, as Henriksson's proof does.
Meanwhile, deleting a few rows and columns of a Hadamard matrix of
slightly larger order gives $E=n^{2+o(1)}$ at every large multiple of
four (see the constructions below). So the two halves of the route
are still a factor of about $n$ apart.

## Henriksson's reduction

Adam Henriksson, "Robust forms of the Hadamard conjecture: recovering
Hadamard matrices from near-optimal certificates", version 1, November
2026, 15 pages,
[doi:10.5281/zenodo.24491094](https://doi.org/10.5281/zenodo.24491094).

- **Theorem 1.1.** If $E(X)<16(n-2)$, then $X$ is a Hadamard matrix,
  or $E(X)=8(n-1)$ and negating one entry, found by a parity rule on
  the rows and columns, makes it one. The theorem does not assume that
  a Hadamard matrix of order $n$ exists, so it is an existence
  statement.
- **Proposition 4.1.** Negating two entries in one row of a Hadamard
  matrix gives $E=16(n-2)$ at distance two. So $16(n-2)$ is the right
  threshold for repair by one entry.
- **Corollary 3.2.** If every row has the same parity of minus signs,
  and so does every column, then $E=0$ or $E\ge 16n$. The family below
  attains $E=16n$ with this property, so the bound is sharp. His
  Remark 3.3 has a different equality example, for the support
  inequality, with $E=n^3$.
- **Corollary 1.5.** A Hadamard matrix of order $n$ exists if and only
  if some sign matrix has $0<E<16(n-2)$. Equivalent forms use covers
  by 4-cycles (Theorem 1.2), the determinant (Theorem 1.3) and the
  1-norm of orthogonal matrices (Theorem 1.4).
- **Question 10.2.** Describe the next energy levels. For which $f(n)$
  is every sign matrix with $E<f(n)$ obtained from a Hadamard matrix
  by changing a bounded number of entries?
- **Question 10.3.** Can one of the equivalent forms be proved without
  constructing a Hadamard matrix, for instance by a lower bound for
  the largest 1-norm of an orthogonal matrix (the moment method of
  Banica, Collins and Schlenker, arXiv:0901.2923) or for the maximal
  determinant?

## Other known results

- **Kline, Hexagon 2612.04862**, "A Hadamard matrix is determined by a
  vanishing fraction of its entries". Every Hamming ball of radius $d$,
  $n\le d\le n^2$, around a sign matrix contains at most
  $\exp(O(d/\log n))$ Hadamard matrices. Distinct Hadamard matrices
  differ in at least $n$ entries (his distance lemma; also O Cathain
  and Wanless, arXiv:1502.02353, Theorem 4). These are uniqueness and
  counting results. They say nothing about existence.
- **Kline, Hexagon 2612.07930.** Polynomial-time recovery of a fixed
  Hadamard matrix from 57.5 percent random erasures or 14.257 percent
  random sign flips, as the order grows, with the flip positions
  unknown. Random flips at a constant rate give $E$ of order $n^3$,
  far above Henriksson's level. But the errors must be random
  corruptions of a Hadamard matrix that exists.
- **Mark, "Phase geometry, discrete traps, and exact rounding for
  Hadamard matrices", aiXiv 2611.03103.** Tensor families that trap
  every one-entry and two-entry move. Structured layer updates repair
  them. Every non-Hadamard sign matrix is a strict saddle of the Gram
  error over complex phases, with an exact escape algorithm.
- **"Hadamard matrices and the art of getting stuck", Hexagon
  2612.04791.** Common strict local optima of the determinant and two
  Gram errors under sign changes, with escape distance of order $n$
  and energy barrier of order $n^2$.
- **Farrell, "Minimum trades in Hadamard matrices", Hexagon 2612.11583,
  Section 5.** A test for whether reversing the signs on some
  rectangle $R\times C$ repairs $X$, with both $R$ and $C$ unknown. It
  needs at most $2^{k-1}$ tests, where $k$ is the number of components
  of the graph joining nonorthogonal rows. Five pairwise nonorthogonal
  rows rule out repair by two or fewer reversals.
- **Constructions at every order.** Delete $r$ rows and $r$ columns of
  a Hadamard matrix of order $n+r$, written as
  $\begin{pmatrix}X&Y\\Z&C\end{pmatrix}$ with $C$ the deleted
  $r\times r$ corner. Then $XX^T-nI=rI-YY^T$ and $Y^TY=(n+r)I-C^TC$,
  so $E(X)=nr(n-r)+E'(C)$, where $E'(C)$ is the sum of the squares of
  the off-diagonal entries of $C^TC$. Kolpakov (Hexagon 2612.00445,
  Corollary 2) gives a Hadamard order in $(n,n+n^{o(1)}]$ for every
  large $n$, so $E=n^{2+o(1)}$ at every large multiple of four. This
  corrects an earlier rough count here that put the best construction
  near $n^{8/3}$.
- **Other constructions.** As Henriksson summarizes them
  (Section 1.4), Dong and Rudelson (arXiv:2207.07523) give sign
  matrices at every order with a bounded ratio of largest to smallest
  singular value, and Alexeev, Jasper and Mixon (arXiv:2511.14653) show
  that the best ratio tends to 1. All singular values are then
  $(1+o(1))\sqrt n$, so $E=o(n^3)$. This deduction is ours; we have
  not read those papers. Kline (Hexagon 2612.07897) gives
  $n-n^{2/3}(\log n)^\varepsilon$ orthogonal rows at every large
  multiple of four. Filling the remaining rows at random gives $E$ of
  order $n^{8/3}$, a rough count, well above truncation.

## Results from 29 December

| Result | How it was checked |
|---|---|
| For $n\ge 16$, every sign matrix with $0<E<16n$ has $E=8(n-1)$ at distance one or $E=16(n-2)$ at distance two from a unique nearest Hadamard matrix, and every sequence of strictly improving single-entry changes reaches it. Hence a Hadamard matrix of order $n\ge 16$ exists if and only if some sign matrix has $E<16n$. At $n=8$ the first statement fails: the computer search found a matrix with $E=120<16n$ at distance three. | Lean, on the standard axioms, proving the needed parts of Henriksson's and Mark's papers itself. We reran the build and all eight audit files (118 axiom lists) and checked that the sources match the commit. An independent check found the statements match the claims. The note (Hexagon 2612.11970) extends the statement to $n=12$, with a Lean proof. |
| For distinct rows, $\lvert\langle X_i,X_j\rangle\rvert\le 2\lvert S_i\triangle S_j\rvert$, where $S_i$ is the set of entries changed in row $i$ relative to a Hadamard matrix. Hence $E\le 8(n-1)d^2$. $E$ and the distance are unchanged by permuting rows or columns. | Lean, 34 declarations on the standard axioms |
| If $X$ is at distance $d$ from any Hadamard matrix, then $8d(n-d)\le E\le 8d(n+d-2)$. So for $n\ge 12$, a sign matrix with $E\le 16n$ is, for each Hadamard matrix, within two entries of it or at least $n-2$ from it. | Lean, 37 declarations on the standard axioms. We also checked the proof by hand. The consequence is our deduction: $d(n-d)\le 2n$ forces $d\le 2$ or $d\ge n-2$. |
| An infinite family with $E=16n$, at distance exactly $n$ from the nearest Hadamard matrix (below). | Lean, 17 declarations on the standard axioms, merged. We checked the Gram identities and the witness by hand. |
| If $XX^T-nI$ and $X^TX-nI$ are each four times a signed matching (each row of the error has at most one nonzero entry, equal to $\pm4$), then no rectangle reversal lowers $E$, for $n\ge 8$. This covers the family. | Lean, 4 declarations on the standard axioms, merged. A further Lean theorem applies it to the family. |
| Mark's tensor traps $A\otimes B$, with $A$ his order-8 trap and $B$ a Hadamard matrix of order $m$ (order $8m$, $E=152m^3$), are at distance exactly $7m^2$ from the nearest Hadamard matrix. So the repair in his Theorem 7.3, which changes $7m^2$ entries and which he does not claim is minimal, is as short as possible. | Lean, on the standard axioms; covered by the same audit rerun and statement check. The lower bound holds against every Hadamard matrix of order $8m$, not only those of tensor form. |
| Under single-entry descent, the first nonzero stalls occur at $E=16n$ for $n=8$, $12$, $16$, and the examples have matching Gram errors as in the row above. | Computer search, as reported by the agent that ran it: complete at $n=8$, and up to $E=288$ at $n=12$ and $E=256$ at $n=16$. Not yet reviewed. |
| A finite version of Kline's flip decoder repaired 41 of 51, 114 of 213 and 14 of 254 single-entry stalls at orders 8, 12 and 16, and none of 256 at each order from 20 to 32. On random flips at orders 16 to 32 it recovered the original in nearly all trials at 5 percent, about 60 percent at 10 percent, and about 2 percent at 14.257 percent. | Computation, as reported by the agents, 400 trials per order and rate. The finite version departs from the paper where the paper is asymptotic. Not yet reviewed. |

**The family.** Let $K$ be a skew Hadamard matrix of order $q\ge 2$,
so $K+K^T=2I$, and put $C=K-I$, $n=4q$. Let
$U=\mathrm{diag}(C,C)$ and $V=\begin{pmatrix}I&K\\K^T&-I\end{pmatrix}$.
$U$ and $V$ have complementary zero patterns, $UU^T=(q-1)I$ and
$VV^T=(q+1)I$. Then
$$X=\begin{pmatrix}V+U&V-U\\V-U&V+U\end{pmatrix}$$
is a sign matrix. Its diagonal Gram blocks are $2(VV^T+UU^T)=nI$ and
its off-diagonal blocks are $2(VV^T-UU^T)=4I$. So $XX^T-nI$ is four
times the permutation that swaps the two halves, and $E=16n$. $V$ is
symmetric, so the same holds for $X^TX$. Negating the diagonal of
both $V-U$ blocks (that is, replacing $U$ by $\mathrm{diag}(K,-K^T)$
and $V$ by $\begin{pmatrix}0&K\\K^T&0\end{pmatrix}$) changes exactly
$n$ entries and gives a Hadamard matrix. No Hadamard matrix is closer:
each row has one partner with inner product $\pm4$, so by the row
bound the pair needs at least two changes, and there are $n/2$ pairs.
Doubling $K\mapsto\begin{pmatrix}K&K\\-K^T&K^T\end{pmatrix}$ keeps $K$
skew Hadamard, so starting from $K=(1)$ gives the family at every
power of two from 8. The agent did not find it in Henriksson's, Mark's
or the getting-stuck paper. We have not searched further.

## What this says about the route

1. Stability with a bounded number of changes holds below $16n$ and
   fails at $16n$, at every order
   $4q$ with a skew Hadamard matrix of order $q\ge 4$. That answers
   Henriksson's Question 10.2 at those orders.
2. The threshold theorem also gives a slightly stronger form of
   Henriksson's Corollary 1.5: for every positive multiple of four
   $n$, a Hadamard matrix of order $n$ exists if and only if some sign
   matrix has $0<E<16n$ (Corollary 1.2 of the note).
3. Above $16n$, any proof that a near miss forces a Hadamard matrix
   to exist has to find it at distance at least $n-2$, or argue
   without locating it. The second is Henriksson's Question 10.3.
4. Any stability theorem above $16n$ has to use the shape of the error
   $XX^T-nI$, not only its size. Random errors are repaired at $E$ of
   order $n^3$ (Kline). The structured errors of the stalls defeat a
   finite version of the same decoder from order 20 on, while it
   handles 5 percent random flips at those orders.
5. The family's nearest Hadamard matrix is a change of exactly $n$
   entries, the smallest possible difference between two Hadamard
   matrices. Repair beyond $16n$ may need moves of that size, not
   single entries or rectangles.

## Open questions

1. Settled: the note (Hexagon 2612.11970) proves the statement for $n\ge 12$ in Lean, and it is false at $n=8$.
2. Describe the energy levels just above $16n$: which values occur,
   and what the matrices at each level look like.
3. Which moves escape the stalls? Candidates are the minimum trade
   operations of the trades paper applied to near misses, and Mark's
   layer updates.
4. Is there a criterion on $XX^T-nI$ alone (its spectrum, or the
   pattern of its nonzero entries) under which a Hadamard matrix lies
   close to $X$? Random flips and the family's matching errors are the
   two cases it must separate.
5. What is the smallest $E$ that an explicit construction reaches at
   every multiple of four? Truncation gives $n^{2+o(1)}$. Can any
   construction reach $o(n^2)$, and what do Young's and Kline's partial
   Hadamard matrices and the approximate Hadamard matrices of Alexeev,
   Jasper and Mixon give?
6. How many Hadamard matrices lie at distance exactly $n$ from a member
   of the family, and how are they related to each other?
7. Does the family extend to orders $4q$ where no skew Hadamard matrix
   of order $q$ is known, for instance with another pair $U$, $V$ of
   complementary weighing matrices?
8. Henriksson's Question 10.3: a lower bound for the largest 1-norm of
   an orthogonal matrix, or for the maximal determinant, that does not
   construct a matrix.
