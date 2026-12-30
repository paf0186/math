# Adding rows after tensoring a transversal

Tensoring multiplies the maximum number of rows one can add by
the order of the Hadamard factor, provided the same transversal is
kept in each block row. This holds even when the added rows can be
arbitrary sign rows.

Let n = 4q with q >= 2. In a sign square X of order n suppose
XX^T - nI and X^T X - nI are each four times a signed perfect
matching. Take one row from each matched row pair to form R.
Its n/2 rows are mutually orthogonal. A sign line perpendicular to
R is a pair of opposite sign vectors of length n orthogonal to
every row of R. Let k be the number of these lines.

For every Hadamard matrix Q of positive order t, the maximum number
of mutually orthogonal sign rows perpendicular to Q tensor R is tk.

## Proof

Write a candidate row in blocks z_1,...,z_t of length n. For each
row r of R, orthogonality to the t rows of Q tensor r says

    Q (r.z_1,...,r.z_t)^T = 0.

Since Q^T Q = tI, every block is perpendicular to R. This is the
tensor argument of Bulutoglu and Kaziska as given in Kline,
Hexagon 2612.07897v1, Section 5, applied here to a transversal
which may itself admit more rows.

Group the added rows by the line of their first block. Within a
group of size b, negate rows so the first blocks all agree. The
sum of these rows has squared length btn by orthogonality. Its
first block alone has squared length b^2 n. Thus b <= t. Summing
over the k lines proves the upper bound, including k = 0.

Take one representative of each line. They are mutually orthogonal
by [Completion of a row transversal, Counting lines at every
order](../../near-miss/levels/completion/Proof.md#counting-lines-at-every-order).
Tensor each representative with every row of Q, in the same order
of factors as in Q tensor R. Inner products multiply, so all tk
rows can be added together.

## The two failed completions

For the [order 32 and order 36 examples](../../near-miss/levels/completion/README.md#counterexamples),
the maxima of k over transversals are respectively 8 and 10.
The upper bounds apply to every choice, and a choice attaining
each bound is known. Applying the result to each fixed choice
gives the following maxima after tensoring.

| Order of X | Kept rows | Most added rows | Rows still missing |
| ---: | ---: | ---: | ---: |
| 32 | 16t | 8t | 8t |
| 36 | 18t | 10t | 8t |

The quantifier over choices is outside the tensor product.
Allowing different choices in different block rows would change
the system of equations for the blocks of an added row.

## Lean statements

[TensorCountAudit.lean](../../near-miss/levels/TensorCountAudit.lean)
checks the maximum in paired coordinates and in the original
labels, and the two maxima over choices. A representative of a
line is fixed by requiring one specified entry to be positive.
The Lean proof of the upper bound uses the span over the rationals
of these k representatives placed in any one of the t blocks and
padded with zeros. Every added row belongs to that span by the
block equations, and orthogonal sign rows are linearly independent.
Run [extensions-audit.sh](../../near-miss/levels/extensions-audit.sh)
in the levels project, which contains the base completion proofs.
