# The restriction at odd quarter-orders

Suppose q is odd and an integer matrix M of order 2q satisfies
MM^T = kI with k positive. If three divides k, then nine divides k.
In particular, a matching square of order twenty or twenty-eight
cannot exist. The former would give V of order ten and weight six.
The latter would give U of order fourteen and weight six.

Here is a direct proof of this special case of the obstruction from
quadratic forms. The Lean proof uses only integer sums and arithmetic
modulo three. Suppose k = 3r with r nonzero modulo three. Write A
for M reduced modulo three, and let Q(x) be the sum of the squares
of the entries of x over the field of three elements.

The image of A^T is isotropic, since MM^T = kI. Every x in the
kernel of A also has Q(x) = 0. Indeed lift x to an integer column z,
so Mz = 3v for some integer v. The identity M^T M = kI gives

    r z^T z = 3 v^T v.

Reducing modulo three gives the assertion.

Put f(0) = 2 and f(1) = f(2) = -1. For any t, summing
f(u^2 + v^2 + t) over two field elements u and v gives -3 f(t).
Consequently the sum of f(Q(x)) over all x is 2(-3)^q, which is
negative. Now sum

    f(Q(x) + 2 y^T A x)

over all x and y. For fixed y, translation by A^T y gives the same
negative sum because Q(A^T y) = 0. For fixed x with Ax nonzero, the
sum vanishes by summing over a coordinate where Ax is nonzero.
For fixed x in the kernel each term is two. This is a contradiction.

[TernaryAudit.lean](../TernaryAudit.lean) checks the quadratic sum,
the necessary weight condition and both applications.
