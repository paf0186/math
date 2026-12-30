# Exact Hall distance at order twelve

Every matrix satisfying the two Hall cut hypotheses at order twelve
has minimum distance ten. This proof uses no enumeration. It closes
the gap between the single Lean example and the finite calculation
in [Distance.md](Distance.md).

Use the labels and global sign of [the Hall converse](Hall.md).
Keep both wings unchanged. Replace P by the matrix M obtained
by making row zero and column zero negative throughout. Negate
the block D_00 at the intersection of field zero on each axis.
This changes six positions in the corner and four in D.

Each field has size two. Every entry of D_00 is positive since
each row in this block sums to two. The change preserves all
large row dot products. Two rows both in field zero, or both
outside, have unchanged products at every position. If just
one row belongs to field zero, the contribution of that block
was zero and remains zero by the field sums.

Both P and M have row Gram 4I, so the small row dot products
are preserved too. For a large row in field j, the new sums
on the four large column fields are zero except in field j.
There the sum is t_j, equal to -2 for j = 0 and 2 otherwise.
The mixed dot with small row i is

    (M P)_ij + t_j P_ij = 0,

by direct multiplication. Thus the changed matrix is Hadamard.
Transport it back to the original labels. [The lower bound](Lower.md)
gives ten, so it is nearest.

[TwelveAudit.lean](TwelveAudit.lean) checks the explicit witness,
the universal result at order twelve and the combined conclusion
after signed permutations. For larger admissible orders only n and
n+2 remain by [the equality argument](Exception.md).
