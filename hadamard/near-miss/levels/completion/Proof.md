# Completion of a row transversal

The choice of rows can prevent completion even if the discarded
rows may be changed arbitrarily. For a fixed choice, counting the
available sign rows up to sign gives the exact number that can be
added. The reason is that distinct available lines are orthogonal.

## The pair and the choice

Let n = 4q with q >= 2, put m = 2q, a = q-1, b = q+1, and suppose
X is a sign square. Assume each Gram matrix minus nI is four times
a signed perfect matching. A transversal chooses one row from each
matched pair. A completion is a Hadamard matrix H with H_i = X_i
at each chosen row label. Thus H keeps a transversal if and only
if for each pair of distinct nonorthogonal rows of X at least one
row is unchanged. Both cannot be unchanged since the corresponding
rows of H are orthogonal. This is the meaning of Kept and Extends
in [Square.lean](../Levels/Completion/Square.lean).

Make each matching positive by negating one member of each negative
pair. These operations on the two axes are independent. Reorder
each axis so that partners occupy the same position in opposite
halves. The identity

    (XX^T - nI) X = X (X^T X - nI)

says that exchanging row partners has the same effect as exchanging
column partners. The two diagonal blocks therefore agree and the
two remaining blocks agree. Write the result as

    X = [ V+U   V-U ]
        [ V-U   V+U ].

The entries of V and U are zero or signs, with exactly one nonzero
entry at each position between the two matrices. We call this
complementarity. The two blocks of the first row of blocks of
XX^T are 2(VV^T+UU^T) and 2(VV^T-UU^T). Therefore

    UU^T = aI,     VV^T = bI.

Conversely any such pair gives a sign square with the required
matchings. The column equations follow since each square factor
has positive weight, so also U^T U = aI and V^T V = bI.
These statements are normalize and Pair.both_perfect.

The retained rows have the form

    R = [ V+S U   V-S U ]

for a diagonal sign matrix S. They are mutually orthogonal. Write
W = S U for the duration of a fixed choice. In Lean p.pick s
replaces U by W, with true for a negative diagonal entry.
An extension by m mutually orthogonal sign rows perpendicular to R
can be put back into the discarded row labels. Undo all the signs
and permutations on both X and the extension. The chosen rows
still agree entry by entry. Conversely a completion in the original
labels gives such an extension. See Pair.choice_iff and
Normal.transversal. For partial extensions, Extra X k requires
a single choice perpendicular to all k new rows. The disjunction
selecting a member of each pair is outside the universal quantifier
over added rows. Pair.extra_iff gives the equivalent sign choice
for the displayed square with any row and column labels.

## Addition equations

Regard vectors as columns in products with matrices. Write

    J(c,d) = [ c+d   c-d ]

for the row formed by concatenation. A sign row has a unique such
decomposition into complementary ternary vectors by taking half the
sum and difference. Orthogonality to R is equivalent to

    Vc = -W d,      or equivalently      a d = T c,
    T = -W^T V.

Thus d is determined by c. For two solutions (c,d) and (x,y),

    b (c.x) = a (d.y),
    J(c,d).J(x,y) = 2(c.x + d.y).

The first identity follows by taking dot products of the equations
and the second by expansion. For a sign addition, the squared
lengths of c and d therefore equal a and b. Two additions are
orthogonal if and only if c.x = 0. In particular, completion for
this S is equivalent to a pair C,D with m rows c,d satisfying the
addition equations, with every J(c,d) a sign row and CC^T = aI.
These are Pair.solve, Pair.balance, Pair.weights, Pair.orth_iff
and Pair.factors_iff in [CompletionAudit.lean](../CompletionAudit.lean).

## Counting lines at every order

Let L consist of the integer vectors c with a dividing T c
entrywise. Equivalently the equation has an integer solution d.
Use the scaled inner product (c.x)/a. Impose one further test to
obtain the set called Refined in Lean. All entries of J(c,d)
must have the same parity. Both all even and all odd are allowed
in the test.

The scaled product of any two vectors passing the test is integral.
Indeed fix a retained sign row r. Subtract either zero or r from
each joined vector to obtain even entries. The original joined
dot product is divisible by four because both vectors are
perpendicular to r and r.r = 4q. Write c.x + d.y = 2k. The
balance equation then gives q (c.x) = a k, or c.x = a(k-c.x).

A unit means c.c = a in unscaled coordinates. Balance gives
d.d = b, hence J(c,d) has squared length 4q. If its entries are
odd they are all signs. For odd q they cannot all be even. For
each even entry z and either sign r_i we have

    z^2 = 2 r_i z modulo 8.

Summing and using orthogonality to r would give 8 dividing 4q.
For even q the next paragraph shows that every unit of L gives
a sign row before imposing any further test.

Suppose q is even. Then a is odd. For a unit c of L the vector

    W(c+d) = (W-V)c

has odd entries since W-V is a sign matrix and the sum of the
entries of c has the parity of c.c = a. Every column of W has
odd weight a, so W^T W(c+d) = a(c+d) has odd entries too.
Both c+d and c-d are therefore odd entrywise, proving the claim.

It follows that the unit vectors satisfying the parity test give
exactly the additions, with simultaneous negation corresponding
to reversal of the added row. For distinct unit lines the strict
inequalities -a < c.x < a follow from positivity of the squared
lengths of c+x and c-x. By integrality, c.x = 0. Hence every
line can be used at once. There is a completion if and only if
there are m distinct lines for some S. This applies also when
q is odd. The statements are Pair.refined_integral,
Pair.refined_sign, Pair.refined_iff, Pair.orthogonal_additions,
Pair.refined_many_iff and Normal.all_lines in
[ParityAudit.lean](../ParityAudit.lean).

## The lattice at even q

Now assume q even. The full L is an integral unimodular lattice
under the scaled product. Indeed it is defined by homogeneous
congruences and contains a times every integer vector. Balance and
coprimality of a and b give integrality. To compute the dual, let
z/t for integral z and positive integer t pair integrally with L.
Testing on the vectors a e_i, for coordinate vectors e_i, shows
that x = z/t is integral. Also T T^T = abI, so T^T e_i lies in L.
Pairing x with these vectors shows a divides T x, so x belongs to
L. Conversely every member of L belongs to the dual by integrality.
Using a common denominator is sufficient since pairing with the
a e_i already forces integer coordinates. Pair.lattice is the
integer submodule, Pair.lattice_mem identifies its membership
test and Pair.lattice_full gives the containment of a Z^m.

There are m unit lines exactly when L is isometric to the ordinary
integer lattice. In one direction take the matrix C of unit rows.
We have CC^T = C^T C = aI. For every x in L the vector Cx/a is
integral, and C^T maps it back to x. Thus C^T is the required
isometry onto L. Conversely the images of the coordinate vectors
give m orthogonal units. In Lean Pair.Dual uses explicit integer
denominators. Pair.Standard specifies a matrix preserving the
product after scaling and with image exactly L. See Pair.real_self_dual, Pair.self_dual,
Pair.standard_iff, Normal.lattice and Normal.lines.

## Changing signs at even q

A line survives a change if the same c, up to sign, is still a
unit. Its associated d may change. Start at W = S U and let P
be the diagonal projection onto the changed set I. The change
in a d is 2 W^T P V c. Since a is odd, the simultaneous test is

    W^T P V c = 0 modulo a.

For a singleton i, row i of W has a sign entry, so this amounts
to a dividing (Vc)_i. Its absolute value is at most a since c
has weight a. The permitted values are precisely 0, a and -a.

Suppose the selected rows of W are independent modulo every prime
dividing a. They are then independent modulo a in the sense that
a relation forces every coefficient to vanish modulo a. Reduce
first modulo a prime divisor. Divide the coefficients and the
modulus by that prime and repeat. This proves the simultaneous
test is equivalent to the individual tests.

The independence hypothesis is automatic for two rows. Each row
has odd weight and their overlap is even by orthogonality, so each
has a sign where the other is zero. It is automatic for three
rows if three does not divide a. For a dependence modulo a prime
at least five, suppose the coefficient of the first row is nonzero.
A coordinate where the first row is nonzero and the third vanishes
forces the second coefficient to be the first up to sign. The same
argument applies to the third. After cancellation a signed sum of
three rows vanishes modulo the prime. Each entry has absolute value
at most three, so the sum vanishes over the integers, contrary to
orthogonality. These are Pair.joint, Pair.one_values,
Pair.joint_iff_one, Pair.small_independent, Pair.two_moves and
Pair.three_moves in [MoveAudit.lean](../MoveAudit.lean).

## A sufficient condition for completion

For any q, suppose diagonal sign matrices S and F satisfy

    S V U = U V F.

Take C = U^T and D = -F V^T. Their rows are complementary, and
CC^T = aI. The displayed identity is exactly the condition that
every row satisfies the addition equation for S. This includes the
commuting case with both signs positive. Pair.ratios_iff proves
the equivalence for these prescribed factors. Pair.by_ratios,
Pair.commuting and Normal.by_ratios give the completions.
Six.order_twelve uses explicit commuting matrices in
[Commute.lean](../Levels/Completion/Commute.lean).

## Bounds for partial extensions

Let c_i come from k mutually orthogonal additions for one choice.
If a vector w satisfies |c_i.w| >= a for every possible addition,
then

    k a^2 <= sum_i (c_i.w)^2 <= a (w.w).

For the second inequality expand the squared norm of
a w - sum_i (c_i.w)c_i and use c_i.c_j = a times the Kronecker
delta. Hence k a <= w.w. There are two useful ways to find w.

1. At even q take any w in L with all coordinates odd. Then c_i.w
   is divisible by a and odd, so it is nonzero. For the
   [order 32 pair](certificate/) every S has such a vector of
   squared norm 56. Thus k <= 8 since a = 7.
2. At any q, choose an integer vector e with t = U^T e divisible
   coordinatewise by a and with sum of coordinates congruent to a
   modulo 2a. Take w congruent to t - V^T S e modulo 2a. For any
   addition, Vc = -S U d gives

       c.w = (c+d).t = a modulo 2a,

   since c+d is a sign vector. For the [order 36 pair](odd/) every
   S has such a w of squared norm at most 80. Thus k <= 10 since
   a = 8. Pair.residue_pick applies the criterion to W and S e,
   for which W^T S e = t.

The inequalities are bessel, Pair.bound, Pair.short_bound and
Pair.residue_bound. The two finite checks exhibit a choice attaining
each upper bound. In both squares k is strictly smaller than m for
every choice, which excludes completion.
