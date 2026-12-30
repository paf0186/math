# The odd quarter-order example

Input 3, counting from zero, in the [order 36 search](../wide/)
gives a matching square with no completing transversal. Ten additional
rows are possible and this is best possible. Thus the failure at
order 32 persists for odd quarter-order.

[pair3.txt](pair3.txt) gives the header from nine.py followed by V
and U. The [addition rows](../wide/additions.txt) for input 3 give
the lower bound, using choice 21402. The Lean definition
[Odd.X](../../Levels/Completion/Odd/Example.lean) uses the pair
square with the same abstract labels on both axes. The words
represent rows in block order, before applying those labels.

## Upper bound

Let S mark the chosen rows, with negative entries at set bits.
Use the [residue bound](../Proof.md) with a = 8. Each record in
[residues.txt](residues.txt) contains two decimal masks J and B
and an integer vector e of length eighteen. The check uses

    t = U^T e,       w = t - V^T S e modulo 16.

Each t is divisible by eight entrywise, and its entry sum is eight
modulo sixteen. At S given by B, take representatives of w in
[-8,7]. Their squared norm is 80. Thus at most 80/8 additions
are possible.

The support of e modulo eight is J. Changing signs off J changes
nothing modulo sixteen. Reversing all signs negates w modulo
sixteen because 2t is zero there. Consequently each record applies
to every mask which agrees with B on J, or disagrees everywhere
on J. The 3186 records cover all 262144 choices. [verify.py](verify.py)
checks these claims by integer arithmetic. The Lean proof uses
[Pattern.lean](../../Levels/Completion/Pattern.lean) to encode sets
of masks as integers. At each new position it keeps the old table,
shifts it to the upper half or takes the union of both copies.
The bit indexed by the chosen signs can be set only if all the
specified bits agree. The union over the records is checked to
have every bit set.

## Finding the records

[generate.cpp](generate.cpp) looks for e modulo eight with at most
twelve nonzero entries. It solves U^T e = 0 modulo eight one binary
digit at a time, using a table of the sums of all subsets of rows
of U indexed by their parities. Discard lifts for which the sum
of t is zero modulo sixteen. The search keeps a subset of these
lifts, fixing one high bit when possible. It needs only a cover
and makes no assertion of finding every certificate.

Try both signs on the support of e up to a global sign. Also try
adding eight to the first entry of e. This changes each w coordinate
by eight modulo sixteen, since U and V are complementary, and
preserves the required sum condition since the row weight of U is
even. Keep a candidate when the squared norm is at most 80.
[cover.py](cover.py) repeatedly selects a pattern covering the
largest number of as yet uncovered masks, identifying opposite masks.

## Reproduction

Run these commands in this directory using Python 3.10 or later,
a C++20 compiler with AVX2 and an existing scratch directory. The
first command suffices to verify the finite certificate. Leave
assertions enabled. [pack.py](pack.py) encodes J and B in the
lowest two fields of eighteen bits each, then each successive
coordinate of e in four bits.

    python3 -B verify.py
    scratch=/path/to/scratch
    g++ -O3 -std=c++20 -mavx2 generate.cpp -o "$scratch/generate"
    "$scratch/generate" <pair3.txt >"$scratch/candidates"
    python3 -B cover.py <"$scratch/candidates" >"$scratch/residues"
    cmp residues.txt "$scratch/residues"
    python3 -B pack.py >"$scratch/Data.lean"
    cmp ../../Levels/Completion/Odd/Data.lean "$scratch/Data.lean"
