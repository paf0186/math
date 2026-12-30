# Classification at the boundary

Let n >= 12 be a multiple of four. For every sign matrix X with
E = 16n exactly one of the following holds.

1. Some row or column pair has inner product two modulo four.
   There is a unique Hadamard matrix within two entries, at distance
   exactly two.
2. Each Gram defect is four times a signed perfect matching. Every
   Hadamard matrix differs in at least n entries. No reversal of the
   signs on a Cartesian product of rows and columns lowers E.

The first assertion follows from [the mixed proof](Mixed.md).
Distinct Hadamard matrices differ in at least n entries, by
[NearMiss.Cutoff.separation](../../../submitted-lean/near-miss-threshold/NearMiss/Cutoff.lean),
so the witness is unique and nearest. If every off-diagonal inner
product on both axes is divisible by four, apply
[the homogeneous proof](Homogeneous.md). All inner products are even
and the two distance conclusions are disjoint. The argument includes
order twelve without enumeration. At order eight the distance four
example in the homogeneous proof rules out this dichotomy.

## Recognition by Gram matrices

Call a sign matrix repairable here if its energy is below 16n or
equals 16n with a mixed parity on at least one axis. This test is
equivalent to having a Hadamard matrix within two entries. In one
direction use the imported strict threshold, including the trivial
zero case, and the first alternative above. In the other direction
the upper bound 8d(n+d-2) on the energy puts the matrix at or below
the boundary, where the second alternative is impossible within two
entries. In particular a repairable matrix certifies a real Hadamard
order in the after-Young convention. The original study's inequality
for it is absSum(X) <= 4(n-1) minDist(X), where absSum counts absolute
off-diagonal inner products over ordered pairs.

For E > 16n, the distance is three if and only if some single entry
change gives a repairable matrix. Indeed, change a differing entry
towards a target at distance three. Conversely, a successful change
gives a target within three entries by the triangle inequality, and
the original energy excludes any closer target.

If no change succeeds and E < 32(n-4), every target has distance
at least n-3 by [the interval bounds](Spectrum.md). In the case
E = 0 modulo 32 the distance is even and hence at least n-2.
This test does not require a list of Hadamard matrices.

[BoundaryAudit.lean](BoundaryAudit.lean) checks the combined
classification, both recognition tests, the distance bound when
the test fails, and the corollary about real orders.
