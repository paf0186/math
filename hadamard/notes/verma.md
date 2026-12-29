# Separate weights in Verma's construction

A group of masks gives a skew weighing matrix whenever the group has
scalar autocorrelation. All groups use the same symmetric Hadamard
matrix, so one can choose the groups after constructing that matrix.
The Lean proof goes through Young's Lemma 3.1(ii) from the packet
hypothesis. A single column of a packet of order `B` suffices to
cover an interval with at most `B+1` masks.

## The subset identities

I checked these claims against Young 2612.10047,
Section 3, Lemma 3.1(ii), and Verma arXiv:2612.27940, Section 3,
Lemmas 3.1 and 3.2, Definition 3.3 and Theorem 3.5. One detail needs
correction. Both papers put the cycle first. Verma's Lean code
puts the cycle second. The simultaneous permutation
`(i,x) -> (x,i)` takes `L_i tensor b_i` to `b_i tensor L_i`.
`Masks.term_swap` checks this entry by entry. The index on a block
matrix and the index labelling a mask are independent.

Let `q = 2a+1`, `g = 16^r`. Use the order `g` family `N,E,L_i`
of Verma arXiv:2612.27940, Lemma 3.2. Write `b_i` for the circulant matrix of the
mask with index i and `C = E tensor I_q`. With transposition denoted by a
prime, put

```
D_i = L_i tensor b_i,    Y_J = sum_{i in J} D_i,    Y = Y_all,
K_J = Y_J - Y_J',        H = C + Y + Y'.
```

For every subset the exact identity is

```
K_J K_J' = (2g I_g) tensor (sum_{i in J} b_i b_i').
```

In particular the weight is `2g m` if the sum on the right is
`m I_q`. The empty group gives the zero matrix. The full group has
weight `2g a`. The matrices `K_J` are skew and ternary. For disjoint
groups they anticommute and their supports are disjoint. Each
anticommutes with `H`, which is symmetric Hadamard of order `gq`.

To prove this, expand the square of each sum. Circulants commute
also after transposition, so distinct indices anticommute in all
orientations. At one index, `D_i^2 = 0` makes the plus and minus
parts anticommute. Their row Grams both equal

```
D_i D_i' + D_i' D_i = (2g I_g) tensor (b_i b_i').
```

The cross terms thus vanish in the squares of the sums. The term
`C` anticommutes with both parts and adds `g I` to the square
of the full plus sum. This gives `H^2 = (g+2ga) I`. At equal
cycle coordinates all masks vanish, leaving the signs of `E` in
`H`. At unequal coordinates, `Masks.partition` gives a unique
active index in just one orientation. It supplies a sign in `H`
and supplies a signed entry in exactly the groups that contain it.
This proves all the support claims.

The total autocorrelation cannot replace the group hypothesis.
For example, take `q=9` and two masks supported at positive shifts
`1,2` and `3,4` with signs `++` and `+-`, respectively. If `P`
is the unit shift, their Grams are `2I + P + P'` and
`2I - P - P'`. The supports and their negatives partition the
nonzero residues. Neither singleton has scalar Gram.

## From packets to selected weights

For `OddPart.young31ii`, the version of Young 2612.10047, Lemma
3.1(ii) checked here, let
`e = 2a+1`, `B = 2^(w+1)`, `g = 16^(6B)` and `G = 64g`.
Suppose there are two-colour packets of order `B` for all positive
lengths `q` with `2q <= a`. If `u+v = 2gGe` and `u >= 2gG^2`, there
is a skew weighing matrix of order `geG` and weight
`floor((v-1)/2)` anticommuting with a symmetric Hadamard matrix
of the same order. Here `u,v` are natural numbers, with truncated
subtraction at zero. Young assumes odd positive `u` and
`min(u,v) >= 8gG^2`, so the weight in his application is exactly
`(v-1)/2`. His packet range in Section 2 suffices since `e <= L <= 4X`.

### Interval covers from one column

For length `m`, take `q = floor(m/2)`. If `q > 0`, fix one column
of a packet of length `q`. For each row index `i`, let `f_i(t)`
be its entry in that column at degree `t`. By the column colours
in Young 2612.10047, Section 2, at each degree there is exactly
one sign in each colour. The chosen diagonal entry of the column
Gram identity gives

```
sum_i sum_t f_i(t) f_i(t+k) = 2q if k=0, and 0 otherwise.
```

Only terms with both indices in range are included. Place the
sequences of the first colour on the first `q` positions and those
of the second on the next `q`. A translation cancels in each
autocorrelation. More explicitly, for the unit shift `P`, replacing
`f_i` by `sum_t f_i(t) P^(d_i+t)` gives a row Gram sum in which the
exponent of `P` in the term for `t,s` is `t-s`. Thus the Gram sum is
`2q I` for any offsets and cycle size. The two intervals give
disjoint support when they fit without wrapping.

If `q=0` use empty masks. For odd `m` add one shift on a new index.
This costs at most `B+1` masks per interval. The use of one column
avoids the Walsh multiplication in Young's "Splitting the shifts".
Concatenate the intervals of lengths `x,y,a-x-y`, starting at shift
one. Use disjoint mask indices even for adjacent intervals. Their
union with the reversed shifts covers every nonzero shift exactly
once. `Columns.split` gives the selected groups and their separate
norms, allowing any fixed `B+j` indices per interval for `j >= 1`
by padding with zeros. In particular `j=B` gives Young's `6B`.
The same proof also gives this matrix lemma with `g=16^(3(B+1))`
by taking `j=1`. This does not check how changing `g` would affect
other parts of Young's paper.

### Division and tensor products

Put `t = G/2` and `w' = floor((v-1)/2)`. First divide `w'` by
`4gt`, then divide the remainder by `4g`. This gives

```
w' = c + 4gx + 4gty,    c < 4g,    x < t.
```

Since `w' <= v/2`, `u+v = 2gG(2a+1)` and `u >= 2gG^2`, we have
`w' + 4gt^2 <= 4gt(a+1)`. Thus `y+t <= a+1` and `x+y <= a`.
No positive lower bound on `v` is used. These are `digits` and `chooseWeight`.

For clarity, write `@` for the Kronecker product. Let `J` be the
skew matrix with top row `0,1` and bottom row `-1,0`. Let `W` be
the symmetric Walsh matrix of order two. Directly `JW = -WJ`.
At order `h=G/4` construct a skew weighing matrix `R` of weight
`c<h` anticommuting with the symmetric Sylvester matrix `S`.
Start with `0,1` at order one. To double order `n`, take
`I_2 @ R` and add `J @ S` if the next bit is set. These summands
are disjoint and anticommute. The latter adds weight `n`. Both
anticommute with the new mate `W @ S`. This proves `dyadic` by
induction. As in Young 2612.10047, Lemma 3.1(ii), take

```
Z = J @ J @ R,    Y0 = W @ I_2 @ I_h,    V = W @ W @ S.
```

The first is skew of weight `c`. It anticommutes with both symmetric
matrices, which commute and have weights `2,G`. With the two selected
mask groups form

```
T = I_(ge) @ Z + K_left @ Y0 + K_right @ V,    H0 = H @ V.
```

The identity uses the diagonal, which is zero in both skew matrices.
The rest of the supports are disjoint by the group lemma. Pairwise
anticommutation cancels every mixed term in the square, giving
weight `c + 4gx + 2gGy`. Each term anticommutes with `H0`. This
proves `Pair.assemble` and `Split.weigh`. The final reindexing in
`HasPair` gives integer matrices indexed by `Fin (g*e*G)`.

## Lean verification

The Lean archive of Verma arXiv:2612.27940, Section 5, pins Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. I checked the definitions
and proofs in `anc/lean/OddPart`. The original `Masks.nil` and
`Masks.gram` concern the full sum. `Finish.combine` gives an
amicable pair. I ported the seed checks and tensor recursion,
the cyclic calculation and the mask definitions. The separate
square calculation replaces the use of `combine`. The Lean kernel
checks the order 16 data using `decide +kernel`.

From `hadamard/verma` in the math repository, use the pinned
Lean 4.38.0-rc2 and Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the types and axioms. In `OddPart.Masks` the main
declarations are `K_gram_raw`, `K_gram`, `K_skew`, `K_anti_H`,
`K_anti`, `K_ternary`, `K_apart`, `H_symm`, `H_hadamard`, `K_empty`,
`K_full` and `term_swap`. I also checked `OddPart.families`, which
constructs the input family for every `r`. Each reported exactly
`propext`, `Classical.choice` and `Quot.sound`.

The same audit includes the interval, division and tensor steps.
A clean build passed without warnings. All 26 audited
declarations gave the same three axioms. The audit also instantiates
the empty Gram and the full skew sum by their definitions.

I compared all rows of the four seed matrices in `OddPart/Seed.lean`
with Verma arXiv:2612.27940, Table 3.1, and Young 2612.10047,
Section 3, Lemma 3.1. The Lean code reads the low bit first, so
reverse the 16 bits in each printed hexadecimal word of Young and
set the diagonal of `U` to zero. All 64 rows agreed. To repeat, put
the TeX source of Verma arXiv:2612.27940 at
`PAPERS/arxiv-2612.27940/main.tex` and that of Young 2612.10047 at
`PAPERS/2612.10047/hadamard-orders-eight.tex`, then run this command
from the same directory.

```sh
python3 -B check-seeds.py PAPERS
```

### Adapter for the packet library

The optional adapter `AfterYoung.lean` uses the definitions in
`ButsonTowers/ShortIntervalTheorem.lean` and
`ButsonTowers/ShortIntervalPacket.lean` from the ported after-Young
project. I checked this adapter separately against the built snapshot.
It takes the column colours from the transposed taps. The diagonal
entry of `Certificate.lags` uses `x.val < (x+k).val`, which removes
wraparound. Casting the extracted integer signs back to rationals
recovers the entries, so the two diagonal identities hold over the
integers. This proves `packetColumn` from `PacketAt`. The adapter
takes packet existence as a hypothesis.

I ran the adapter against the ported after-Young project and again
against the copy of the packet modules built for young-eight. Both
`packetColumn` and `young31ii` printed exactly the three axioms above.
To repeat, build a project on these same pins that compiles
`ButsonTowers.ShortIntervalTheorem`, then pass its directory:

```sh
./check-adapter.sh DIR
```

## Scope

I stopped at the proof of Lemma 3.1(ii) from `PacketAt`, the input
used by the multiples-of-eight project. Establishing a common packet
order for a range of lengths is separate from choosing weights.
The conference case of Lemma 3.1(i) is handled in that project's
`Eight/Skew.lean`. No script from the survey was needed for this
direction.
