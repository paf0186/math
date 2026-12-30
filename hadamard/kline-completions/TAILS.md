# Tail rounding and lower bounds

The surplus rows in the proposed completion force Gram error on the scale of
its upper bound when the surplus is comparable to Kline's width window. This
holds for any tails and any surplus patterns once the first half-block patterns
form a full orthogonal basis. Kline's parity test and the core spectrum give a
smaller lower bound that applies to every appended row.

Write `n` for the base length, which Kline calls `w` in Hexagon 2612.07897v1,
Sections 3 to 5. Thus `n = th + d`, `d = s_0 + s_1`, `t = 4P`, and the seed
is `A = [S | P_0 (x) v_0 | P_1 (x) v_1]`. Put `lambda_j = n - t s_j` and
`r = d - 2h`. The core subspace `V` has dimension `2h` and orthonormal basis
`e_i (x) v_j / sqrt(t)`. A half-block core belongs to `V`. Its coefficient
vectors `a_j` in the unnormalized basis take values in `{0,1,-1}`, with
exactly one nonzero coefficient per block. The block Gram identities and the
integral matrices `T_j` are those in Hexagon 2612.07897v1, Sections 2 and 5. In
particular, `S` preserves `V` and its orthogonal complement, and its restriction
to mode `j` is `2 T_j`. Both Gram products of `S` equal
`n I - t U diag(s_j) U^T`, where `U` is the matrix of this basis. Indeed `S`
commutes with this Gram matrix and is invertible. This identity also appears
in Hexagon 2612.07927v1, Section 2.

## The projected distance

Suppress the mode index and use `s` for its width. For `P P^T = s I`, put
`Pi = P^T P / s`. It is symmetric and idempotent. For a given target `w`, put
`y_star = P^T w / s`, so that `P y_star = w`. The identity

```
||P y - w||^2 = s ||Pi y - y_star||^2
```

holds for every real `y`. It follows by applying `P^T` to the residual and
using `P P^T = s I`. Minimizing over signs is exactly distance to the finite
set of projected signs. The target norm for `w = -2 T_j a_j` is
`||y_star||^2 = lambda_j ||a_j||^2 / s_j`.

Coordinatewise nearest-sign rounding minimizes `||y - y_star||`, which bounds the
projected distance from above by contractivity of `Pi`. For the smallest nonempty width divisible by
four, take `P = (1,1,1,1)` and `w = 2`. The target is constant `1/2`, and its
nearest sign vector has image `4` under `P`. Three plus signs and one minus
sign have image `2`, so the optimal projected distance is zero.

The norm estimate leaves a gap in the rounding argument. Put `N = n/(t+2)` and
`Delta = n/t^2`, the window parameters from Hexagon 2612.07897v1, Section 3. If
`u_j = s_j - N`, then

```
lambda_j / s_j = 2 - (t+2) u_j / (N+u_j).
```

At `u_j = (1/4 + o(1)) Delta` this ratio tends to `7/4`. A balanced pattern
has `||a_j||^2 = h/2`, so the ratio of its target squared norm to the squared
norm of a sign tail tends to `7/8` in this case. Even when the squared norms
are close, coordinatewise rounding depends on the magnitudes of the target
entries. Controlling inner products between the chosen tails is another
requirement for a low Gram error.

## Surplus cores

Let the completion have a full orthogonal first bank of `2h` half-block sign
cores, followed by `r` surplus half-block sign cores. All these cores have
squared norm `L = th`. In `V` coordinates the first bank therefore contributes
`L I` to the core column Gram matrix. Let `B` be the matrix of surplus cores
in the same coordinates and put `rho_j = s_j - h`. The sum of the two `rho_j`
is `r` and each is nonnegative. The principal core block of the column Gram
defect is

```
U (B^T B - D) U^T,        D = t diag(rho_j).
```

Its squared Frobenius norm equals `||B^T B - D||_F^2`. The diagonal of
`B B^T` is constant `L`, so `||B^T B||_F^2 = ||B B^T||_F^2 >= r L^2`.
Also `tr(B^T B D) <= tr(B^T B) t max_j rho_j = r L t max_j rho_j`.
Expansion gives the bound

```
E >= r (th)^2 (1 - 2 max_j rho_j / h)
  >= r (th)^2 (1 - 2r / h).
```

The row and column Gram defects have the same squared Frobenius norm for a
square completion, by expanding each norm and using cyclicity of trace. The
bound uses only the principal block in the column Gram defect. For a repeated
surplus pattern, its pair with the original has inner product at least `th-d`
when `th >= d`, since its core inner product is `th`. Repeating `r` distinct
patterns therefore also yields `2r(th-d)^2` in the ordered new row energy.

The widths in Hexagon 2612.07897v1, Section 4, satisfy `0 <= u_j <= Delta/4` and
`r = (1+2/t)(u_0+u_1)`. The `s_1` choices have spacing `4tK`, with
`Delta/(tK)` tending to infinity, so some have `u_1 >= Delta/8`. On those
choices `r` is of order `Delta` and `r/h` tends to zero. The bound is then
of order `n^3/t^2`, and is at least of order `n^{7/3}` in Kline's prime
ranges. This gives an obstruction to improving the exponent by tail choice
uniformly over Kline's arrays with the prescribed orthogonal first bank. At
all these widths `s_0 > N` and `s_1 >= N`, so `h < N`. Section 4 gives `g | s_1`. Also
`h = 2qg^2` by Young (Hexagon 2612.00752v1, Section 6) and Kline
(Hexagon 2612.07927v1, Section 2). Hence
`s_1 - h >= g` and the same bound gives at least order `g n^2` even at small
surplus. How much further rounding can go at those widths with mixed patterns
remains open.

## Parity and separated modes

For one mode write `q = T_j a_j` and `p = P_j y_j`. By the sign and width
hypotheses in Hexagon 2612.07897v1, Section 5, all entries of `p` have the same even
residue modulo four, say `2c`. The mode residual `2q+p` has a forced nonzero
residue wherever `q_i+c` is odd. Its squared norm is at least four times
this count, and hence at least four times the Hamming distance of `q mod 2`
from the two constant vectors. This minimum is at most `h/2`, and for a fixed
`c` each mismatched coordinate can contribute as little as four under the
congruence alone. The congruences can therefore directly charge at most
`8th` to the sum of the two mode energies of one row.

Kline's odd Gram condition makes `T_j mod 2` invertible and fixes the constant
vectors. If the core uses both modes, the support of each `a_j` is mixed.
Each mode then costs at least four, so `||Az||^2 >= 8t` for every sign tail.

If one mode occupies all blocks, its target norm is `sqrt(h lambda_j)`,
while `||P_j y_j|| <= s_j`. The bounds in Hexagon 2612.07897v1, Section 5, `h >= 61N/64`,
`lambda_j >= 13N/8`, and `s_j <= 35N/32` imply
`sqrt(h lambda_j) - s_j >= N/8`. The reverse triangle inequality gives
`||Az||^2 >= t N^2 / 64` for this row. A bank of `2h` such rows therefore
contributes at least `th N^2 / 16` to the ordered seed versus new row energy,
regardless of the surplus. This gives the exponent `7/3` even when `r` is
small for the separated construction.

These row bounds also give a weaker unconditional lower bound for sign
completions of the base arrays. Decompose the core into `V` and its orthogonal
complement. The seed response on the complement is `S x_perp` with squared
norm `n ||x_perp||^2`. If a half of size `b=t/2` is nonconstant and contains
`k` minus signs, its centered squared norm is `4 k(b-k)/b`, at least two.
Such a row costs at least `2n` in the seed response. For `h >= 4` and
`N^2 >= 512` the mixed, separated, and nonconstant cases all cost at least
`8t` per row. Every sign completion then has `E >= 16td`, of order `n`.
The direct parity contribution is bounded above on the scale of `t h d`.

For the Walsh tensor construction of Hexagon 2612.07897v1, Section 5, a product
completion has error multiplied by `D^3` when tensored with the Walsh matrix
of order `D`. The lower bound for arbitrary appended rows scales the same way.
A sign row reshaped as a matrix `Z` contributes
`D ||A Z||_F^2`, a sum over its `D` sign columns. There are `Dd` appended rows.

## Lean

[TailBounds.lean](Completions/TailBounds.lean) proves the projected
distance identity, the general norm formula `tailLift_norm_div` and
the rounding upper bound. For the target with `w = -2 T_j a_j`,
[`mode_target_norm`](Completions/TailSpecialization.lean#L13-L19)
gives the specialized squared norm `lambda_j ||a_j||^2 / s_j`.

The Frobenius lower bound for the surplus core block and the per-mode
parity estimate are in `TailBounds.lean`. The parity proof imports the
residue and mixed support lemmas from Kline's `PartialHad.Criterion`.
[Audit.lean](Audit.lean) includes both the general and specialized
identities. The deductions for arbitrary completed arrays from the
parity and centered sign estimates are on paper only.
