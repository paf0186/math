# Near misses from skew Hadamard matrices

A skew Hadamard matrix gives a sign matrix whose distance to the nearest
Hadamard matrix is its order. Every row has a unique partner with nonzero
dot product. Orthogonality requires at least two changes per pair, and
changing the partner entry in each row attains this bound.

## Construction

Let K have order q, let T be its transpose and assume K + T = 2I.
The construction has order n = 4q. Each Gram error is 4P, where P
interchanges the two halves. Its squared Frobenius norm is therefore 16n.

The file `NearMiss/Family.lean` uses the following expanded blocks. Both
matrices have A in the two diagonal positions. The near miss X has B in
both off-diagonal positions and the witness Y has D there.

```text
A = [ K   K ]    B = [ T   K ]    D = [ -K   K ]
    [ T  -T ]        [ T  -K ]        [  T   T ]
```

For the description in terms of U and V, set C = K - I, U = diag(C,C)
and V = [[I,K],[T,-I]]. Then A = V + U and B = V - U. Replacing U by
diag(K,-T) and V by [[0,K],[T,0]] leaves A unchanged and replaces B by D.

Each of A, B and D is Hadamard. For X, the two mixed products
A B^T + B A^T and A^T B + B^T A are both 4I by (K + T)^2 = 4I and
KT = TK = qI. For Y, A D^T + D A^T vanishes. Finally B - D is
diag(2I,-2I), which gives exactly one change per row of X.

## Lean statements

The following results are in the namespace `NearMiss`.

| Result | Content |
| --- | --- |
| `familyX_sign`, `familyX_rowGram`, `familyX_colGram` | X has sign entries and both Gram errors equal 4P. |
| `halfSwap_ne`, `halfSwap_involutive` | The permutation is a fixed-point-free involution. |
| `familyX_rowDot`, `familyX_colDot` | For distinct indices the dot product is four at the partner and zero elsewhere. |
| `familyX_E`, `familyX_gramError` | Both definitions of the squared error give 16n. |
| `familyX_d_le` | Every Hadamard matrix is at distance at least n, by `abs_rowDot_le`. |
| `familyY_hadamard`, `familyXY_changed`, `familyXY_d`, `familyX_minDist` | Y is Hadamard, with one change per row and optimal distance n. |
| `IsSkewHadamard.double`, `exists_skew_pow` | Starting at [1], replacing K by [[K,K],[-T,T]] gives skew Hadamard matrices at every power of two. |
| `exists_family_pow` | Orders 2^(t+3) have examples with error 16n, minimum distance n and a witness. |

The algebra and distance proofs require no lower bound on q. The
rectangle result uses q >= 2 so that n >= 8. Both dot product lemmas
take the arguments `hK i j hij` and use `halfSwap q` as the partner.

## Verification

The project pins Lean v4.38.0-rc2 and Mathlib 3b556f8. From this
directory, use the cache command in README.md and then run

```sh
lake exe cache get Mathlib.Data.Matrix.Block Mathlib.Tactic.Abel
lake build NearMiss.Family
lake env lean FamilyAudit.lean
```

The audit prints the definitions and the types and axioms of the
public theorems.
