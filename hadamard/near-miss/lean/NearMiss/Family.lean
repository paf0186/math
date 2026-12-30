module

public import NearMiss.Bounds
public import NearMiss.Invariance
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel

/-! A skew Hadamard matrix of order q gives a sign matrix of order 4q.
The two Gram errors are four times the same permutation matrix. Changing
one entry in every row gives a nearest Hadamard matrix. -/

@[expose] public section
namespace NearMiss

open Finset

variable {m n q : Nat}

/-- A Hadamard matrix with skew-symmetric off-diagonal part and diagonal one. -/
def IsSkewHadamard (K : Mat q) : Prop :=
  And (IsHadamard K) (K + K.transpose = HSMul.hSMul (2 : Int) (1 : Mat q))

namespace Family

/-- Split a finite interval into its first and second halves. -/
def split (h : m = n + n) : Equiv (Fin m) (Sum (Fin n) (Fin n)) :=
  (finCongr h).trans finSumFinEquiv.symm

/-- Use ordinary finite indices for both levels of the block construction. -/
def block (h : m = n + n) (A B C D : Mat n) : Mat m :=
  (Matrix.fromBlocks A B C D).submatrix (split h) (split h)

section

variable (h : m = n + n) (A B C D W X Y Z : Mat n)

private theorem block_transpose :
    (block h A B C D).transpose =
      block h A.transpose C.transpose B.transpose D.transpose := by
  rw [block, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, block]

private theorem block_mul :
    block h A B C D * block h W X Y Z =
      block h (A * W + B * Y) (A * X + B * Z) (C * W + D * Y) (C * X + D * Z) := by
  unfold block
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

private theorem block_add :
    block h A B C D + block h W X Y Z =
      block h (A + W) (B + X) (C + Y) (D + Z) := by
  unfold block
  rw [<- Matrix.fromBlocks_add]
  rfl

private theorem block_zero : block h 0 0 0 0 = 0 := by
  rw [block, Matrix.fromBlocks_zero]
  rfl

private theorem block_smul (a : Int) :
    HSMul.hSMul a (block h A B C D) =
      block h (HSMul.hSMul a A) (HSMul.hSMul a B) (HSMul.hSMul a C) (HSMul.hSMul a D) := by
  unfold block
  rw [<- Matrix.fromBlocks_smul]
  rfl

private theorem block_scalar (a : Int) :
    block h (HSMul.hSMul a (1 : Mat n)) 0 0 (HSMul.hSMul a (1 : Mat n)) =
      HSMul.hSMul a (1 : Mat m) := by
  have hs := block_smul h 1 0 0 1 a
  rw [smul_zero, block, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv] at hs
  exact hs.symm

private theorem block_sign {A B C D : Mat n}
    (ha : IsSign A) (hb : IsSign B) (hc : IsSign C) (hd : IsSign D) :
    IsSign (block h A B C D) := by
  intro i j
  unfold block
  simp only [Matrix.submatrix_apply]
  cases split h i <;> cases split h j
  exact ha _ _
  exact hb _ _
  exact hc _ _
  exact hd _ _

private theorem sign_neg {A : Mat n} (ha : IsSign A) : IsSign (-A) := by
  intro i j
  rcases ha i j with e | e <;> simp [e]

end

/-- In the notation with complementary matrices U and V, this is V + U
for both the near miss and the exact witness. -/
def diagPart (K : Mat q) : Mat (2 * q) :=
  block (two_mul q) K K K.transpose (-K.transpose)

/-- V - U for the near miss, after using 2I - K = K.transpose. -/
def nearPart (K : Mat q) : Mat (2 * q) :=
  block (two_mul q) K.transpose K K.transpose (-K)

/-- V - U for the exact witness. -/
def exactPart (K : Mat q) : Mat (2 * q) :=
  block (two_mul q) (-K) K K.transpose K.transpose

end Family

open Family

def familyX (K : Mat q) : Mat (4 * q) :=
  block (by omega) (diagPart K) (nearPart K) (nearPart K) (diagPart K)

def familyY (K : Mat q) : Mat (4 * q) :=
  block (by omega) (diagPart K) (exactPart K) (exactPart K) (diagPart K)

def skewDouble (K : Mat q) : Mat (2 * q) :=
  block (two_mul q) K K (-K.transpose) K.transpose

/-- Pair the rows in the first half with the corresponding rows in the second. -/
def halfSwap (q : Nat) : Equiv.Perm (Fin (4 * q)) :=
  let e := split (show 4 * q = 2 * q + 2 * q by omega)
  (e.trans (Equiv.sumComm _ _)).trans e.symm

def halfSwapMatrix (q : Nat) : Mat (4 * q) :=
  Matrix.of fun i j => if j = halfSwap q i then 1 else 0

variable {K : Mat q}

theorem halfSwap_ne (q : Nat) (i : Fin (4 * q)) : Ne i (halfSwap q i) := by
  let e := split (show 4 * q = 2 * q + 2 * q by omega)
  change Ne i (e.symm (Sum.swap (e i)))
  rw [Ne, Equiv.eq_symm_apply]
  cases e i <;> simp

theorem halfSwap_involutive (q : Nat) : Function.Involutive (halfSwap q) := by
  let e := split (show 4 * q = 2 * q + 2 * q by omega)
  intro i
  change e.symm (Sum.swap (e (e.symm (Sum.swap (e i))))) = i
  simp

namespace Family

/-- Combining two orthogonal blocks of order n doubles their common weight. -/
private theorem twice_scalar (h : m = n + n) :
    HSMul.hSMul (n : Int) (1 : Mat n) + HSMul.hSMul (n : Int) (1 : Mat n) =
      HSMul.hSMul (m : Int) (1 : Mat n) := by
  rw [h, Nat.cast_add, add_smul]

private theorem diag_hadamard (hK : IsHadamard K) : IsHadamard (diagPart K) := by
  refine And.intro (block_sign (by omega) hK.1 hK.1 hK.1.transpose
    (sign_neg hK.1.transpose)) ?_
  simp only [diagPart, block_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
    block_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_neg_cancel, hK.2,
    hK.transpose_mul, twice_scalar (two_mul q), block_scalar]

private theorem near_hadamard (hK : IsHadamard K) : IsHadamard (nearPart K) := by
  refine And.intro (block_sign (by omega) hK.1.transpose hK.1 hK.1.transpose
    (sign_neg hK.1)) ?_
  simp only [nearPart, block_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
    block_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hK.2, hK.transpose_mul,
    add_neg_cancel, twice_scalar (two_mul q), block_scalar]

private theorem exact_hadamard (hK : IsHadamard K) : IsHadamard (exactPart K) := by
  refine And.intro (block_sign (by omega) (sign_neg hK.1) hK.1 hK.1.transpose
    hK.1.transpose) ?_
  simp only [exactPart, block_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
    block_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_add_cancel, hK.2,
    hK.transpose_mul, twice_scalar (two_mul q), block_scalar]

/-- Squaring the skew identity gives both diagonal blocks of the mixed
product for the near miss. -/
private theorem skew_square (hK : IsSkewHadamard K) :
    K * K + K * K.transpose + (K.transpose * K + K.transpose * K.transpose) =
      HSMul.hSMul (4 : Int) (1 : Mat q) := by
  rw [<- Matrix.mul_add, <- Matrix.mul_add, <- Matrix.add_mul, hK.2,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  rfl

private theorem near_cross (hK : IsSkewHadamard K) :
    diagPart K * (nearPart K).transpose + nearPart K * (diagPart K).transpose =
      HSMul.hSMul (4 : Int) (1 : Mat (2 * q)) := by
  have hs := skew_square hK
  rw [hK.1.2, hK.1.transpose_mul] at hs
  simp only [diagPart, nearPart, block_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, block_mul, block_add, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, hK.1.2, hK.1.transpose_mul]
  rw [<- block_scalar (two_mul q) 4, <- hs]
  congr 1 <;> abel

private theorem near_cross_col (hK : IsSkewHadamard K) :
    (diagPart K).transpose * nearPart K + (nearPart K).transpose * diagPart K =
      HSMul.hSMul (4 : Int) (1 : Mat (2 * q)) := by
  have hs := skew_square hK
  rw [hK.1.2, hK.1.transpose_mul] at hs
  simp only [diagPart, nearPart, block_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, block_mul, block_add, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, hK.1.2, hK.1.transpose_mul]
  rw [<- block_scalar (two_mul q) 4, <- hs]
  congr 1 <;> abel

private theorem exact_cross (K : Mat q) :
    diagPart K * (exactPart K).transpose + exactPart K * (diagPart K).transpose = 0 := by
  simp only [diagPart, exactPart, block_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, block_mul, block_add, Matrix.neg_mul,
    Matrix.mul_neg]
  rw [<- block_zero (two_mul q)]
  congr 1 <;> abel

/-- For an array with equal diagonal blocks and equal off-diagonal blocks,
only the mixed product contributes to the Gram error. -/
private theorem block_error (h : m = n + n) {A B : Mat n}
    (ha : IsHadamard A) (hb : IsHadamard B) :
    block h A B B A * (block h A B B A).transpose - HSMul.hSMul (m : Int) (1 : Mat m) =
      block h 0 (A * B.transpose + B * A.transpose)
        (A * B.transpose + B * A.transpose) 0 := by
  rw [sub_eq_iff_eq_add', block_transpose, block_mul, ha.2, hb.2, twice_scalar h,
    <- block_scalar h (m : Int), block_add, add_comm (B * A.transpose)]
  simp only [add_zero, zero_add]

private theorem error_eq_swap (q : Nat) :
    block (show 4 * q = 2 * q + 2 * q by omega) 0
      (HSMul.hSMul (4 : Int) (1 : Mat (2 * q)))
      (HSMul.hSMul (4 : Int) (1 : Mat (2 * q))) 0 =
    HSMul.hSMul (4 : Int) (halfSwapMatrix q) := by
  let e := split (show 4 * q = 2 * q + 2 * q by omega)
  have hs : halfSwapMatrix q = block (show 4 * q = 2 * q + 2 * q by omega) 0 1 1 0 := by
    apply Matrix.ext
    intro i j
    change (if j = e.symm (Sum.swap (e i)) then (1 : Int) else 0) =
      Matrix.fromBlocks (0 : Mat (2 * q)) 1 1 0 (e i) (e j)
    simp only [Equiv.eq_symm_apply]
    cases e i <;> cases e j <;> simp [Matrix.one_apply, eq_comm]
  rw [hs, block_smul, smul_zero]

end Family

theorem familyX_sign (hK : IsSkewHadamard K) : IsSign (familyX K) := by
  have ha := (diag_hadamard hK.1).1
  have hb := (near_hadamard hK.1).1
  exact block_sign (by omega) ha hb hb ha

theorem familyX_rowGram (hK : IsSkewHadamard K) :
    familyX K * (familyX K).transpose - HSMul.hSMul ((4 * q : Nat) : Int) (1 : Mat (4 * q)) =
      HSMul.hSMul (4 : Int) (halfSwapMatrix q) := by
  rw [familyX, block_error _ (diag_hadamard hK.1) (near_hadamard hK.1),
    near_cross hK, error_eq_swap]

theorem familyX_colGram (hK : IsSkewHadamard K) :
    (familyX K).transpose * familyX K - HSMul.hSMul ((4 * q : Nat) : Int) (1 : Mat (4 * q)) =
      HSMul.hSMul (4 : Int) (halfSwapMatrix q) := by
  have h := block_error (show 4 * q = 2 * q + 2 * q by omega)
    (diag_hadamard hK.1).transpose (near_hadamard hK.1).transpose
  rw [<- block_transpose] at h
  simp only [Matrix.transpose_transpose, near_cross_col hK, error_eq_swap] at h
  exact h

theorem familyY_hadamard (hK : IsSkewHadamard K) : IsHadamard (familyY K) := by
  have ha := diag_hadamard hK.1
  have hb := exact_hadamard hK.1
  refine And.intro (block_sign (by omega) ha.1 hb.1 hb.1 ha.1) (sub_eq_zero.mp ?_)
  rw [familyY, block_error _ ha hb, exact_cross, block_zero]

/-- Each row has just one nonzero off-diagonal dot product. -/
theorem familyX_rowDot (hK : IsSkewHadamard K) (i j : Fin (4 * q)) (hij : Ne i j) :
    rowDot (familyX K) i j = if j = halfSwap q i then 4 else 0 := by
  rw [rowDot_eq_mul, sub_eq_iff_eq_add.mp (familyX_rowGram hK)]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
  simp [halfSwapMatrix, mul_ite]

theorem familyX_colDot (hK : IsSkewHadamard K) (i j : Fin (4 * q)) (hij : Ne i j) :
    rowDot (familyX K).transpose i j = if j = halfSwap q i then 4 else 0 := by
  rw [rowDot_eq_mul, Matrix.transpose_transpose, sub_eq_iff_eq_add.mp (familyX_colGram hK)]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
  simp [halfSwapMatrix, mul_ite]

theorem familyX_E (hK : IsSkewHadamard K) :
    E (familyX K) = 16 * ((4 * q : Nat) : Int) := by
  rw [E_eq_gramError (familyX_sign hK)]
  unfold gramError
  rw [familyX_rowGram hK]
  simp [halfSwapMatrix, mul_ite, ite_pow, mul_comm]

theorem familyX_gramError (hK : IsSkewHadamard K) :
    gramError (familyX K) = 16 * ((4 * q : Nat) : Int) := by
  rw [<- E_eq_gramError (familyX_sign hK), familyX_E hK]

/-- Sum the two-row lower bound over the matching. The sum over partners
is another copy of the total distance. -/
theorem familyX_d_le (hK : IsSkewHadamard K) {H : Mat (4 * q)} (hH : IsHadamard H) :
    ((4 * q : Nat) : Int) <= d (familyX K) H := by
  have hp (i : Fin (4 * q)) :
      2 <= k (familyX K) H i + k (familyX K) H (halfSwap q i) := by
    have hb := abs_rowDot_le (familyX_sign hK) hH (halfSwap_ne q i)
    rw [familyX_rowDot hK _ _ (halfSwap_ne q i), ite_eq_left rfl,
      abs_of_nonneg (by decide : (0 : Int) <= 4)] at hb
    omega
  have hs := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib,
    Equiv.sum_comp (halfSwap q) (k (familyX K) H)] at hs
  change ((4 * q : Nat) : Int) <= univ.sum (fun i => k (familyX K) H i)
  omega

private theorem parts_differ (hK : IsSkewHadamard K) (i j : Fin (2 * q)) :
    Iff (Ne (nearPart K i j) (exactPart K i j)) (j = i) := by
  have hs (a b : Fin q) : Iff (Ne (K b a) (-K a b)) (b = a) := by
    have he := congrArg (fun M : Mat q => M a b) hK.2
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply] at he
    split at he <;> omega
  have ht (a b : Fin q) : Iff (Ne (-K a b) (K b a)) (b = a) := ne_comm.trans (hs a b)
  let e := split (two_mul q)
  change Iff (Ne (Matrix.fromBlocks K.transpose K K.transpose (-K) (e i) (e j))
    (Matrix.fromBlocks (-K) K K.transpose K.transpose (e i) (e j))) (j = i)
  rw [<- e.injective.eq_iff]
  cases e i <;> cases e j <;> simp [hs, ht]

/-- The explicit witness changes exactly the partner column in each row. -/
theorem familyXY_changed (hK : IsSkewHadamard K) (i : Fin (4 * q)) :
    changed (familyX K) (familyY K) i = {halfSwap q i} := by
  let e := split (show 4 * q = 2 * q + 2 * q by omega)
  ext j
  simp only [changed, mem_filter, mem_univ, true_and, mem_singleton]
  change Iff (Ne (Matrix.fromBlocks (diagPart K) (nearPart K) (nearPart K) (diagPart K)
    (e i) (e j)) (Matrix.fromBlocks (diagPart K) (exactPart K) (exactPart K) (diagPart K)
    (e i) (e j))) (j = e.symm (Sum.swap (e i)))
  rw [Equiv.eq_symm_apply]
  cases e i <;> cases e j <;> simp [parts_differ hK]

theorem familyXY_d (hK : IsSkewHadamard K) :
    d (familyX K) (familyY K) = ((4 * q : Nat) : Int) := by
  unfold d
  have hc (i : Fin (4 * q)) : k (familyX K) (familyY K) i = 1 := by
    simp [k, familyXY_changed hK]
  simp [show k (familyX K) (familyY K) = fun _ => 1 from funext hc]

theorem familyX_minDist (hK : IsSkewHadamard K) :
    minDist (familyX K) = ((4 * q : Nat) : Int) := by
  have hY := familyY_hadamard hK
  have hmin := minDist_spec (familyX K) (Exists.intro _ hY)
  apply le_antisymm (hmin.2 (Exists.intro _ (And.intro hY (familyXY_d hK))))
  cases hmin.1 with
  | intro H hH =>
    rw [<- hH.2]
    exact familyX_d_le hK hH.1

/-- Doubling preserves the skew condition as well as row orthogonality. -/
theorem IsSkewHadamard.double (hK : IsSkewHadamard K) :
    IsSkewHadamard (skewDouble K) := by
  have h := hK.1.1
  refine And.intro (And.intro (block_sign (by omega) h h (sign_neg h.transpose)
    h.transpose) ?_) ?_
  . simp only [skewDouble, block_transpose, Matrix.transpose_neg,
      Matrix.transpose_transpose, block_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, neg_add_cancel, hK.1.2, hK.1.transpose_mul,
      twice_scalar (two_mul q), block_scalar]
  . rw [skewDouble, block_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
      block_add, add_neg_cancel, neg_add_cancel, add_comm K.transpose, hK.2, block_scalar]

/-- Starting with the order one identity gives all powers of two. -/
theorem exists_skew_pow (t : Nat) : Exists (fun K : Mat (2 ^ t) => IsSkewHadamard K) := by
  induction t with
  | zero =>
    rw [pow_zero]
    refine Exists.intro (1 : Mat 1) (And.intro (And.intro ?_ ?_) ?_)
    . intro i j
      rw [Subsingleton.elim i j]
      exact Or.inl (Matrix.one_apply_eq _)
    . simp
    . rw [Matrix.transpose_one, two_smul]
  | succ t ih =>
    rw [Nat.pow_succ']
    cases ih with
    | intro K hK => exact Exists.intro (skewDouble K) hK.double

/-- For every power of two from eight onwards the minimum distance equals
the order, and an explicit comparison matrix attains it. -/
theorem exists_family_pow (t : Nat) :
    let n := 2 ^ (t + 3)
    Exists fun X : Mat n =>
      And (IsSign X) (And (E X = 16 * (n : Int)) (And (minDist X = (n : Int))
        (Exists fun Y : Mat n => And (IsHadamard Y) (d X Y = (n : Int))))) := by
  dsimp only
  rw [show 2 ^ (t + 3) = 4 * 2 ^ (t + 1) from by
    rw [show t + 3 = t + 1 + 2 from rfl, pow_add, Nat.mul_comm,
      show (2 : Nat) ^ 2 = 4 by decide]]
  cases exists_skew_pow (t + 1) with
  | intro K hK =>
    exact Exists.intro (familyX K) (And.intro (familyX_sign hK)
      (And.intro (familyX_E hK) (And.intro (familyX_minDist hK)
        (Exists.intro (familyY K) (And.intro (familyY_hadamard hK) (familyXY_d hK))))))

end NearMiss
