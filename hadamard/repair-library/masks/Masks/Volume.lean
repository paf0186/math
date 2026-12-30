import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith

/-! Weights of actual row sets of a matrix with orthonormal columns. -/

namespace Masks

noncomputable section

open Matrix

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- For a maximal row set this Gram determinant is the square of the corresponding minor. -/
def volumeWeight (B : Matrix m k Real) (I : Finset m) : Real :=
  ((B * B.transpose).submatrix (Subtype.val : I -> m) (Subtype.val : I -> m)).det

omit [Fintype m] [DecidableEq k] in
theorem volumeWeight_eq_sq (B : Matrix m k Real) (I : Finset m) (e : Equiv I k) :
    volumeWeight B I = (B.submatrix Subtype.val e).det ^ 2 := by
  let A : Matrix I I Real := B.submatrix Subtype.val e
  have h : (B * B.transpose).submatrix (Subtype.val : I -> m) Subtype.val =
      A * A.transpose := by
    simpa only [A, Matrix.transpose_submatrix] using
      (Matrix.submatrix_mul_equiv B B.transpose Subtype.val e Subtype.val).symm
  rw [volumeWeight, h, Matrix.det_mul, Matrix.det_transpose, pow_two]

/-- The Gram case of Cauchy-Binet follows by comparing the coefficient of the
column dimension on each side of the Weinstein-Aronszajn identity. -/
theorem sum_volumeWeight (B : Matrix m k Real) :
    (Finset.univ.powersetCard (Fintype.card k)).sum (volumeWeight B) =
      (B.transpose * B).det := by
  let X : Polynomial Real := Polynomial.X
  let C : RingHom Real (Polynomial Real) := Polynomial.C
  have h : (1 + HSMul.hSMul X ((B * B.transpose).map C)).det =
      (1 + HSMul.hSMul X ((B.transpose * B).map C)).det := by
    calc
      _ = (1 + HSMul.hSMul X (B.map C) * B.transpose.map C).det := by
        rw [Matrix.smul_mul, Matrix.map_mul]
      _ = (1 + B.transpose.map C * HSMul.hSMul X (B.map C)).det :=
        Matrix.det_one_add_mul_comm _ _
      _ = _ := by rw [Matrix.mul_smul, Matrix.map_mul]
  have h' := congrArg (fun p : Polynomial Real => p.coeff (Fintype.card k)) h
  change ((1 : Matrix m m (Polynomial Real)) +
      HSMul.hSMul (Polynomial.X : Polynomial Real) ((B * B.transpose).map Polynomial.C)).det.coeff _ =
    ((1 : Matrix k k (Polynomial Real)) +
      HSMul.hSMul (Polynomial.X : Polynomial Real) ((B.transpose * B).map Polynomial.C)).det.coeff _ at h'
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors] at h'
  have hAll : (Finset.univ : Finset k).powersetCard (Fintype.card k) = {Finset.univ} := by
    rw [<- Finset.card_univ, Finset.powersetCard_self]
  rw [hAll, Finset.sum_singleton] at h'
  let e : Equiv {x : k // Membership.mem (Finset.univ : Finset k) x} k :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  exact h'.trans (Matrix.det_submatrix_equiv_self e (B.transpose * B))

omit [Fintype k] [DecidableEq k] in
private theorem erase_row_gram (B : Matrix m k Real) (i : m) :
    (B.updateRow i 0).transpose * B.updateRow i 0 =
      B.transpose * B - replicateCol Unit (B i) * replicateRow Unit (B i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_unit, one_nsmul]
  have hDiff : (Finset.univ : Finset m).sum (fun j =>
      B j a * B j b - B.updateRow i 0 j a * B.updateRow i 0 j b) = B i a * B i b := by
    rw [Finset.sum_eq_single i]
    all_goals simp_all [Matrix.updateRow_ne]
  rw [Finset.sum_sub_distrib] at hDiff
  linarith

omit [Fintype m] [DecidableEq k] in
private theorem volumeWeight_erase_row (B : Matrix m k Real) (I : Finset m) (i : m) :
    volumeWeight (B.updateRow i 0) I =
      if Membership.mem I i then 0 else volumeWeight B I := by
  by_cases hi : Membership.mem I i
  case pos =>
    rw [ite_eq_left hi, volumeWeight]
    apply Matrix.det_eq_zero_of_row_eq_zero (Subtype.mk i hi)
    intro j
    simp [Matrix.mul_apply]
  case neg =>
    rw [ite_eq_right hi, volumeWeight, volumeWeight]
    congr 1
    ext a b
    have ha : Ne a.val i := fun e => hi (by rw [<- e]; exact a.property)
    have hb : Ne b.val i := fun e => hi (by rw [<- e]; exact b.property)
    simp [Matrix.mul_apply, Matrix.updateRow_ne, ha, hb]

/-- Under the weights of maximal row sets, the mass of sets containing `i`
is the `i`th diagonal entry of the column space projection. -/
theorem sum_volumeWeight_containing (B : Matrix m k Real) (hB : B.transpose * B = 1) (i : m) :
    ((Finset.univ.powersetCard (Fintype.card k)).filter (fun I => Membership.mem I i)).sum
      (volumeWeight B) = (Finset.univ : Finset k).sum (fun j => B i j ^ 2) := by
  let S := (Finset.univ : Finset m).powersetCard (Fintype.card k)
  have hTotal : S.sum (volumeWeight B) = 1 := by
    dsimp only [S]
    rw [sum_volumeWeight, hB, Matrix.det_one]
  have hWithout : (S.filter (fun I => Not (Membership.mem I i))).sum (volumeWeight B) =
      1 - (Finset.univ : Finset k).sum (fun j => B i j ^ 2) := by
    rw [Finset.sum_filter]
    simp_rw [ite_not, <- volumeWeight_erase_row]
    dsimp only [S]
    rw [sum_volumeWeight, erase_row_gram, hB, Matrix.det_one_sub_mul_comm]
    simp [Matrix.det_unique, Matrix.mul_apply, pow_two]
  have hSplit := Finset.sum_filter_add_sum_filter_not S (fun I => Membership.mem I i)
    (volumeWeight B)
  rw [hWithout, hTotal] at hSplit
  exact (eq_sub_of_add_eq hSplit).trans (sub_sub_cancel _ _)

/-- Some positive weight row set costs at most the sum of the costs weighted by
projection diagonals. -/
theorem exists_light_volume_basis (B : Matrix m k Real) (hB : B.transpose * B = 1)
    (cost : m -> Real) :
    exists I : Finset m, I.card = Fintype.card k /\ 0 < volumeWeight B I /\
      I.sum cost <= Finset.univ.sum (fun i => cost i * Finset.univ.sum (fun j => B i j ^ 2)) := by
  classical
  let S := (Finset.univ : Finset m).powersetCard (Fintype.card k)
  let bound := Finset.univ.sum (fun i => cost i * Finset.univ.sum (fun j => B i j ^ 2))
  have hTotal : S.sum (volumeWeight B) = 1 := by
    dsimp only [S]
    rw [sum_volumeWeight, hB, Matrix.det_one]
  have hNonneg (I : Finset m) (hI : Membership.mem S I) : 0 <= volumeWeight B I := by
    let e : Equiv I k := Fintype.equivOfCardEq ((Fintype.card_coe I).trans
      (Finset.mem_powersetCard.mp hI).2)
    rw [volumeWeight_eq_sq B I e]
    exact sq_nonneg _
  have hAverage : S.sum (fun I => volumeWeight B I * I.sum cost) = bound := by
    calc
      _ = S.sum (fun I => Finset.univ.sum (fun i =>
          if Membership.mem I i then volumeWeight B I * cost i else 0)) := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [Finset.mul_sum, <- Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = bound := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [<- Finset.sum_filter, <- Finset.sum_mul]
        rw [show (S.filter (fun I => Membership.mem I i)).sum (volumeWeight B) = _
          from sum_volumeWeight_containing B hB i, mul_comm]
  by_contra hn
  push Not at hn
  have hExists : exists I, Membership.mem S I /\ 0 < volumeWeight B I := by
    by_contra h
    push Not at h
    have hz : S.sum (volumeWeight B) = 0 :=
      Finset.sum_eq_zero (fun I hI => le_antisymm (h I hI) (hNonneg I hI))
    linarith
  cases hExists with
  | intro I hi =>
    have hMem := hi.1
    have hPos := hi.2
    have hLt : S.sum (fun J => volumeWeight B J * bound) <
        S.sum (fun J => volumeWeight B J * J.sum cost) := by
      have hWeak (J : Finset m) (hJ : Membership.mem S J) :
          volumeWeight B J * bound <= volumeWeight B J * J.sum cost := by
        by_cases hz : volumeWeight B J = 0
        case pos => simp [hz]
        case neg =>
          have hp := lt_of_le_of_ne (hNonneg J hJ) (Ne.symm hz)
          exact mul_le_mul_of_nonneg_left (le_of_lt (hn J (Finset.mem_powersetCard.mp hJ).2 hp))
            (hNonneg J hJ)
      have hStrict := mul_lt_mul_of_pos_left (hn I (Finset.mem_powersetCard.mp hMem).2 hPos) hPos
      exact Finset.sum_lt_sum hWeak (Exists.intro I (And.intro hMem hStrict))
    rw [<- Finset.sum_mul, hTotal, one_mul, hAverage] at hLt
    exact (lt_irrefl _ hLt)

end

end Masks
