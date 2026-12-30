import WholeLines.SampledFrame

/-! Quadratic form and eigenvalue bounds for a principal Gram block. -/

open Finset Matrix

namespace WholeLines

section RealMatrices

variable {J K : Type*} [Fintype J] [Fintype K]

def lengthSq (x : J → ℝ) : ℝ := ∑ a, (x a)^2

theorem length_sq_nonneg (x : J → ℝ) : 0 ≤ lengthSq x :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem length_sq_pos {x : J → ℝ} (hx : x ≠ 0) : 0 < lengthSq x := by
  by_contra! h
  apply hx
  funext a
  have ha : (x a)^2 ≤ lengthSq x := single_le_sum (fun b _ => sq_nonneg (x b)) (mem_univ a)
  change x a = 0
  nlinarith

theorem dot_self_eq_length_sq (x : J → ℝ) : x ⬝ᵥ x = lengthSq x := by
  simp [dotProduct, lengthSq, pow_two]

def frobeniusSq (M : Matrix J K ℝ) : ℝ := ∑ a, ∑ b, (M a b)^2

theorem mulvec_length_sq_le (M : Matrix J K ℝ) (x : K → ℝ) :
    lengthSq (M *ᵥ x) ≤ frobeniusSq M * lengthSq x := by
  unfold lengthSq frobeniusSq
  rw [sum_mul]
  exact sum_le_sum (fun a _ => sum_mul_sq_le_sq_mul_sq univ (M a) x)

theorem quadratic_abs_le_frobenius (M : Matrix J J ℝ) (x : J → ℝ)
    {f : ℝ} (hf : 0 ≤ f) (hM : frobeniusSq M ≤ f^2) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ f * lengthSq x := by
  have hsq := sum_mul_sq_le_sq_mul_sq univ x (M *ᵥ x)
  change (x ⬝ᵥ (M *ᵥ x))^2 ≤ lengthSq x * lengthSq (M *ᵥ x) at hsq
  apply abs_le_of_sq_le_sq _ (mul_nonneg hf (length_sq_nonneg x))
  calc
    _ ≤ lengthSq x * (frobeniusSq M * lengthSq x) :=
      hsq.trans (mul_le_mul_of_nonneg_left (mulvec_length_sq_le M x) (length_sq_nonneg x))
    _ ≤ lengthSq x * (f^2 * lengthSq x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (length_sq_nonneg x))
        (length_sq_nonneg x)
    _ = _ := by ring

variable [DecidableEq J]

/-- The entries outside the diagonal. -/
def offDiagonal (M : Matrix J J ℝ) : Matrix J J ℝ :=
  fun a b => if a = b then 0 else M a b

omit [Fintype J] in
theorem diagonal_off_diagonal (M : Matrix J J ℝ) :
    M = Matrix.diagonal (fun a => M a a) + offDiagonal M := by
  ext a b
  by_cases e : a = b
  · subst b
    simp [offDiagonal]
  · simp [offDiagonal, e]

/-- A bound for the Gram quadratic form on vectors supported on V. -/
theorem gram_quadratic_lower_bound (M : Matrix J J ℝ) (hs : M.transpose = M)
    (V : Finset J) {d f t : ℝ} (hf : 0 ≤ f) (ht : 0 ≤ t)
    (hdiag : ∀ a ∈ V, (M * M) a a ≤ d)
    (hoff : frobeniusSq (offDiagonal (M * M)) ≤ f^2)
    (hdf : d + f ≤ t^2) (x : J → ℝ) (hx : ∀ a ∉ V, x a = 0) :
    (1 - t) * lengthSq x ≤ x ⬝ᵥ ((1 + M) *ᵥ x) := by
  let N := M * M
  have hdiag' : x ⬝ᵥ (Matrix.diagonal (fun a => N a a) *ᵥ x) ≤ d * lengthSq x := by
    unfold dotProduct lengthSq
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rw [Matrix.mulVec_diagonal]
    by_cases ha : a ∈ V
    · nlinarith [mul_le_mul_of_nonneg_right (hdiag a ha) (sq_nonneg (x a))]
    · simp [hx a ha]
  have hsq : lengthSq (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x) := by
    rw [← dot_self_eq_length_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs,
      Matrix.mulVec_mulVec, dotProduct_comm]
  have hN : x ⬝ᵥ (N *ᵥ x) ≤ (d + f) * lengthSq x := by
    have hO := (abs_le.mp (quadratic_abs_le_frobenius (offDiagonal N) x hf hoff)).2
    conv_lhs =>
      rw [diagonal_off_diagonal N, Matrix.add_mulVec, dotProduct_add]
    linarith
  have hcs := sum_mul_sq_le_sq_mul_sq univ x (M *ᵥ x)
  change (x ⬝ᵥ (M *ᵥ x))^2 ≤ lengthSq x * lengthSq (M *ᵥ x) at hcs
  have hbound : - (t * lengthSq x) ≤ x ⬝ᵥ (M *ᵥ x) := by
    apply (abs_le.mp (abs_le_of_sq_le_sq ?_ (mul_nonneg ht (length_sq_nonneg x)))).1
    calc
      _ ≤ lengthSq x * ((d + f) * lengthSq x) :=
        hcs.trans (mul_le_mul_of_nonneg_left (hsq ▸ hN) (length_sq_nonneg x))
      _ ≤ lengthSq x * (t^2 * lengthSq x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdf (length_sq_nonneg x))
          (length_sq_nonneg x)
      _ = _ := by ring
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dot_self_eq_length_sq]
  linarith

/-- The supported equation is the eigenvector equation for the V principal block. -/
theorem gram_eigenvalue_lower_bound (M : Matrix J J ℝ) (hs : M.transpose = M)
    (V : Finset J) {d f t : ℝ} (hf : 0 ≤ f) (ht : 0 ≤ t)
    (hdiag : ∀ a ∈ V, (M * M) a a ≤ d)
    (hoff : frobeniusSq (offDiagonal (M * M)) ≤ f^2)
    (hdf : d + f ≤ t^2) (x : J → ℝ) (hx : ∀ a ∉ V, x a = 0) (hx0 : x ≠ 0)
    (lam : ℝ) (hlam : ∀ a ∈ V, ((1 + M) *ᵥ x) a = lam * x a) :
    1 - t ≤ lam := by
  have hq := gram_quadratic_lower_bound M hs V hf ht hdiag hoff hdf x hx
  have he : x ⬝ᵥ ((1 + M) *ᵥ x) = lam * lengthSq x := by
    unfold dotProduct lengthSq
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases ha : a ∈ V
    · rw [hlam a ha]
      ring
    · simp [hx a ha]
  rw [he] at hq
  exact le_of_mul_le_mul_right hq (length_sq_pos hx0)

end RealMatrices

section Kernel

variable {J K : Type*} [Fintype J] [Fintype K]

noncomputable def length (x : J → ℝ) : ℝ := Real.sqrt (lengthSq x)

theorem length_nonneg (x : J → ℝ) : 0 ≤ length x := Real.sqrt_nonneg _

theorem length_sq (x : J → ℝ) : length x ^ 2 = lengthSq x :=
  Real.sq_sqrt (length_sq_nonneg x)

theorem length_pos {x : J → ℝ} (hx : x ≠ 0) : 0 < length x :=
  Real.sqrt_pos.mpr (length_sq_pos hx)

theorem dot_abs_le_lengths (x y : J → ℝ) :
    |x ⬝ᵥ y| ≤ length x * length y := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (length_nonneg _) (length_nonneg _))
  rw [mul_pow, length_sq, length_sq]
  exact sum_mul_sq_le_sq_mul_sq univ x y

theorem coord_abs_le_length (x : J → ℝ) (a : J) : |x a| ≤ length x := by
  apply abs_le_of_sq_le_sq _ (length_nonneg _)
  rw [length_sq]
  exact single_le_sum (fun b _ => sq_nonneg (x b)) (mem_univ a)

theorem mulvec_length_le (M : Matrix J K ℝ) (x : K → ℝ) {f : ℝ}
    (hf : 0 ≤ f) (hM : frobeniusSq M ≤ f^2) :
    length (M *ᵥ x) ≤ f * length x := by
  apply (le_abs_self _).trans
  apply abs_le_of_sq_le_sq _ (mul_nonneg hf (length_nonneg _))
  rw [mul_pow, length_sq, length_sq]
  exact (mulvec_length_sq_le M x).trans (mul_le_mul_of_nonneg_right hM (length_sq_nonneg x))

variable [DecidableEq J]

def cutVector (V : Finset J) (x : J → ℝ) : J → ℝ :=
  fun j => if j ∈ V then x j else 0

theorem length_cut_le (V : Finset J) (x : J → ℝ) :
    length (cutVector V x) ≤ length x := by
  unfold length
  apply Real.sqrt_le_sqrt
  exact sum_le_sum (fun a _ => by simp only [cutVector]; split_ifs <;> simp [sq_nonneg])

def couplingBlock (M : Matrix J J ℝ) (V : Finset J) : Matrix J J ℝ :=
  fun a b => if a ∈ V ∧ b ∉ V then M a b else 0

/-- The constant and the V coordinates of a perturbed Gram kernel vector.
The hypotheses bound the perturbation, the coupling to the other pairs,
and the quadratic form on V. -/
theorem block_kernel_residual (M : Matrix J J ℝ) (V : Finset J)
    (E : Matrix (Unit ⊕ J) (Unit ⊕ J) ℝ) {e k : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1 / 2) (hk : 0 ≤ k)
    (hE : ∀ z, length (E *ᵥ z) ≤ e * length z)
    (hC : frobeniusSq (couplingBlock M V) ≤ k^2)
    (hV : ∀ y : J → ℝ, (∀ a ∉ V, y a = 0) →
      (1 / 4) * lengthSq y ≤ y ⬝ᵥ ((1 + M) *ᵥ y))
    (g : ℝ) (b : J → ℝ)
    (hker : let z : Unit ⊕ J → ℝ := Sum.elim (fun _ => g) b
      (E *ᵥ z) = Sum.elim (fun _ => g) ((1 + M) *ᵥ b)) :
    |g| + length (cutVector V b) ≤ (4 * k + 10 * e) * length b := by
  classical
  let z : Unit ⊕ J → ℝ := Sum.elim (fun _ => g) b
  let err := E *ᵥ z
  let y := cutVector V b
  let w : J → ℝ := fun a => err (Sum.inr a)
  have hker' : err = Sum.elim (fun _ => g) ((1 + M) *ᵥ b) := hker
  have hlen : length z ≤ |g| + length b := by
    apply (abs_le.mp (abs_le_of_sq_le_sq ?_ (add_nonneg (abs_nonneg g) (length_nonneg b)))).2
    rw [length_sq]
    unfold lengthSq
    simp only [Fintype.sum_sum_type, z, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    change g^2 + lengthSq b ≤ _
    rw [← length_sq b, ← sq_abs g]
    nlinarith [mul_nonneg (abs_nonneg g) (length_nonneg b)]
  have hE' : length err ≤ e * (|g| + length b) :=
    (hE z).trans (mul_le_mul_of_nonneg_left hlen he)
  have hg : |g| ≤ length err := by
    have h := coord_abs_le_length err (Sum.inl ())
    simpa [hker'] using h
  have hg' : |g| ≤ 2 * e * length b := by
    nlinarith [hg.trans hE', mul_nonneg (sub_nonneg.mpr he') (abs_nonneg g)]
  have hErr : length err ≤ 2 * e * length b := by
    nlinarith [hg.trans hE', mul_nonneg (sub_nonneg.mpr he') (abs_nonneg g)]
  have hw : length w ≤ length err := by
    unfold length
    apply Real.sqrt_le_sqrt
    unfold lengthSq
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  have hy (a : J) (ha : a ∉ V) : y a = 0 := by simp [y, cutVector, ha]
  have hEq : y ⬝ᵥ ((1 + M) *ᵥ y) =
      y ⬝ᵥ w - y ⬝ᵥ (couplingBlock M V *ᵥ b) := by
    simp only [dotProduct, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases ha : a ∈ V
    · have hb : w a = ((1 + M) *ᵥ b) a := congrFun hker' (Sum.inr a)
      rw [hb, ← mul_sub]
      congr 1
      simp only [y, cutVector, Matrix.mulVec_apply_eq_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro c _
      by_cases hc : c ∈ V
      · simp [couplingBlock, hc]
      · have he : a ≠ c := fun he => hc (he ▸ ha)
        simp [couplingBlock, ha, hc, he]
    · simp [hy a ha]
  have hdot₁ := (abs_le.mp (dot_abs_le_lengths y w)).2
  have hdot₂ := (abs_le.mp (dot_abs_le_lengths y (couplingBlock M V *ᵥ b))).1
  have hEw := mul_le_mul_of_nonneg_left (hw.trans hErr) (length_nonneg y)
  have hCy := mul_le_mul_of_nonneg_left (mulvec_length_le _ b hk hC) (length_nonneg y)
  have hyy := hV y hy
  rw [hEq, ← length_sq] at hyy
  have hlenY : length y ≤ (4 * k + 8 * e) * length b := by
    by_cases hy0 : length y = 0
    · rw [hy0]
      exact mul_nonneg (by linarith) (length_nonneg b)
    · have hyp : 0 < length y := lt_of_le_of_ne (length_nonneg y) (Ne.symm hy0)
      apply le_of_mul_le_mul_left _ hyp
      nlinarith
  change |g| + length y ≤ _
  linarith

end Kernel

end WholeLines
