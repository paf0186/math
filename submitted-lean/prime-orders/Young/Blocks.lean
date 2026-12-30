import Young.Widths

open Matrix
namespace Young
variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ]

theorem columnGram {P : Matrix ι ι ℝ} {v : ℝ} (hv : v ≠ 0) (h : P * Pᵀ = v • 1) :
    Pᵀ * P = v • 1 := by
  have hi : P * (v⁻¹ • Pᵀ) = 1 := by rw [Matrix.mul_smul, h, inv_smul_smul₀ hv]
  have ho := mul_eq_one_comm.mp hi
  rw [smul_mul] at ho
  rw [← ho, smul_inv_smul₀ hv]

noncomputable def block (P K : Matrix ι ι ℝ) := fromBlocks P K Kᵀ (-Pᵀ)

theorem blockGram {P K : Matrix ι ι ℝ} {v w : ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hp : P * Pᵀ = v • 1) (hk : K * Kᵀ = w • 1) (comm : P*K = K*P) :
    block P K * (block P K)ᵀ = (v+w) • 1 := by
  have hc : Kᵀ * Pᵀ = Pᵀ * Kᵀ := by rw [← transpose_mul, comm, transpose_mul]
  simp only [block, fromBlocks_transpose, transpose_neg, transpose_transpose,
    fromBlocks_multiply, mul_neg, neg_mul, neg_neg, hp, hk, columnGram hv hp,
    columnGram hw hk, comm, hc, add_neg_cancel, ← add_smul]
  rw [add_comm w v, ← fromBlocks_one, fromBlocks_smul, smul_zero]

noncomputable def liftLeft (P : ι → ι → Matrix σ σ ℝ) :
    Matrix (ι × κ × σ) (ι × κ × σ) ℝ :=
  Matrix.of fun a b => if a.2.1 = b.2.1 then P a.1 b.1 a.2.2 b.2.2 else 0

noncomputable def liftRight (K : κ → κ → Matrix σ σ ℝ) :
    Matrix (ι × κ × σ) (ι × κ × σ) ℝ :=
  Matrix.of fun a b => if a.1 = b.1 then K a.2.1 b.2.1 a.2.2 b.2.2 else 0

theorem liftCommute (P : ι → ι → Matrix σ σ ℝ) (K : κ → κ → Matrix σ σ ℝ)
    (h : ∀ i j a b, P i j * K a b = K a b * P i j) :
    liftLeft P * liftRight K = liftRight K * liftLeft P := by
  ext ⟨i,a,u⟩ ⟨j,b,v⟩
  simpa [liftLeft, liftRight, Matrix.mul_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite] using
    congrArg (fun M : Matrix σ σ ℝ => M u v) (h i j a b)

noncomputable def flatten (P : ι → ι → Matrix σ σ ℝ) : Matrix (ι × σ) (ι × σ) ℝ :=
  Matrix.of fun a b => P a.1 b.1 a.2 b.2

variable [DecidableEq σ]

theorem leftGram (P : ι → ι → Matrix σ σ ℝ) {v : ℝ}
    (h : flatten P * (flatten P)ᵀ = v • 1) :
    liftLeft (κ := κ) P * (liftLeft P)ᵀ = v • 1 := by
  ext ⟨i,a,u⟩ ⟨j,b,w⟩
  by_cases he : a = b
  · subst b
    simpa [liftLeft, flatten, Matrix.mul_apply, Fintype.sum_prod_type,
      ite_mul, mul_ite, Matrix.one_apply] using
      congrArg (fun M : Matrix (ι × σ) (ι × σ) ℝ => M (i,u) (j,w)) h
  · simp [liftLeft, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
      he]

theorem rightGram (K : κ → κ → Matrix σ σ ℝ) {w : ℝ}
    (h : flatten K * (flatten K)ᵀ = w • 1) :
    liftRight (ι := ι) K * (liftRight K)ᵀ = w • 1 := by
  ext ⟨i,a,u⟩ ⟨j,b,v⟩
  by_cases he : i = j
  · subst j
    simpa [liftRight, flatten, Matrix.mul_apply, Fintype.sum_prod_type,
      ite_mul, mul_ite, Matrix.one_apply] using
      congrArg (fun M : Matrix (κ × σ) (κ × σ) ℝ => M (a,u) (b,v)) h
  · simp [liftRight, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
      he]

theorem weighingGram (P : ι → ι → Matrix σ σ ℝ) (K : κ → κ → Matrix σ σ ℝ)
    {v w : ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hp : flatten P * (flatten P)ᵀ = v • 1) (hk : flatten K * (flatten K)ᵀ = w • 1)
    (comm : ∀ i j a b, P i j * K a b = K a b * P i j) :
    let W := block (liftLeft P) (liftRight K)
    W * Wᵀ = (v+w) • 1 :=
  blockGram hv hw (leftGram P hp) (rightGram K hk) (liftCommute P K comm)

end Young
