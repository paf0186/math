import Young.ConferenceBlocks
import Young.Triples

/-! Section 4 of the paper: the four Hadamard matrices, in blocks of side four,
used by the pairing lemma at `ℓ = L`, `r = 2*v`, `c = u` and `a = side`. -/
open Matrix
open scoped Kronecker
namespace Young

/-- A Hadamard matrix of order `4*n` in `n` by `n` blocks of side four. -/
structure BlockHadamard {n : ℕ} (P : Fin n → Fin n → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  unit : ∀ i j a b, P i j a b ∈ unitary ℝ
  gram : flatten P * (flatten P)ᵀ = (4*n : ℝ) • 1

/-- Every block of `P` commutes with every block of `K`. -/
def BlocksCommute {m n : ℕ} (P : Fin m → Fin m → Matrix (Fin 4) (Fin 4) ℝ)
    (K : Fin n → Fin n → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j a b, P i j * K a b = K a b * P i j

/-- The inputs of the pairing lemma with blocks of side four. The first
commutes with the second, and the fourth with the third. -/
def FourInputs (L r c a : ℕ) : Prop :=
  ∃ (Hl : Fin L → Fin L → Matrix (Fin 4) (Fin 4) ℝ)
    (Hr : Fin r → Fin r → Matrix (Fin 4) (Fin 4) ℝ)
    (Hc : Fin c → Fin c → Matrix (Fin 4) (Fin 4) ℝ)
    (Ha : Fin a → Fin a → Matrix (Fin 4) (Fin 4) ℝ),
    BlockHadamard Hl ∧ BlockHadamard Hr ∧ BlockHadamard Hc ∧ BlockHadamard Ha ∧
      BlocksCommute Hl Hr ∧ BlocksCommute Ha Hc

/-- The tensor product of a matrix with a block matrix, with block indices
relabelled by `e`. -/
noncomputable def tensorBlocks {m n k : ℕ} (e : Fin k ≃ Fin m × Fin n)
    (J : Matrix (Fin m) (Fin m) ℝ) (X : Fin n → Fin n → Matrix (Fin 4) (Fin 4) ℝ)
    (i j : Fin k) : Matrix (Fin 4) (Fin 4) ℝ :=
  J (e i).1 (e j).1 • X (e i).2 (e j).2

theorem BlockHadamard.tensor {m n k : ℕ} (e : Fin k ≃ Fin m × Fin n)
    {J : Matrix (Fin m) (Fin m) ℝ} {X : Fin n → Fin n → Matrix (Fin 4) (Fin 4) ℝ}
    (hj : J.IsHadamard) (hx : BlockHadamard X) : BlockHadamard (tensorBlocks e J X) := by
  refine ⟨fun i j a b => Submonoid.mul_mem _ (hj.apply_mem _ _) (hx.unit _ _ a b), ?_⟩
  let f : Fin k × Fin 4 ≃ Fin m × Fin n × Fin 4 :=
    (e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have flat : flatten (tensorBlocks e J X) = (J ⊗ₖ flatten X).submatrix f f := rfl
  have gj : J * Jᵀ = (m : ℝ) • 1 := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hj.mul_conjTranspose
  have card : (k : ℝ) = m*n := by
    exact_mod_cast (by simpa using Fintype.card_congr e : k = m*n)
  rw [flat, transpose_submatrix, submatrix_mul_equiv, ← kroneckerMap_transpose,
    ← mul_kronecker_mul, gj, hx.gram, smul_kronecker, kronecker_smul, one_kronecker_one,
    smul_smul, submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv, card]
  congr 1
  ring

theorem BlocksCommute.symm {m n : ℕ} {P : Fin m → Fin m → Matrix (Fin 4) (Fin 4) ℝ}
    {K : Fin n → Fin n → Matrix (Fin 4) (Fin 4) ℝ} (h : BlocksCommute P K) :
    BlocksCommute K P := fun i j a b => (h a b i j).symm

theorem BlocksCommute.tensor {m n k l : ℕ} (e : Fin k ≃ Fin m × Fin n)
    (J : Matrix (Fin m) (Fin m) ℝ) {X : Fin n → Fin n → Matrix (Fin 4) (Fin 4) ℝ}
    {K : Fin l → Fin l → Matrix (Fin 4) (Fin 4) ℝ} (h : BlocksCommute X K) :
    BlocksCommute (tensorBlocks e J X) K := fun i j a b => by
  rw [tensorBlocks, smul_mul_assoc, mul_smul_comm, h]

/-- The matrices of section 4: `X L`, `W₂ ⊗ Y v`, `Y u` and `J ⊗ X 1`. -/
theorem fourInputs {t : Triple} {Δ : ℕ} (h : t.Valid Δ) (ha : H t.side) :
    FourInputs t.L (2*t.v) t.u t.side := by
  obtain ⟨X,Y,hx,hy,comm⟩ := Quaternion.families
  have bx (w) (hw : Quaternion.Admissible w) : BlockHadamard (X w) :=
    ⟨(hx w hw).1, (hx w hw).2⟩
  have bY (w) (hw : Quaternion.Admissible w) : BlockHadamard (Y w) :=
    ⟨(hy w hw).1, (hy w hw).2⟩
  have hc (w v) : BlocksCommute (X w) (Y v) := comm w v
  obtain ⟨J,hj⟩ := ha
  have hw : (!![1,1;1,-1] : Matrix (Fin 2) (Fin 2) ℝ).IsHadamard := by
    refine IsHadamard.of_mul_conjTranspose ?_ ?_ (IsRegular.of_ne_zero (by simp))
    · intro i j
      fin_cases i <;> fin_cases j <;> constructor <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have ol : Odd t.L := h.ou.add_even (even_two_mul _)
  let e : Fin (2*t.v) ≃ Fin 2 × Fin t.v := finProdFinEquiv.symm
  let f : Fin t.side ≃ Fin t.side × Fin 1 := (Equiv.prodUnique _ _).symm
  exact ⟨X t.L, tensorBlocks e _ (Y t.v), Y t.u, tensorBlocks f J (X 1),
    bx _ (.inr ⟨ol,h.pl⟩), (bY _ (.inr ⟨h.ov,h.pv⟩)).tensor e hw,
    bY _ (.inr ⟨h.ou,h.pu⟩), (bx 1 (.inl rfl)).tensor f hj,
    ((hc t.L t.v).symm.tensor e _).symm, (hc 1 t.u).tensor f J⟩

end Young
