import ListRepair.Arithmetic

/-! Size bounds for all sample records, including incorrect guesses. -/
open Finset Matrix
noncomputable section
namespace ListRepair
open FractionBound
variable {I : Type*} [Fintype I] [DecidableEq I] {X : Matrix I I ℚ}

theorem gram_operand (hx : ButsonTowers.IsSignMatrix X) (i j : I) :
    FractionBound 1 (2 * Fintype.card I) (gramError X i j) := by
  have he : FractionBound 1 (Fintype.card I) ((X * Xᵀ) i j) := by
    rw [Matrix.mul_apply]
    simpa using FractionBound.sum (d := 1) (M := 1) (by decide)
      (fun k => show FractionBound 1 1 (X i k * X j k) from
        (FractionBound.sign (hx i k)).mul (FractionBound.sign (hx j k)))
  have hf : FractionBound 1 (Fintype.card I) ((order I • (1 : Matrix I I ℚ)) i j) := by
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split
    · rw [mul_one]
      exact FractionBound.nat le_rfl
    · rw [mul_zero]
      simpa using FractionBound.nat (Nat.zero_le (Fintype.card I))
  rw [two_mul]
  exact he.sub hf

theorem cubic_operand (hx : ButsonTowers.IsSignMatrix X) (i j : I) :
    FractionBound 1 (2 * Fintype.card I ^ 2) ((gramError X * X) i j) := by
  rw [Matrix.mul_apply]
  have h := FractionBound.sum (d := 1) (M := 2 * Fintype.card I) (by decide)
    (f := fun k => gramError X i k * X k j)
    (fun k => by simpa using (gram_operand hx i k).mul (FractionBound.sign (hx k j)))
  convert h using 1
  ring

omit [DecidableEq I] in
theorem sample_operand (hx : ButsonTowers.IsSignMatrix X)
    {m t : ℕ} (hm : 0 < m) (ht : t ≤ Fintype.card I ^ 2) (a : Fin m → I × I) (i j : I) :
    FractionBound m (Fintype.card I ^ 2 * m) (cubicEstimate X t a i j) := by
  have h := FractionBound.sum (d := 1) (M := 1) (by decide)
    (f := fun k => X i (a k).2 * X (a k).1 (a k).2 * X (a k).1 j)
    (fun k => ((FractionBound.sign (hx _ _)).mul (FractionBound.sign (hx _ _))).mul
      (FractionBound.sign (hx _ _)))
  simpa [cubicEstimate] using (FractionBound.nat ht).mul (h.divide hm)

theorem prediction_operand (hx : ButsonTowers.IsSignMatrix X)
    {m q s : ℕ} (hm : 0 < m) (a : SampleRecord I m q s) (i j : I) :
    FractionBound (2*m) (4 * Fintype.card I ^ 2 * m)
      (X i j * ((gramError X * X) i j / 2 - cubicEstimate X a.1.val a.2.1 i j)) := by
  have h := ((cubic_operand hx i j).divide (show 0 < 2 by decide)).scale hm
  have h' := (sample_operand hx hm (Nat.le_of_lt_succ a.1.isLt) a.2.1 i j).scale
    (show 0 < 2 by decide)
  rw [one_mul,mul_comm m 2] at h
  have e := (FractionBound.sign (hx i j)).mul (h.sub h')
  rw [one_mul,one_mul, Nat.cast_ofNat] at e
  convert e using 1
  ring

omit [DecidableEq I] in
theorem draw_operand (hx : ButsonTowers.IsSignMatrix X)
    {q : ℕ} (hq : 0 < q) (a : RowDraw I q) (i : I) :
    FractionBound q q (drawEstimate X a i) := by
  have h := FractionBound.sum (d := 1) (M := 1) (by decide)
    (f := fun k => X i (a.2.2 k) * X a.1 (a.2.2 k))
    (fun k => (FractionBound.sign (hx _ _)).mul (FractionBound.sign (hx _ _)))
  simpa [drawEstimate] using h.divide hq

omit [DecidableEq I] in
theorem quantile_operand (C : ℚ) (X : Matrix I I ℚ) {q s : ℕ}
    (a : Fin s → RowDraw I q) (i : I) :
    FractionBound 1 (Fintype.card I) (quantileLoad C X a i) := by
  apply FractionBound.nat
  exact Finset.sup_le (fun k _ => Nat.le_of_lt_succ (a k).2.1.isLt)

def loadBound (C n : ℕ) : ℕ :=
  64 * (128 * C)^2 * (n * (2*n)^2) + n * (2 * (128*C) * n)

theorem load_operand (hx : ButsonTowers.IsSignMatrix X) (hn : 0 < Fintype.card I)
    (C : ℕ) {q s : ℕ} (a : Fin s → RowDraw I q) (i : I) :
    FractionBound (Fintype.card I) (loadBound C (Fintype.card I)) (inferredRowLoad C X a i) := by
  have hg := FractionBound.sum (d := 1) (M := (2 * Fintype.card I)^2) (by decide)
    (f := fun k => (gramError X i k)^2)
    (fun k => by simpa [sq] using (gram_operand hx i k).mul (gram_operand hx i k))
  have h := ((FractionBound.nat (le_refl (64 * (128*C)^2))).mul hg).divide hn
  have h' := ((FractionBound.nat (le_refl (2 * (128*C)))).mul
    (quantile_operand C X a i)).scale hn
  simp only [mul_one,one_mul] at h h'
  simpa [loadBound,inferredRowLoad,gramLoad,witnessScale,order] using h.maximum h'

omit [DecidableEq I] in
theorem count_operand (P : I → Prop) :
    FractionBound 1 (Fintype.card I) (∑ i, indicator (P i)) := by
  simpa using FractionBound.sum (by decide) (fun i => ofIndicator (P i))

omit [DecidableEq I] in
theorem size_operand (P : I → I → Prop) :
    FractionBound 1 (Fintype.card I ^ 2) (size P) := by
  simpa [sq,size,rowCount] using FractionBound.sum (by decide) (fun i => count_operand (P i))

end ListRepair
