import ListRepair.Operands
import ListRepair.SearchWork

/-! Bounds for the products, counts and thresholds in the record search.
All inputs to the final distance filter can be integers. -/
open Finset Matrix
noncomputable section
namespace ListRepair

theorem FractionBound.fixed (x : ℚ) : FractionBound x.den x.num.natAbs x := by
  refine ⟨x.den_pos,x.num,?_,?_⟩
  · rw [mul_comm]
    exact (div_eq_iff (by exact_mod_cast x.den_pos.ne' : (x.den:ℚ) ≠ 0)).mp
      (Rat.num_div_den x)
  · simp

theorem fixed_multiple (x : ℚ) (n : ℕ) :
    FractionBound x.den (x.num.natAbs * n) (x * n) := by
  simpa using (FractionBound.fixed x).mul (FractionBound.nat (le_refl n))

theorem quantile_threshold (C : ℚ) (s : ℕ) :
    let b := witnessProbability C / 2
    FractionBound b.den (b.num.natAbs * s) ((s:ℚ) * witnessProbability C / 2) := by
  intro b
  rw [show (s:ℚ) * witnessProbability C / 2 = b * s by unfold b; ring]
  exact fixed_multiple b s

variable {I : Type*} [Fintype I] [DecidableEq I] {X : Matrix I I ℚ}

theorem load_product (hx : ButsonTowers.IsSignMatrix X) (hn : 0 < Fintype.card I)
    (C : ℕ) {q s : ℕ} (a b : Fin s → RowDraw I q) (i j : I) :
    FractionBound (Fintype.card I ^ 2) (loadBound C (Fintype.card I) ^ 2)
      (inferredRowLoad C X a i * inferredRowLoad C Xᵀ b j) := by
  rw [sq,sq]
  exact (load_operand hx hn C a i).mul (load_operand (X := Xᵀ)
    (fun k l => hx l k) hn C b j)

theorem load_sum (hx : ButsonTowers.IsSignMatrix X) (hn : 0 < Fintype.card I)
    (C : ℕ) {q s : ℕ} (a : Fin s → RowDraw I q) :
    FractionBound (Fintype.card I) (Fintype.card I * loadBound C (Fintype.card I))
      (∑ i, inferredRowLoad C X a i) :=
  FractionBound.sum hn (load_operand hx hn C a)

omit [DecidableEq I] in
theorem mask_product (E : I → I → Prop) (i j : I) :
    FractionBound 1 ((2 * Fintype.card I)^2)
      (2 * rowCount E i * (2 * columnCount E j)) := by
  have h := FractionBound.nat (le_refl 2)
  simpa [rowCount,columnCount,sq] using
    (h.mul (count_operand (E i))).mul (h.mul (count_operand (fun k => E k j)))

/-- The same algorithm and exponent work for every supplied integer
cutoff at most Cn. No computation on an arbitrary real number is needed. -/
theorem listing_at_cutoff (hAlg : PrescribedErasureListing) {C : ℕ} (hC : 1 ≤ C) :
    ∃ (solve : ErasureSolver) (M : Machine) (m : ℕ → ℕ) (A : ℕ),
      solve.correct (erasureBudget C) ∧
      ∀ {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℚ}, ButsonTowers.IsSignMatrix X →
        ∀ k : ℕ, k ≤ C*n →
          (∀ H, H ∈ repairList solve hn C k X ↔
            ButsonTowers.IsHadamard H ∧ editCount X H ≤ k) ∧
          (∀ r ∈ acceptedRecords C X, returnsWithin M solve (erasedProblem hn C X r) (m n)) ∧
          (2 ≤ n → (repairList solve hn C k X).card + searchWork hn C X solve m ≤
            2^(A * logarithmicLength n ^ 2)) := by
  have h := listing_quasipolynomial hAlg (show 1 ≤ (C:ℝ) by exact_mod_cast hC)
  dsimp only at h
  rw [show ⌈(C:ℝ)⌉₊ = C by simp] at h
  obtain ⟨solve,M,m,A,hsolve,hs⟩ := h
  refine ⟨solve,M,m,A,hsolve,?_⟩
  intro n hn X hx k hk
  obtain ⟨he,hm,hw⟩ := hs hn hx
  have hc : 1 ≤ (C:ℚ) := by exact_mod_cast hC
  have hmem := mem_repairList_iff solve hn hc hsolve k (by exact_mod_cast hk) hx
  refine ⟨hmem,hm,fun hn' => le_trans (Nat.add_le_add_right (card_le_card ?_) _) (hw hn')⟩
  intro H hH
  obtain ⟨hh,hd⟩ := (hmem H).mp hH
  exact (he H).mpr ⟨hh,by exact_mod_cast hd.trans hk⟩

end ListRepair
