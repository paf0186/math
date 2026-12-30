import ListRepair.NestedCompletion
import ListRepair.Growth

open Finset

namespace ListRepair

noncomputable section

open Classical

/-- Every record has nested row holes. Admissibility only enters when
bounding their total number. -/
theorem erasedProblem_nested {n : ℕ} (hn : 0 < n) (C : ℚ)
    (X : Matrix (Fin n) (Fin n) ℚ) (r : RepairRecord (Fin n) C) :
    (erasedProblem hn C X r).Nested := by
  intro i a
  let M := marked C X r
  let P := erasedProblem hn C X r
  have he (i j : Fin P.n) : j ∈ P.rowHoles i ↔ erasures C X r i j := by
    rw [ErasureProblem.rowHoles, mem_filter]
    by_cases h : erasures C X r i j <;> simp [P, erasedProblem, h] <;> exact mem_univ _
  have hmono (i a : Fin P.n) (h : rowCount M i ≤ rowCount M a) :
      P.rowHoles i ⊆ P.rowHoles a := by
    intro j hj
    have hmark := (he i j).mp hj
    apply (he a j).mpr
    change order (Fin n) / 8 ≤ (2 * rowCount M i) * (2 * columnCount M j) at hmark
    change order (Fin n) / 8 ≤ (2 * rowCount M a) * (2 * columnCount M j)
    exact hmark.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity [columnCount_nonneg M j]))
  exact (le_total (rowCount M i) (rowCount M a)).imp (hmono i a) (hmono a i)

/-- The finite repair list has a cardinality bound using only the nested
completion theorem and solver correctness. -/
theorem repairList_nested_card_bound (solve : ErasureSolver) {n : ℕ} (hn : 0 < n)
    (C : ℚ) (hsolve : solve.correct (erasureBudget C))
    (cutoff : ℕ) (X : Matrix (Fin n) (Fin n) ℚ) :
    (repairList solve hn C cutoff X).card ≤
      1 + Fintype.card (RepairRecord (Fin n) C) * 2 ^ (16 * erasureBudget C ^ 2) := by
  let M : ℕ := 2 ^ (16 * erasureBudget C ^ 2)
  let R := acceptedRecords C X
  have hPer (r : RepairRecord (Fin n) C) (hr : r ∈ R) :
      (recordCandidates solve hn C X r).card ≤ M := by
    have hh := acceptedRecord_budget hn C X hr
    exact card_image_le.trans (nested_completion_card_le _ (erasedProblem_nested hn C X r)
      _ (budget_pos C) hh _ (fun H hH => (hsolve _ hh H).mp (List.mem_toFinset.mp hH)))
  have hUnion : (R.biUnion (recordCandidates solve hn C X)).card ≤ R.card * M :=
    card_biUnion_le_card_mul _ _ _ hPer
  unfold repairList
  by_cases h1 : n = 1
  · subst n
    simp only [↓reduceIte]
    let a : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 1
    let b : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => -1
    change (({a, b} : Finset (Matrix (Fin 1) (Fin 1) ℚ)).filter _).card ≤ 1 + _ * M
    refine (card_filter_le _ _).trans ((card_insert_le a {b}).trans ?_)
    rw [card_singleton b]
    have hrec : 0 < Fintype.card (RepairRecord (Fin 1) C) := by
      rw [sampleRecord_card, Fintype.card_fin]
      unfold recordCount
      positivity
    have hM : 0 < M := by dsimp [M]; positivity
    exact Nat.add_le_add_left (Nat.mul_pos hrec hM) 1
  · simp only [h1, ↓reduceIte]
    calc
      _ ≤ (R.biUnion (recordCandidates solve hn C X)).card + 1 :=
        (card_filter_le _ _).trans (card_insert_le _ _)
      _ ≤ Fintype.card (RepairRecord (Fin n) C) * M + 1 :=
        Nat.add_le_add_right (hUnion.trans (Nat.mul_le_mul_right _ (acceptedRecords_card_le C X))) _
      _ = _ := Nat.add_comm ..

/-- For fixed radius multiplier the exhaustive solver yields an unconditional
quasipolynomial list size, and the integer cutoff retains the exact real radius. -/
theorem exhaustive_repairList_growth (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℕ, ∀ {n : ℕ} (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) ℚ}
      (hX : ButsonTowers.IsSignMatrix X),
      let L := repairList exhaustive (by omega : 0 < n) (↑⌈C⌉₊ : ℚ) ⌊C * n⌋₊ X
      L.card ≤ 2 ^ (A * logarithmicLength n ^ 2) ∧
      ∀ H, H ∈ L ↔ ButsonTowers.IsHadamard H ∧ (editCount X H : ℝ) ≤ C * n := by
  let D := (↑⌈C⌉₊ : ℚ)
  let M := (2 : ℕ) ^ (16 * erasureBudget D ^ 2)
  obtain ⟨A, hA⟩ := (Quasipolynomial.const 1).add
    ((Quasipolynomial.records D).mul (Quasipolynomial.const M))
  refine ⟨A, fun {n} hn {X} hX => ⟨?_, exhaustive_list (by omega) hC hX⟩⟩
  exact (repairList_nested_card_bound exhaustive _ D (exhaustive_correct _) _ X).trans (hA n hn)

end

end ListRepair
