import ListRepair.Localization
import ListRepair.RecordSizes
import ListRepair.ErasureListing

open scoped BigOperators

namespace ListRepair

noncomputable section

open Classical

def signBit (x : ℚ) : Bool := decide (x = 1)

theorem signEntry_signBit {x : ℚ} (hx : x = 1 ∨ x = -1) :
    signEntry (signBit x) = x := by
  rcases hx with rfl | rfl <;> norm_num [signEntry, signBit]

theorem signEntry_injective : Function.Injective signEntry := by
  intro a b h
  cases a <;> cases b
  · rfl
  · norm_num [signEntry] at h
  · norm_num [signEntry] at h
  · rfl

def erasedProblem {n : ℕ} (hn : 0 < n) (C : ℚ) (X : Matrix (Fin n) (Fin n) ℚ)
    (record : RepairRecord (Fin n) C) : ErasureProblem :=
  ⟨n, hn, fun i j => if erasures C X record i j then none else
    some (signBit (predictedSquare X record i j))⟩

theorem erasedProblem_holes {n : ℕ} (hn : 0 < n) (C : ℚ) (X : Matrix (Fin n) (Fin n) ℚ)
    (record : RepairRecord (Fin n) C) :
    (erasedProblem hn C X record).holes = size (erasures C X record) := by
  unfold ErasureProblem.holes size rowCount
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : erasures C X record i j <;> simp [erasedProblem, indicator, hij]

/-- Encoding a sign square as bits preserves exactly the prescribed entries. -/
theorem erasedProblem_completes_iff {n : ℕ} (hn : 0 < n) (C : ℚ)
    {X : Matrix (Fin n) (Fin n) ℚ} (hX : ButsonTowers.IsSignMatrix X)
    (r : RepairRecord (Fin n) C) (S : Fin n → Fin n → Bool) :
    (erasedProblem hn C X r).completes S ↔
      ButsonTowers.IsHadamard (completionMatrix S) ∧
        ∀ i j, ¬ erasures C X r i j → completionMatrix S i j = predictedSquare X r i j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hH, hmatch⟩
    refine ⟨hH, fun i j hg => ?_⟩
    have hb : (erasedProblem hn C X r).entries i j =
        some (signBit (predictedSquare X r i j)) := by simp [erasedProblem, hg]
    have he := hmatch i j _ hb
    change signEntry (S i j) = _
    rw [he, signEntry_signBit (predictedSquare_isSign X hX r i j)]
  · rintro ⟨hH, hmatch⟩
    refine ⟨hH, fun i j b hb => ?_⟩
    by_cases hg : erasures C X r i j
    · simp [erasedProblem, hg] at hb
    · have he : signBit (predictedSquare X r i j) = b := by
        simpa [erasedProblem, hg] using hb
      apply signEntry_injective
      rw [← he, signEntry_signBit (predictedSquare_isSign X hX r i j)]
      exact hmatch i j hg

def acceptedRecords {n : ℕ} (C : ℚ) (X : Matrix (Fin n) (Fin n) ℚ) :
    Finset (RepairRecord (Fin n) C) := Finset.univ.filter (admissible C X)

def recordCandidates (solve : ErasureSolver) {n : ℕ} (hn : 0 < n) (C : ℚ)
    (X : Matrix (Fin n) (Fin n) ℚ) (record : RepairRecord (Fin n) C) :
    Finset (Matrix (Fin n) (Fin n) ℚ) :=
  (solve (erasedProblem hn C X record)).toFinset.image completionMatrix

def repairList (solve : ErasureSolver) {n : ℕ} (hn : 0 < n) (C : ℚ) (cutoff : ℕ)
    (X : Matrix (Fin n) (Fin n) ℚ) : Finset (Matrix (Fin n) (Fin n) ℚ) :=
  let proposals := if n = 1 then {fun _ _ => 1, fun _ _ => -1}
    else insert X ((acceptedRecords C X).biUnion (recordCandidates solve hn C X))
  proposals.filter (fun H => ButsonTowers.IsHadamard H ∧ editCount X H ≤ cutoff)

theorem budget_pos (C : ℚ) : 1 ≤ erasureBudget C := by unfold erasureBudget; omega

theorem acceptedRecord_budget {n : ℕ} (hn : 0 < n) (C : ℚ) (X : Matrix (Fin n) (Fin n) ℚ)
    {r : RepairRecord (Fin n) C} (hr : r ∈ acceptedRecords C X) :
    (erasedProblem hn C X r).holes ≤ (erasureBudget C : ℚ) * n := by
  have h := (Finset.mem_filter.mp hr).2.2.2.2
  simpa [erasedProblem_holes, order, Fintype.card_fin] using h

/-- The verified output contains exactly the labelled nearby Hadamard matrices. -/
theorem mem_repairList_iff (solve : ErasureSolver) {n : ℕ} (hn : 0 < n)
    {C : ℚ} (hC : 1 ≤ C) (hsolve : solve.correct (erasureBudget C))
    (cutoff : ℕ) (hcutoff : (cutoff : ℚ) ≤ C * n)
    {X : Matrix (Fin n) (Fin n) ℚ} (hX : ButsonTowers.IsSignMatrix X)
    (H : Matrix (Fin n) (Fin n) ℚ) :
    H ∈ repairList solve hn C cutoff X ↔ ButsonTowers.IsHadamard H ∧ editCount X H ≤ cutoff := by
  unfold repairList
  simp only [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨hH, hdist⟩ := h
  by_cases h1 : n = 1
  · subst n
    rw [if_pos rfl]
    let a : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 1
    let b : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => -1
    change H ∈ ({a,b} : Finset (Matrix (Fin 1) (Fin 1) ℚ))
    rcases hH.2.1 0 0 with h | h
    · have he : H = a := by
        ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        subst i
        subst j
        exact h
      rw [he]
      exact Finset.mem_insert_self _ _
    · have he : H = b := by
        ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        subst i
        subst j
        exact h
      rw [he]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [if_neg h1]
  by_cases ht : editCount X H = 0
  · have he := (editCount_eq_zero_iff X H).mp ht
    simp [he]
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  have htC : (editCount X H : ℚ) ≤ C * order (Fin n) := by
    simp only [order, Fintype.card_fin]
    exact (by exact_mod_cast hdist : (editCount X H : ℚ) ≤ cutoff).trans hcutoff
  have hn' : 0 < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨r, hadm, hagree⟩ := exists_preserving_record hX hH hC (Nat.pos_of_ne_zero ht) htC
    (cubicLength_pos C (Fintype.card (Fin n))) (innerLength_pos C)
    (rowLength_pos C (Fintype.card (Fin n))) (cubicLength_bound C hC hn')
    (innerLength_bound C hC) (rowLength_bound C hC (Fintype.card (Fin n)))
  have hr : r ∈ acceptedRecords C X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm⟩
  refine ⟨r, hr, ?_⟩
  let S (i j : Fin n) := signBit (H i j)
  have hSH : completionMatrix S = H := by
    ext i j
    exact signEntry_signBit (hH.2.1 i j)
  apply Finset.mem_image.mpr
  refine ⟨S, List.mem_toFinset.mpr ?_, hSH⟩
  apply (hsolve _ (acceptedRecord_budget hn C X hr) S).mpr
  apply (erasedProblem_completes_iff hn C hX r S).mpr
  rw [hSH]
  exact ⟨hH, fun i j hg => (hagree i j hg).symm⟩

theorem repairList_exists (hAlg : PrescribedErasureListing) {n : ℕ} (hn : 0 < n)
    {C : ℚ} (hC : 1 ≤ C) (cutoff : ℕ) (hcutoff : (cutoff : ℚ) ≤ C * n)
    {X : Matrix (Fin n) (Fin n) ℚ} (hX : ButsonTowers.IsSignMatrix X) :
    ∃ solve : ErasureSolver, ∀ H,
      H ∈ repairList solve hn C cutoff X ↔ ButsonTowers.IsHadamard H ∧ editCount X H ≤ cutoff := by
  obtain ⟨K, d, h⟩ := hAlg
  obtain ⟨solve, _, hsolve, _⟩ := h (erasureBudget C) (by exact_mod_cast budget_pos C)
  exact ⟨solve, mem_repairList_iff solve hn hC hsolve cutoff hcutoff hX⟩

/-- Use an integer upper bound for the record search and retain the exact real radius
in the final filter. -/
theorem repairList_real_radius (hAlg : PrescribedErasureListing) {n : ℕ} (hn : 0 < n)
    {C : ℝ} (hC : 1 ≤ C) {X : Matrix (Fin n) (Fin n) ℚ} (hX : ButsonTowers.IsSignMatrix X) :
    ∃ solve : ErasureSolver, ∀ H,
      H ∈ repairList solve hn (↑⌈C⌉₊ : ℚ) ⌊C * (n : ℝ)⌋₊ X ↔
        ButsonTowers.IsHadamard H ∧ (editCount X H : ℝ) ≤ C * n := by
  have hC' : 1 ≤ ⌈C⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hfloor : ⌊C * (n : ℝ)⌋₊ ≤ ⌈C⌉₊ * n := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
  obtain ⟨solve, hsolve⟩ := repairList_exists hAlg hn (by exact_mod_cast hC' :
    (1 : ℚ) ≤ (⌈C⌉₊ : ℕ)) _ (by exact_mod_cast hfloor) hX
  refine ⟨solve, fun H => (hsolve H).trans ?_⟩
  rw [Nat.le_floor_iff (by positivity : 0 ≤ C * (n : ℝ))]

theorem repairList_empty_iff (solve : ErasureSolver) {n : ℕ} (hn : 0 < n)
    {C : ℚ} (hC : 1 ≤ C) (hsolve : solve.correct (erasureBudget C))
    (cutoff : ℕ) (hcutoff : (cutoff : ℚ) ≤ C * n)
    {X : Matrix (Fin n) (Fin n) ℚ} (hX : ButsonTowers.IsSignMatrix X) :
    repairList solve hn C cutoff X = ∅ ↔
      ¬ ∃ H, ButsonTowers.IsHadamard H ∧ editCount X H ≤ cutoff := by
  have hmem := mem_repairList_iff solve hn hC hsolve cutoff hcutoff hX
  simp [Finset.eq_empty_iff_forall_notMem, hmem]

/-- An empty list certifies absence in the radius. A nonempty list gives the
globally nearest distance because every target nearer than its minimum is in the radius. -/
theorem repairList_nearest (solve : ErasureSolver) {n : ℕ} (hn : 0 < n)
    {C : ℚ} (hC : 1 ≤ C) (hsolve : solve.correct (erasureBudget C))
    (cutoff : ℕ) (hcutoff : (cutoff : ℚ) ≤ C * n)
    {X : Matrix (Fin n) (Fin n) ℚ} (hX : ButsonTowers.IsSignMatrix X)
    (hL : (repairList solve hn C cutoff X).Nonempty) :
    ∃ H ∈ repairList solve hn C cutoff X, ∀ H',
      ButsonTowers.IsHadamard H' → editCount X H ≤ editCount X H' := by
  obtain ⟨H, hH, hmin⟩ := Finset.exists_min_image _ (editCount X) hL
  refine ⟨H, hH, fun K hK => ?_⟩
  have hmem := mem_repairList_iff solve hn hC hsolve cutoff hcutoff hX
  have hHd := ((hmem H).mp hH).2
  by_cases hk : editCount X K ≤ cutoff
  · exact hmin K ((hmem K).mpr ⟨hK, hk⟩)
  · exact hHd.trans (le_of_lt (lt_of_not_ge hk))

theorem acceptedRecords_card_le {n : ℕ} (C : ℚ) (X : Matrix (Fin n) (Fin n) ℚ) :
    (acceptedRecords C X).card ≤ Fintype.card (RepairRecord (Fin n) C) :=
  Finset.card_le_univ _

theorem repairList_card_bound (hBound : PrescribedErasureListBound) (solve : ErasureSolver)
    {n : ℕ} (hn : 0 < n) (C : ℚ) (hsolve : solve.correct (erasureBudget C))
    (cutoff : ℕ) (X : Matrix (Fin n) (Fin n) ℚ) :
    ((repairList solve hn C cutoff X).card : ℝ) ≤
      2 + Fintype.card (RepairRecord (Fin n) C) * (2 : ℝ) ^ (2 * (erasureBudget C : ℝ) ^ 2) := by
  let B := (2 : ℝ) ^ (2 * (erasureBudget C : ℝ) ^ 2)
  have hB : 0 ≤ B := by unfold B; positivity
  let R := acceptedRecords C X
  have hPer (r : RepairRecord (Fin n) C) (hr : r ∈ R) :
      ((recordCandidates solve hn C X r).card : ℝ) ≤ B := by
    have hB' : (1 : ℚ) ≤ (erasureBudget C : ℚ) := by exact_mod_cast budget_pos C
    have hh := acceptedRecord_budget hn C X hr
    have h := hBound (erasedProblem hn C X r) _ hB' hh
      (solve (erasedProblem hn C X r)).toFinset
      (fun H hH => (hsolve _ hh H).mp (List.mem_toFinset.mp hH))
    have hle : (recordCandidates solve hn C X r).card ≤
        (solve (erasedProblem hn C X r)).toFinset.card := Finset.card_image_le
    exact ((Nat.cast_le (α := ℝ)).mpr hle).trans (by simpa [B] using h)
  have hUnion : ((R.biUnion (recordCandidates solve hn C X)).card : ℝ) ≤ (R.card : ℝ) * B := by
    have h := Finset.card_biUnion_le (s := R) (t := recordCandidates solve hn C X)
    refine (by exact_mod_cast h : _ ≤ (∑ r ∈ R, ((recordCandidates solve hn C X r).card : ℝ))).trans ?_
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hPer
  unfold repairList
  by_cases h1 : n = 1
  · rw [if_pos h1]
    let a : Matrix (Fin n) (Fin n) ℚ := fun _ _ => 1
    let b : Matrix (Fin n) (Fin n) ℚ := fun _ _ => -1
    have hp : ({a, b} : Finset (Matrix (Fin n) (Fin n) ℚ)).card ≤ 2 := by
      calc
        _ ≤ ({b} : Finset (Matrix (Fin n) (Fin n) ℚ)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by rw [Finset.card_singleton]
    have hle : ((Finset.filter (fun H => ButsonTowers.IsHadamard H ∧ editCount X H ≤ cutoff)
        ({a,b} : Finset (Matrix (Fin n) (Fin n) ℚ))).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hp
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hB))
  · rw [if_neg h1]
    have hle : ((Finset.filter (fun H => ButsonTowers.IsHadamard H ∧ editCount X H ≤ cutoff)
        (insert X (R.biUnion (recordCandidates solve hn C X)))).card : ℝ) ≤
          ((R.biUnion (recordCandidates solve hn C X)).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)
    have hcard : (R.card : ℝ) ≤ Fintype.card (RepairRecord (Fin n) C) := by
      exact_mod_cast acceptedRecords_card_le C X
    linarith [hle, hUnion, mul_le_mul_of_nonneg_right hcard hB]

/-- The published machine may be used on every accepted record. The sum of
the certified step limits is bounded by the record count times the per-call
limit, with an absolute polynomial exponent in the per-call limit. -/
theorem repairList_erasure_work (hAlg : PrescribedErasureListing) :
    ∃ K d : ℕ, ∀ {n : ℕ} (hn : 0 < n) (C : ℚ),
      ∃ (solve : ErasureSolver)
        (machine : Turing.TM2ComputableAux (Option Bool) (Option Bool)),
        solve.correct (erasureBudget C) ∧
        ∀ X : Matrix (Fin n) (Fin n) ℚ,
          let cost := ⌈(2 : ℝ) ^ (20 * (erasureBudget C : ℝ) ^ 2)⌉₊ * K * n ^ d
          (∀ r ∈ acceptedRecords C X,
            let P := erasedProblem hn C X r
            Nonempty (Turing.TM2OutputsInTime machine.tm (P.input.map machine.inputAlphabet.symm)
              (some ((P.output (solve P)).map machine.outputAlphabet.symm)) cost)) ∧
          (∑ _r ∈ acceptedRecords C X, cost) ≤ Fintype.card (RepairRecord (Fin n) C) * cost := by
  obtain ⟨K, d, h⟩ := hAlg
  refine ⟨K, d, fun {n} hn C => ?_⟩
  obtain ⟨solve, machine, hsolve, htime⟩ :=
    h (erasureBudget C) (by exact_mod_cast budget_pos C)
  refine ⟨solve, machine, hsolve, fun X => ⟨?_, ?_⟩⟩
  · intro r hr
    exact htime _ (acceptedRecord_budget hn C X hr)
  · simp only [Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (acceptedRecords_card_le C X)

end

end ListRepair
