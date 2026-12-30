import ListRepair.Growth

/-! A common search bound for all input squares of a given order.
The proposal count includes repeated answers, even within one solver call. -/
open Finset Turing
noncomputable section
namespace ListRepair

abbrev Machine := TM2ComputableAux (Option Bool) (Option Bool)

def returnsWithin (M : Machine) (solve : ErasureSolver) (P : ErasureProblem) (m : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (P.input.map M.inputAlphabet.symm)
    (some ((P.output (solve P)).map M.outputAlphabet.symm)) m)

def proposals (solve : ErasureSolver) {n : ℕ} (hn : 0 < n) (C : ℚ)
    (X : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  2 + ∑ r ∈ acceptedRecords C X, (solve (erasedProblem hn C X r)).length

theorem output_card_le (solve : ErasureSolver) {n : ℕ} (hn : 0 < n) (C : ℚ)
    (k : ℕ) (X : Matrix (Fin n) (Fin n) ℚ) :
    (repairList solve hn C k X).card ≤ proposals solve hn C X := by
  classical
  let R := acceptedRecords C X
  have h (r : RepairRecord (Fin n) C) (_ : r ∈ R) :
      (recordCandidates solve hn C X r).card ≤ (solve (erasedProblem hn C X r)).length :=
    card_image_le.trans (List.toFinset_card_le _)
  have hu := (card_biUnion_le (s := R) (t := recordCandidates solve hn C X)).trans (sum_le_sum h)
  unfold repairList proposals
  dsimp only
  refine (card_filter_le _ _).trans ?_
  split
  · let a : Matrix (Fin n) (Fin n) ℚ := fun _ _ => 1
    let b : Matrix (Fin n) (Fin n) ℚ := fun _ _ => -1
    have hcard : ({a,b} : Finset (Matrix (Fin n) (Fin n) ℚ)).card ≤ 2 := by
      calc
        _ ≤ ({b} : Finset (Matrix (Fin n) (Fin n) ℚ)).card + 1 := card_insert_le _ _
        _ = 2 := by rw [card_singleton]
    exact hcard.trans (Nat.le_add_right _ _)
  · refine (card_insert_le _ _).trans ?_
    unfold R at hu
    omega

def proposalBound (C : ℚ) (M : Machine) (m : ℕ → ℕ) (n : ℕ) :=
  2 + Fintype.card (RepairRecord (Fin n) C) * (n^2 + m n * pushBound M.tm)

theorem proposals_le (solve : ErasureSolver) {n : ℕ} (hn : 0 < n) (C : ℚ)
    (X : Matrix (Fin n) (Fin n) ℚ) (M : Machine) (m : ℕ → ℕ)
    (ht : ∀ r ∈ acceptedRecords C X, returnsWithin M solve (erasedProblem hn C X r) (m n)) :
    proposals solve hn C X ≤ proposalBound C M m n := by
  have h (r : RepairRecord (Fin n) C) (hr : r ∈ acceptedRecords C X) :
      (solve (erasedProblem hn C X r)).length ≤ n^2 + m n * pushBound M.tm := by
    exact (le_mul_of_one_le_right (Nat.zero_le _) (Nat.le_add_right 1 _)).trans
      (solver_length (erasedProblem hn C X r) solve M (m n) (ht r hr))
  unfold proposals proposalBound
  refine Nat.add_le_add_left ((sum_le_sum h).trans ?_) _
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (acceptedRecords_card_le C X)

theorem proposal_growth (C : ℚ) (M : Machine) {m : ℕ → ℕ} (hm : Quasipolynomial m) :
    Quasipolynomial (proposalBound C M m) :=
  (Quasipolynomial.const 2).add ((Quasipolynomial.records C).mul
    ((Quasipolynomial.arg.pow 2).add (hm.mul (Quasipolynomial.const (pushBound M.tm)))))

/-- The loop indices for cubic samples, inner draw estimates and
quantile comparisons on both axes. -/
abbrev SampleTasks (n : ℕ) (C : ℚ) :=
  (Fin n × Fin n × Fin (cubicLength C n)) ⊕
  (Bool × Fin n × Fin (rowLength C n) × Fin (innerLength C)) ⊕
  (Bool × Fin n × Fin (rowLength C n) × Fin (rowLength C n))

theorem sample_tasks_card (n : ℕ) (C : ℚ) :
    Fintype.card (SampleTasks n C) = n^2*cubicLength C n +
      2*n*rowLength C n*innerLength C + 2*n*rowLength C n*rowLength C n := by
  simp [SampleTasks]
  ring

theorem sample_tasks_growth (C : ℚ) :
    Quasipolynomial (fun n => Fintype.card (SampleTasks n C)) := by
  have hl := Quasipolynomial.logLength
  have ha := Quasipolynomial.arg
  have hb := Quasipolynomial.const 2
  have hc : Quasipolynomial (cubicLength C) :=
    (Quasipolynomial.const _).mul (hb.mul hl)
  have hs : Quasipolynomial (rowLength C) := (Quasipolynomial.const _).mul hl
  simp_rw [sample_tasks_card]
  exact (((ha.pow 2).mul hc).add (((hb.mul ha).mul hs).mul (Quasipolynomial.const _))).add
    (((hb.mul ha).mul hs).mul hs)

/-- Per record, allow a full square of cell tests and a cubic loop
for both Grams and the matrix product, in addition to the sample tasks.
For verification visit every dot product and every entry. For duplicate
removal allow a full entry comparison for every ordered pair of answers. -/
def searchWork {n : ℕ} (hn : 0 < n) (C : ℚ) (X : Matrix (Fin n) (Fin n) ℚ)
    (solve : ErasureSolver) (m : ℕ → ℕ) : ℕ :=
  Fintype.card (RepairRecord (Fin n) C) * (Fintype.card (SampleTasks n C) + n^2 + 3*n^3) +
  (∑ _r ∈ acceptedRecords C X, m n) +
  proposals solve hn C X * (n^3 + n^2) + (proposals solve hn C X)^2 * n^2

def searchBound (C : ℚ) (M : Machine) (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  Fintype.card (RepairRecord (Fin n) C) * (Fintype.card (SampleTasks n C) + n^2 + 3*n^3) +
  Fintype.card (RepairRecord (Fin n) C) * m n +
  proposalBound C M m n * (n^3 + n^2) + (proposalBound C M m n)^2 * n^2

theorem search_work_le (solve : ErasureSolver) {n : ℕ} (hn : 0 < n) (C : ℚ)
    (X : Matrix (Fin n) (Fin n) ℚ) (M : Machine) (m : ℕ → ℕ)
    (ht : ∀ r ∈ acceptedRecords C X, returnsWithin M solve (erasedProblem hn C X r) (m n)) :
    searchWork hn C X solve m ≤ searchBound C M m n := by
  have h := proposals_le solve hn C X M m ht
  have hc := acceptedRecords_card_le C X
  unfold searchWork searchBound
  rw [sum_const,smul_eq_mul]
  gcongr

theorem search_growth (C : ℚ) (M : Machine) {m : ℕ → ℕ} (hm : Quasipolynomial m) :
    Quasipolynomial (searchBound C M m) := by
  have hr := Quasipolynomial.records C
  have h2 := Quasipolynomial.arg.pow 2
  have h3 := Quasipolynomial.arg.pow 3
  have hp := proposal_growth C M hm
  have hs := ((sample_tasks_growth C).add h2).add ((Quasipolynomial.const 3).mul h3)
  exact (((hr.mul hs).add (hr.mul hm)).add (hp.mul (h3.add h2))).add ((hp.pow 2).mul h2)


/-- For fixed radius constant, one solver and one exponent work for
all orders and centres. The count includes possibly repeated outputs. -/
theorem listing_quasipolynomial (hAlg : PrescribedErasureListing) {C : ℝ} (hC : 1 ≤ C) :
    let D := (↑⌈C⌉₊ : ℚ)
    ∃ (solve : ErasureSolver) (M : Machine) (m : ℕ → ℕ) (A : ℕ),
      solve.correct (erasureBudget D) ∧
      ∀ {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℚ}, ButsonTowers.IsSignMatrix X →
        (∀ H, H ∈ repairList solve hn D ⌊C*n⌋₊ X ↔
          ButsonTowers.IsHadamard H ∧ (editCount X H : ℝ) ≤ C*n) ∧
        (∀ r ∈ acceptedRecords D X, returnsWithin M solve (erasedProblem hn D X r) (m n)) ∧
        (2 ≤ n → (repairList solve hn D ⌊C*n⌋₊ X).card + searchWork hn D X solve m ≤
          2^(A * logarithmicLength n ^ 2)) := by
  intro D
  obtain ⟨k,d,h⟩ := hAlg
  obtain ⟨solve,M,hsolve,ht⟩ := h (erasureBudget D) (by exact_mod_cast budget_pos D)
  let c := ⌈(2:ℝ)^(20*((erasureBudget D : ℚ):ℝ)^2)⌉₊ * k
  let m := fun n : ℕ => c * n^d
  have hm : Quasipolynomial m := (Quasipolynomial.const c).mul (Quasipolynomial.arg.pow d)
  obtain ⟨A,hA⟩ := (proposal_growth D M hm).add (search_growth D M hm)
  refine ⟨solve,M,m,A,hsolve,?_⟩
  intro n hn X hX
  have hs (r : RepairRecord (Fin n) D) (hr : r ∈ acceptedRecords D X) :
      returnsWithin M solve (erasedProblem hn D X r) (m n) :=
    ht _ (acceptedRecord_budget hn D X hr)
  refine ⟨?_,hs,?_⟩
  · intro H
    have hc : 1 ≤ ⌈C⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
    have hfloor : ⌊C * (n:ℝ)⌋₊ ≤ ⌈C⌉₊ * n := by
      apply Nat.floor_le_of_le
      push_cast
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
    rw [mem_repairList_iff solve hn (by unfold D; exact_mod_cast hc : 1 ≤ D) hsolve _
      (by unfold D; exact_mod_cast hfloor) hX, Nat.le_floor_iff (by positivity)]
  · intro hn'
    exact (Nat.add_le_add ((output_card_le solve hn D _ X).trans (proposals_le solve hn D X M m hs))
      (search_work_le solve hn D X M m hs)).trans (hA n hn')

end ListRepair
