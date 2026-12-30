import TensorRepair.Excess
import TensorRepair.RationalLP

open Matrix
open scoped BigOperators

namespace TensorRepair

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- The tiles of the finite linear program. A real sign has a unique rational sign preimage. -/
@[ext] structure SignSquare (I : Type*) where
  val : Matrix I I ℚ
  sign : ButsonTowers.IsSignMatrix val

noncomputable instance : Fintype (SignSquare I) := by
  classical
  refine Fintype.ofInjective (fun Y : SignSquare I => fun i j : I => decide (Y.val i j = 1)) ?_
  intro Y Z h
  apply SignSquare.ext
  ext i j
  have h := congrFun (congrFun h i) j
  rcases Y.sign i j with a | a <;> rcases Z.sign i j with b | b <;>
    simp_all

omit [Fintype I] [DecidableEq I] in
theorem real_signSquare_preimage (Y : Matrix I I ℝ) (hY : ∀ i j, Y i j = 1 ∨ Y i j = -1) :
    ∃! T : SignSquare I, ∀ i j, (T.val i j : ℝ) = Y i j := by
  classical
  let T : SignSquare I := ⟨fun i j => if Y i j = 1 then 1 else -1, fun i j => by
    by_cases h : Y i j = 1 <;> simp [h]⟩
  have hT : ∀ i j, (T.val i j : ℝ) = Y i j := by
    intro i j
    rcases hY i j with h | h <;> norm_num [T, h]
  refine ⟨T, hT, ?_⟩
  intro U hU
  apply SignSquare.ext
  ext i j
  exact_mod_cast (hU i j).trans (hT i j).symm

/-- A finite law with real weights. The tile Grams and distances have exact rational entries. -/
structure RealGramLaw (Y : Ω → Matrix I I ℚ) (w : Ω → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  normalized : ∑ z, w z = 1
  sign : ∀ z, ButsonTowers.IsSignMatrix (Y z)
  row : ∀ i j, ∑ z, w z * ((Y z * (Y z)ᵀ) i j : ℝ) =
    (((order I • (1 : Matrix I I ℚ)) i j : ℚ) : ℝ)
  column : ∀ i j, ∑ z, w z * (((Y z)ᵀ * Y z) i j : ℝ) =
    (((order I • (1 : Matrix I I ℚ)) i j : ℚ) : ℝ)

noncomputable def realExpectedDistance (X : Matrix I I ℚ)
    (Y : Ω → Matrix I I ℚ) (w : Ω → ℝ) : ℝ :=
  ∑ z, w z * (distance X (Y z) : ℝ)

theorem ratGramLaw_iff_real {Y : Ω → Matrix I I ℚ} {w : Ω → ℚ} :
    GramLaw Y w ↔ RealGramLaw Y (fun z => (w z : ℝ)) := by
  constructor
  · intro h
    refine ⟨fun z => by exact_mod_cast h.nonneg z, by exact_mod_cast h.normalized, h.sign, ?_, ?_⟩
    · intro i j
      have hr : (∑ z, w z * (Y z * (Y z)ᵀ) i j) = (order I • (1 : Matrix I I ℚ)) i j := by
        simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          (congrArg (fun M : Matrix I I ℚ => M i j) h.row)
      exact_mod_cast hr
    · intro i j
      have hc : (∑ z, w z * ((Y z)ᵀ * Y z) i j) = (order I • (1 : Matrix I I ℚ)) i j := by
        simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          (congrArg (fun M : Matrix I I ℚ => M i j) h.column)
      exact_mod_cast hc
  · intro h
    refine ⟨fun z => by exact_mod_cast h.nonneg z, by exact_mod_cast h.normalized, h.sign, ?_, ?_⟩
    · ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact_mod_cast h.row i j
    · ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact_mod_cast h.column i j

omit [DecidableEq I] in
theorem realExpectedDistance_cast (X : Matrix I I ℚ) (Y : Ω → Matrix I I ℚ) (w : Ω → ℚ) :
    realExpectedDistance X Y (fun z => (w z : ℝ)) = (expectedDistance X Y w : ℝ) := by
  simp [realExpectedDistance, expectedDistance]

/-- Summing weights over fibers preserves expectations of every function of the tile. -/
theorem realGramLaw_merge {Y : Ω → Matrix I I ℚ} {w : Ω → ℝ} (h : RealGramLaw Y w) :
    ∃ v : SignSquare I → ℝ, RealGramLaw SignSquare.val v ∧
      ∀ f : Matrix I I ℚ → ℝ, (∑ T, v T * f T.val) = ∑ z, w z * f (Y z) := by
  classical
  let T (z : Ω) : SignSquare I := ⟨Y z, h.sign z⟩
  let v (A : SignSquare I) := ∑ z ∈ Finset.univ.filter (fun z => T z = A), w z
  have hexp (f : Matrix I I ℚ → ℝ) : (∑ A, v A * f A.val) = ∑ z, w z * f (Y z) := by
    simp only [v, Finset.sum_mul]
    calc
      _ = ∑ A : SignSquare I, ∑ z ∈ Finset.univ.filter (fun z => T z = A), w z * f (T z).val := by
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      _ = _ := Finset.sum_fiberwise Finset.univ T _
  refine ⟨v, ⟨fun A => Finset.sum_nonneg (fun z _ => h.nonneg z), ?_, SignSquare.sign, ?_, ?_⟩, hexp⟩
  · simpa using (hexp (fun _ => 1)).trans (by simpa using h.normalized)
  · intro i j
    exact (hexp (fun A => ((A * Aᵀ) i j : ℝ))).trans (h.row i j)
  · intro i j
    exact (hexp (fun A => ((Aᵀ * A) i j : ℝ))).trans (h.column i j)

def realGramFeasible (I : Type*) [Fintype I] [DecidableEq I] : Set (SignSquare I → ℝ) :=
  {w | RealGramLaw SignSquare.val w}

abbrev GramEquation (I : Type*) := Option ((I × I) ⊕ (I × I))

private def gramCoefficients : Matrix (GramEquation I) (SignSquare I) ℚ
  | none, _ => 1
  | some (.inl (i, j)), Y => (Y.val * Y.valᵀ) i j
  | some (.inr (i, j)), Y => (Y.valᵀ * Y.val) i j

private def gramTarget : GramEquation I → ℚ
  | none => 1
  | some (.inl (i, j)) | some (.inr (i, j)) => (order I • (1 : Matrix I I ℚ)) i j

private theorem gramFeasible_eq :
    realGramFeasible I = RationalLP.feasible gramCoefficients gramTarget := by
  ext w
  constructor
  · intro h
    refine ⟨h.nonneg, funext fun k => ?_⟩
    rcases k with _ | (⟨i, j⟩ | ⟨i, j⟩)
    · simpa [mulVec, dotProduct, gramCoefficients, gramTarget] using h.normalized
    · simpa [mulVec, dotProduct, gramCoefficients, gramTarget, mul_comm] using h.row i j
    · simpa [mulVec, dotProduct, gramCoefficients, gramTarget, mul_comm] using h.column i j
  · intro h
    refine ⟨h.1, ?_, SignSquare.sign, ?_, ?_⟩
    · simpa [mulVec, dotProduct, gramCoefficients, gramTarget] using congrFun h.2 none
    · intro i j
      simpa [mulVec, dotProduct, gramCoefficients, gramTarget, mul_comm] using
        congrFun h.2 (some (.inl (i, j)))
    · intro i j
      simpa [mulVec, dotProduct, gramCoefficients, gramTarget, mul_comm] using
        congrFun h.2 (some (.inr (i, j)))

theorem realGramFeasible_compact : IsCompact (realGramFeasible I) := by
  rw [gramFeasible_eq]
  exact RationalLP.compact_feasible _ _ none (fun _ => rfl) rfl

/-- The real LP attains its minimum at rational weights, and that value is the existing infimum. -/
theorem realLP_minimum {I : Type} [Fintype I] [DecidableEq I] {X H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H) :
    ∃ q : SignSquare I → ℚ,
      GramLaw SignSquare.val q ∧
      (fun a => (q a : ℝ)) ∈ (realGramFeasible I).extremePoints ℝ ∧
      IsLeast {c : ℝ | ∃ w ∈ realGramFeasible I, c = realExpectedDistance X SignSquare.val w}
        (sInf (fractionalCosts X)) ∧
      (expectedDistance X SignSquare.val q : ℝ) = sInf (fractionalCosts X) := by
  let c (Y : SignSquare I) := distance X Y.val
  obtain ⟨w₀, hw₀, _⟩ := realGramLaw_merge (ratGramLaw_iff_real.mp (singleton_law hH))
  have hne : (RationalLP.feasible gramCoefficients gramTarget : Set (SignSquare I → ℝ)).Nonempty := by
    rw [← gramFeasible_eq]
    exact ⟨w₀, hw₀⟩
  obtain ⟨q, hq, hmin, hext⟩ := RationalLP.exists_rational_minimizer _ _ c none (fun _ => rfl) rfl hne
  rw [← gramFeasible_eq] at hq hmin hext
  have hq' := (ratGramLaw_iff_real (Y := SignSquare.val) (w := q)).mpr hq
  have hleast : IsLeast (fractionalCosts X) (expectedDistance X SignSquare.val q : ℝ) := by
    refine ⟨⟨SignSquare I, inferInstance, SignSquare.val, q, hq', rfl⟩, ?_⟩
    rintro v ⟨Ω', inst, Y, w, h, rfl⟩
    obtain ⟨p, hp, he⟩ := realGramLaw_merge (ratGramLaw_iff_real.mp h)
    have he' := he (fun A => (distance X A : ℝ))
    have hl := hmin (a := p) hp
    change RationalLP.objective c (fun i => (q i : ℝ)) ≤ RationalLP.objective c p at hl
    have hob (v : SignSquare I → ℝ) :
        RationalLP.objective c v = realExpectedDistance X SignSquare.val v := by
      simp [RationalLP.objective, dotProduct, realExpectedDistance, c, mul_comm]
    rw [hob, hob, realExpectedDistance_cast] at hl
    exact hl.trans_eq (he'.trans (realExpectedDistance_cast X Y w))
  refine ⟨q, hq', hext, ?_, hleast.csInf_eq.symm⟩
  rw [hleast.csInf_eq]
  refine ⟨⟨_, hq, (realExpectedDistance_cast X SignSquare.val q).symm⟩, ?_⟩
  rintro v ⟨w, hw, rfl⟩
  have hl := hmin (a := w) hw
  change RationalLP.objective c (fun i => (q i : ℝ)) ≤ RationalLP.objective c w at hl
  simpa [RationalLP.objective, dotProduct, realExpectedDistance, expectedDistance, c, mul_comm] using hl

theorem realLP_lower_for_law {I : Type} [Fintype I] [DecidableEq I]
    {X H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    {Y : Ω → Matrix I I ℚ} {w : Ω → ℝ} (h : RealGramLaw Y w) :
    sInf (fractionalCosts X) ≤ realExpectedDistance X Y w := by
  obtain ⟨_, _, _, hmin, _⟩ := realLP_minimum (X := X) hH
  obtain ⟨v, hv, he⟩ := realGramLaw_merge h
  exact hmin.2 ⟨v, hv, (he (fun T => (distance X T : ℝ))).symm⟩

noncomputable def realGramPairing (R : Matrix I I ℝ) (G : Matrix I I ℚ) : ℝ :=
  ∑ i, ∑ j, R i j * (G i j : ℝ)

omit [DecidableEq I] in
theorem realGramPairing_symmetric (R : Matrix I I ℝ) {G : Matrix I I ℚ}
    (hG : Gᵀ = G) : realGramPairing ((1 / 2 : ℝ) • (R + Rᵀ)) G = realGramPairing R G := by
  have ht : realGramPairing Rᵀ G = realGramPairing R G := by
    unfold realGramPairing
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he := congrArg (fun M : Matrix I I ℚ => M i j) hG
    simp only [Matrix.transpose_apply] at he ⊢
    rw [he]
  simpa only [realGramPairing, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] using
    (show (1 / 2 : ℝ) * (realGramPairing R G + realGramPairing Rᵀ G) =
      realGramPairing R G by rw [ht]; ring)

omit [DecidableEq I] in
theorem realDual_symmetrize (R C : Matrix I I ℝ) (Y : Matrix I I ℚ) :
    let R' := (1 / 2 : ℝ) • (R + Rᵀ)
    let C' := (1 / 2 : ℝ) • (C + Cᵀ)
    realGramPairing R' (Y * Yᵀ) = realGramPairing R (Y * Yᵀ) ∧
      realGramPairing C' (Yᵀ * Y) = realGramPairing C (Yᵀ * Y) ∧
      Matrix.trace R' = Matrix.trace R ∧ Matrix.trace C' = Matrix.trace C := by
  refine ⟨realGramPairing_symmetric R (by simp [Matrix.transpose_mul]),
    realGramPairing_symmetric C (by simp [Matrix.transpose_mul]), ?_, ?_⟩
  · simp [Matrix.trace_smul, Matrix.trace_add]
    ring
  · simp [Matrix.trace_smul, Matrix.trace_add]
    ring

theorem realWeakDual {Y : Ω → Matrix I I ℚ} {w : Ω → ℝ} (h : RealGramLaw Y w)
    (X : Matrix I I ℚ) (R C : Matrix I I ℝ) (lower : ℝ)
    (cert : ∀ z, lower + realGramPairing R (Y z * (Y z)ᵀ) +
      realGramPairing C ((Y z)ᵀ * Y z) ≤ (distance X (Y z) : ℝ)) :
    lower + (Fintype.card I : ℝ) * Matrix.trace R +
      (Fintype.card I : ℝ) * Matrix.trace C ≤ realExpectedDistance X Y w := by
  have hp (M : Matrix I I ℝ) (G : Ω → Matrix I I ℚ)
      (hG : ∀ i j, ∑ z, w z * (G z i j : ℝ) =
        (((order I • (1 : Matrix I I ℚ)) i j : ℚ) : ℝ)) :
      (∑ z, w z * realGramPairing M (G z)) = (Fintype.card I : ℝ) * Matrix.trace M := by
    simp only [realGramPairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, ∑ j, M i j * (∑ z, w z * (G z i j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ i, ∑ j, if i = j then (Fintype.card I : ℝ) * M i j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hG i j]
        by_cases hij : i = j <;> simp [Matrix.smul_apply, order, hij, mul_comm]
      _ = _ := by
        simp [Matrix.trace, Finset.mul_sum]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (cert z) (h.nonneg z)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul (f := w), h.normalized, one_mul,
    hp R _ h.row, hp C _ h.column] at hsum
  exact hsum

theorem realLP_dual_lower {I : Type} [Fintype I] [DecidableEq I] {X H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (R C : Matrix I I ℝ) (lower : ℝ)
    (cert : ∀ Y : SignSquare I, lower + realGramPairing R (Y.val * Y.valᵀ) +
      realGramPairing C (Y.valᵀ * Y.val) ≤ (distance X Y.val : ℝ)) :
    lower + (Fintype.card I : ℝ) * Matrix.trace R +
      (Fintype.card I : ℝ) * Matrix.trace C ≤ sInf (fractionalCosts X) := by
  obtain ⟨q, hq, _, _, hcost⟩ := realLP_minimum (X := X) hH
  rw [← hcost, ← realExpectedDistance_cast]
  exact realWeakDual (ratGramLaw_iff_real.mp hq) X R C lower cert

end TensorRepair
