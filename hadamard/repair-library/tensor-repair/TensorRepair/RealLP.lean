import TensorRepair.Ascii
import TensorRepair.Excess
import TensorRepair.RationalLP

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]

/-- The tiles of the finite linear program. A real sign has a unique rational sign preimage. -/
@[ext] structure SignSquare (I : Type*) where
  val : Matrix I I Rat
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
theorem real_signSquare_preimage (Y : Matrix I I Real) (hY : forall i j, Y i j = 1 \/ Y i j = -1) :
    ExistsUnique (fun T : SignSquare I => forall i j, (T.val i j : Real) = Y i j) := by
  classical
  let T : SignSquare I := ctor[fun i j => if Y i j = 1 then 1 else -1, fun i j => by
    by_cases h : Y i j = 1 <;> simp [h]]
  have hT : forall i j, (T.val i j : Real) = Y i j := by
    intro i j
    rcases hY i j with h | h <;> norm_num [T, h]
  refine ctor[T, hT, ?_]
  intro U hU
  apply SignSquare.ext
  ext i j
  exact_mod_cast (hU i j).trans (hT i j).symm

/-- A finite law with real weights. The tile Grams and distances have exact rational entries. -/
structure RealGramLaw (Y : O -> Matrix I I Rat) (w : O -> Real) : Prop where
  nonneg : forall z, 0 <= w z
  normalized : sum z, w z = 1
  sign : forall z, ButsonTowers.IsSignMatrix (Y z)
  row : forall i j, sum z, w z * ((Y z * (Y z)^T) i j : Real) =
    (((order I #* (1 : Matrix I I Rat)) i j : Rat) : Real)
  column : forall i j, sum z, w z * (((Y z)^T * Y z) i j : Real) =
    (((order I #* (1 : Matrix I I Rat)) i j : Rat) : Real)

noncomputable def realExpectedDistance (X : Matrix I I Rat)
    (Y : O -> Matrix I I Rat) (w : O -> Real) : Real :=
  sum z, w z * (distance X (Y z) : Real)

theorem ratGramLaw_iff_real {Y : O -> Matrix I I Rat} {w : O -> Rat} :
    GramLaw Y w <-> RealGramLaw Y (fun z => (w z : Real)) := by
  constructor
  next =>
    intro h
    refine ctor[fun z => by exact_mod_cast h.nonneg z, by exact_mod_cast h.normalized, h.sign, ?_, ?_]
    next =>
      intro i j
      have hr : (sum z, w z * (Y z * (Y z)^T) i j) = (order I #* (1 : Matrix I I Rat)) i j := by
        simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          (congrArg (fun M : Matrix I I Rat => M i j) h.row)
      exact_mod_cast hr
    next =>
      intro i j
      have hc : (sum z, w z * ((Y z)^T * Y z) i j) = (order I #* (1 : Matrix I I Rat)) i j := by
        simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          (congrArg (fun M : Matrix I I Rat => M i j) h.column)
      exact_mod_cast hc
  next =>
    intro h
    refine ctor[fun z => by exact_mod_cast h.nonneg z, by exact_mod_cast h.normalized, h.sign, ?_, ?_]
    next =>
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact_mod_cast h.row i j
    next =>
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact_mod_cast h.column i j

omit [DecidableEq I] in
theorem realExpectedDistance_cast (X : Matrix I I Rat) (Y : O -> Matrix I I Rat) (w : O -> Rat) :
    realExpectedDistance X Y (fun z => (w z : Real)) = (expectedDistance X Y w : Real) := by
  simp [realExpectedDistance, expectedDistance]

/-- Summing weights over fibers preserves expectations of every function of the tile. -/
theorem realGramLaw_merge {Y : O -> Matrix I I Rat} {w : O -> Real} (h : RealGramLaw Y w) :
    exists v : SignSquare I -> Real, RealGramLaw SignSquare.val v /\
      forall f : Matrix I I Rat -> Real, (sum T, v T * f T.val) = sum z, w z * f (Y z) := by
  classical
  let T (z : O) : SignSquare I := ctor[Y z, h.sign z]
  let v (A : SignSquare I) := sum z in Finset.univ.filter (fun z => T z = A), w z
  have hexp (f : Matrix I I Rat -> Real) : (sum A, v A * f A.val) = sum z, w z * f (Y z) := by
    simp only [v, Finset.sum_mul]
    calc
      _ = sum A : SignSquare I, sum z in Finset.univ.filter (fun z => T z = A), w z * f (T z).val := by
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      _ = _ := Finset.sum_fiberwise Finset.univ T _
  refine ctor[v, ctor[fun A => Finset.sum_nonneg (fun z _ => h.nonneg z), ?_, SignSquare.sign, ?_, ?_], hexp]
  next =>
    simpa using (hexp (fun _ => 1)).trans (by simpa using h.normalized)
  next =>
    intro i j
    exact (hexp (fun A => ((A * A^T) i j : Real))).trans (h.row i j)
  next =>
    intro i j
    exact (hexp (fun A => ((A^T * A) i j : Real))).trans (h.column i j)

def realGramFeasible (I : Type*) [Fintype I] [DecidableEq I] : Set (SignSquare I -> Real) :=
  {w | RealGramLaw SignSquare.val w}

abbrev GramEquation (I : Type*) := Option (Sum (I >< I) (I >< I))

private def gramCoefficients : Matrix (GramEquation I) (SignSquare I) Rat
  | none, _ => 1
  | some (.inl (i, j)), Y => (Y.val * Y.val^T) i j
  | some (.inr (i, j)), Y => (Y.val^T * Y.val) i j

private def gramTarget : GramEquation I -> Rat
  | none => 1
  | some (.inl (i, j)) | some (.inr (i, j)) => (order I #* (1 : Matrix I I Rat)) i j

private theorem gramFeasible_eq :
    realGramFeasible I = RationalLP.feasible gramCoefficients gramTarget := by
  ext w
  constructor
  next =>
    intro h
    refine ctor[h.nonneg, funext fun k => ?_]
    cases k with
    | none => simpa [mulVec, dotProduct, gramCoefficients, gramTarget] using h.normalized
    | some side =>
      rcases side with ij | ij
      next =>
        cases ij
        rename_i i j
        simpa [mulVec, dotProduct, gramCoefficients, gramTarget, mul_comm] using h.row i j
      next =>
        cases ij
        rename_i i j
        simpa [mulVec, dotProduct, gramCoefficients, gramTarget, mul_comm] using h.column i j
  next =>
    intro h
    refine ctor[h.1, ?_, SignSquare.sign, ?_, ?_]
    next =>
      simpa [mulVec, dotProduct, gramCoefficients, gramTarget] using congrFun h.2 none
    next =>
      intro i j
      simpa [mulVec, dotProduct, gramCoefficients, gramTarget, mul_comm] using
        congrFun h.2 (some (.inl (i, j)))
    next =>
      intro i j
      simpa [mulVec, dotProduct, gramCoefficients, gramTarget, mul_comm] using
        congrFun h.2 (some (.inr (i, j)))

theorem realGramFeasible_compact : IsCompact (realGramFeasible I) := by
  rw [gramFeasible_eq]
  exact RationalLP.compact_feasible _ _ none (fun _ => rfl) rfl

/-- The real LP attains its minimum at rational weights, and that value is the existing infimum. -/
theorem realLP_minimum {I : Type} [Fintype I] [DecidableEq I] {X H : Matrix I I Rat} (hH : ButsonTowers.IsHadamard H) :
    exists q : SignSquare I -> Rat,
      GramLaw SignSquare.val q /\
      (fun a => (q a : Real)) mem (realGramFeasible I).extremePoints Real /\
      IsLeast {c : Real | exists w, w mem realGramFeasible I /\ c = realExpectedDistance X SignSquare.val w}
        (sInf (fractionalCosts X)) /\
      (expectedDistance X SignSquare.val q : Real) = sInf (fractionalCosts X) := by
  let c (Y : SignSquare I) := distance X Y.val
  have parts := realGramLaw_merge (ratGramLaw_iff_real.mp (singleton_law hH))
  cases parts
  rename_i w0 parts
  cases parts
  rename_i hw0 _
  have hne : (RationalLP.feasible gramCoefficients gramTarget : Set (SignSquare I -> Real)).Nonempty := by
    rw [<- gramFeasible_eq]
    exact ctor[w0, hw0]
  have parts := RationalLP.exists_rational_minimizer _ _ c none (fun _ => rfl) rfl hne
  cases parts
  rename_i q parts
  cases parts
  rename_i hq parts
  cases parts
  rename_i hmin hext
  rw [<- gramFeasible_eq] at hq hmin hext
  have hq' := (ratGramLaw_iff_real (Y := SignSquare.val) (w := q)).mpr hq
  have hleast : IsLeast (fractionalCosts X) (expectedDistance X SignSquare.val q : Real) := by
    refine ctor[ctor[SignSquare I, inferInstance, SignSquare.val, q, hq', rfl], ?_]
    intro v parts
    cases parts
    rename_i O' parts
    cases parts
    rename_i inst parts
    cases parts
    rename_i Y parts
    cases parts
    rename_i w parts
    cases parts
    rename_i h parts
    rcases parts with rfl
    have parts := realGramLaw_merge (ratGramLaw_iff_real.mp h)
    cases parts
    rename_i p parts
    cases parts
    rename_i hp he
    have he' := he (fun A => (distance X A : Real))
    have hl := hmin (a := p) hp
    change RationalLP.objective c (fun i => (q i : Real)) <= RationalLP.objective c p at hl
    have hob (v : SignSquare I -> Real) :
        RationalLP.objective c v = realExpectedDistance X SignSquare.val v := by
      simp [RationalLP.objective, dotProduct, realExpectedDistance, c, mul_comm]
    rw [hob, hob, realExpectedDistance_cast] at hl
    exact hl.trans_eq (he'.trans (realExpectedDistance_cast X Y w))
  refine ctor[q, hq', hext, ?_, hleast.csInf_eq.symm]
  rw [hleast.csInf_eq]
  refine ctor[ctor[_, hq, (realExpectedDistance_cast X SignSquare.val q).symm], ?_]
  intro v parts
  cases parts
  rename_i w parts
  cases parts
  rename_i hw parts
  rcases parts with rfl
  have hl := hmin (a := w) hw
  change RationalLP.objective c (fun i => (q i : Real)) <= RationalLP.objective c w at hl
  simpa [RationalLP.objective, dotProduct, realExpectedDistance, expectedDistance, c, mul_comm] using hl

theorem realLP_lower_for_law {I : Type} [Fintype I] [DecidableEq I]
    {X H : Matrix I I Rat} (hH : ButsonTowers.IsHadamard H)
    {Y : O -> Matrix I I Rat} {w : O -> Real} (h : RealGramLaw Y w) :
    sInf (fractionalCosts X) <= realExpectedDistance X Y w := by
  have parts := realLP_minimum (X := X) hH
  cases parts
  rename_i _ parts
  cases parts
  rename_i _ parts
  cases parts
  rename_i _ parts
  cases parts
  rename_i hmin _
  have parts := realGramLaw_merge h
  cases parts
  rename_i v parts
  cases parts
  rename_i hv he
  exact hmin.2 ctor[v, hv, (he (fun T => (distance X T : Real))).symm]

noncomputable def realGramPairing (R : Matrix I I Real) (G : Matrix I I Rat) : Real :=
  sum i, sum j, R i j * (G i j : Real)

omit [DecidableEq I] in
theorem realGramPairing_symmetric (R : Matrix I I Real) {G : Matrix I I Rat}
    (hG : G^T = G) : realGramPairing ((1 / 2 : Real) #* (R + R^T)) G = realGramPairing R G := by
  have ht : realGramPairing R^T G = realGramPairing R G := by
    unfold realGramPairing
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he := congrArg (fun M : Matrix I I Rat => M i j) hG
    simp only [Matrix.transpose_apply] at he
    simp only [Matrix.transpose_apply]
    rw [he]
  simpa only [realGramPairing, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    add_mul, mul_assoc, Finset.sum_add_distrib, <- Finset.mul_sum] using
    (show (1 / 2 : Real) * (realGramPairing R G + realGramPairing R^T G) =
      realGramPairing R G by rw [ht]; ring)

omit [DecidableEq I] in
theorem realDual_symmetrize (R C : Matrix I I Real) (Y : Matrix I I Rat) :
    let R' := (1 / 2 : Real) #* (R + R^T)
    let C' := (1 / 2 : Real) #* (C + C^T)
    realGramPairing R' (Y * Y^T) = realGramPairing R (Y * Y^T) /\
      realGramPairing C' (Y^T * Y) = realGramPairing C (Y^T * Y) /\
      Matrix.trace R' = Matrix.trace R /\ Matrix.trace C' = Matrix.trace C := by
  refine ctor[realGramPairing_symmetric R (by simp [Matrix.transpose_mul]),
    realGramPairing_symmetric C (by simp [Matrix.transpose_mul]), ?_, ?_]
  next =>
    simp [Matrix.trace_smul, Matrix.trace_add]
    ring
  next =>
    simp [Matrix.trace_smul, Matrix.trace_add]
    ring

theorem realWeakDual {Y : O -> Matrix I I Rat} {w : O -> Real} (h : RealGramLaw Y w)
    (X : Matrix I I Rat) (R C : Matrix I I Real) (lower : Real)
    (cert : forall z, lower + realGramPairing R (Y z * (Y z)^T) +
      realGramPairing C ((Y z)^T * Y z) <= (distance X (Y z) : Real)) :
    lower + (Fintype.card I : Real) * Matrix.trace R +
      (Fintype.card I : Real) * Matrix.trace C <= realExpectedDistance X Y w := by
  have hp (M : Matrix I I Real) (G : O -> Matrix I I Rat)
      (hG : forall i j, sum z, w z * (G z i j : Real) =
        (((order I #* (1 : Matrix I I Rat)) i j : Rat) : Real)) :
      (sum z, w z * realGramPairing M (G z)) = (Fintype.card I : Real) * Matrix.trace M := by
    simp only [realGramPairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = sum i, sum j, M i j * (sum z, w z * (G z i j : Real)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
      _ = sum i, sum j, if i = j then (Fintype.card I : Real) * M i j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hG i j]
        by_cases hij : i = j <;> simp [Matrix.smul_apply, order, hij, mul_comm]
      _ = _ := by
        simp [Matrix.trace, Finset.mul_sum]
  have hsum := Finset.sum_le_sum fun z (_ : z mem Finset.univ) =>
    mul_le_mul_of_nonneg_left (cert z) (h.nonneg z)
  simp only [mul_add, Finset.sum_add_distrib, <- Finset.sum_mul (f := w), h.normalized, one_mul,
    hp R _ h.row, hp C _ h.column] at hsum
  exact hsum

theorem realLP_dual_lower {I : Type} [Fintype I] [DecidableEq I] {X H : Matrix I I Rat} (hH : ButsonTowers.IsHadamard H)
    (R C : Matrix I I Real) (lower : Real)
    (cert : forall Y : SignSquare I, lower + realGramPairing R (Y.val * Y.val^T) +
      realGramPairing C (Y.val^T * Y.val) <= (distance X Y.val : Real)) :
    lower + (Fintype.card I : Real) * Matrix.trace R +
      (Fintype.card I : Real) * Matrix.trace C <= sInf (fractionalCosts X) := by
  have parts := realLP_minimum (X := X) hH
  cases parts
  rename_i q parts
  cases parts
  rename_i hq parts
  cases parts
  rename_i _ parts
  cases parts
  rename_i _ hcost
  rw [<- hcost, <- realExpectedDistance_cast]
  exact realWeakDual (ratGramLaw_iff_real.mp hq) X R C lower cert

end TensorRepair
