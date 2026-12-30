import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace TensorRepair.RationalLP

noncomputable section

variable {K S : Type*} [Fintype K] [Fintype S]

private abbrev castMatrix (A : Matrix K S ℚ) : Matrix K S ℝ :=
  A.map (Rat.castHom ℝ)

/-- The nonnegative solutions of a finite system of rational equations. -/
def feasible (A : Matrix K S ℚ) (b : K → ℚ) : Set (S → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ castMatrix A *ᵥ w = fun k => (b k : ℝ)}

def objective (c : S → ℚ) (w : S → ℝ) : ℝ :=
  (fun i => (c i : ℝ)) ⬝ᵥ w

omit [Fintype K] in
theorem compact_feasible (A : Matrix K S ℚ) (b : K → ℚ) (k₀ : K)
    (hA : ∀ i, A k₀ i = 1) (hb : b k₀ = 1) :
    IsCompact (feasible A b) := by
  have hset : feasible A b = (⋂ i, {w : S → ℝ | 0 ≤ w i}) ∩
      {w | castMatrix A *ᵥ w = fun k => (b k : ℝ)} := by
    ext w
    simp [feasible]
  have hclosed : IsClosed (feasible A b) := by
    rw [hset]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · apply isClosed_eq _ continuous_const
      apply continuous_pi
      intro k
      simp only [mulVec, dotProduct]
      fun_prop
  apply isCompact_Icc.of_isClosed_subset hclosed
  intro w hw
  have hsum := congrFun hw.2 k₀
  simp [mulVec, dotProduct, hA, hb] at hsum
  exact ⟨hw.1, fun i => hsum ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

private theorem exists_step (w d : S → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w i = 0 → d i = 0) (hp : ∃ i, 0 < d i) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ w i - t * d i) ∧
      ∃ i, w i ≠ 0 ∧ w i - t * d i = 0 := by
  classical
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun i => 0 < d i).exists_min_image
    (fun i => w i / d i) (by
      obtain ⟨i, hi⟩ := hp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hdi := (Finset.mem_filter.mp hi).2
  refine ⟨w i / d i, div_nonneg (hw _) hdi.le, fun j => ?_, i, fun h => hdi.ne' (hs i h), ?_⟩
  · by_cases hj : 0 < d j
    · have h := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ hj).mp h)
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hw _) hdi.le) (le_of_not_gt hj)).trans (hw _))
  · rw [div_mul_cancel₀ _ hdi.ne', sub_self]

omit [Fintype K] in
private theorem active_independent (A : Matrix K S ℚ) (b : K → ℚ) (c : S → ℚ)
    (k₀ : K) (hA : ∀ i, A k₀ i = 1)
    (w : S → ℝ) (hw : w ∈ feasible A b) (hmin : IsMinOn (objective c) (feasible A b) w)
    (hsmin : ∀ v ∈ feasible A b, IsMinOn (objective c) (feasible A b) v →
      (Finset.univ.filter fun i => w i ≠ 0).card ≤ (Finset.univ.filter fun i => v i ≠ 0).card) :
    LinearIndepOn ℚ (fun i k => A k i) (↑(Finset.univ.filter fun i => w i ≠ 0) : Set S) := by
  classical
  by_contra h
  obtain ⟨g, hg, i, hi, hgi⟩ := not_linearIndepOn_finset_iff.mp h
  let d : S → ℝ := fun j => if w j ≠ 0 then (g j : ℝ) else 0
  have hd : castMatrix A *ᵥ d = 0 := by
    ext k
    have h := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have h' := congrArg (Rat.castHom ℝ) h
    simp only [map_sum, map_mul, map_zero] at h'
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, d, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h'
  have hdz : ∀ j, w j = 0 → d j = 0 := by
    intro j hj
    simp [d, hj]
  have hdi : d i ≠ 0 := by simpa [d, (Finset.mem_filter.mp hi).2] using hgi
  have horient (e : S → ℝ) (he : castMatrix A *ᵥ e = 0)
      (hez : ∀ j, w j = 0 → e j = 0) (hei : e i ≠ 0)
      (hcost : 0 ≤ objective c e) : False := by
    have hesum := congrFun he k₀
    simp [mulVec, dotProduct, hA] at hesum
    have hp : ∃ j, 0 < e j := by
      by_contra! h
      have hs : ∑ j, -e j = 0 := by rw [Finset.sum_neg_distrib, hesum, neg_zero]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => neg_nonneg.mpr (h j))).mp hs i (Finset.mem_univ i)
      exact hei (neg_eq_zero.mp hzero)
    obtain ⟨t, htp, ht, j, hj, hj'⟩ := exists_step w e hw.1 hez hp
    let v := w - t • e
    have hv : v ∈ feasible A b := by
      refine ⟨ht, ?_⟩
      simp [v, mulVec_sub, mulVec_smul, he, hw.2]
    have hle : objective c v ≤ objective c w := by
      simp only [objective, v, dotProduct_sub, dotProduct_smul]
      exact sub_le_self _ (mul_nonneg htp hcost)
    have hvmin : IsMinOn (objective c) (feasible A b) v :=
      fun u hu => hle.trans (hmin hu)
    have hss : (Finset.univ.filter fun i => v i ≠ 0) ⊂
        (Finset.univ.filter fun i => w i ≠ 0) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        intro hz
        exact hk (by simp [v, hz, hez k hz])
      · intro heq
        have hm : j ∈ Finset.univ.filter fun i => w i ≠ 0 := by simp [hj]
        rw [← heq] at hm
        simp [v, hj'] at hm
    exact (not_lt_of_ge (hsmin v hv hvmin)) (Finset.card_lt_card hss)
  by_cases hcost : 0 ≤ objective c d
  · exact horient d hd hdz hdi hcost
  · apply horient (-d)
    · simp [mulVec_neg, hd]
    · intro j hj
      simp [hdz j hj]
    · simpa using hdi
    · simpa [objective, dotProduct_neg] using (le_of_not_ge hcost)

theorem exists_rational_minimizer (A : Matrix K S ℚ) (b : K → ℚ) (c : S → ℚ)
    (k₀ : K) (hA : ∀ i, A k₀ i = 1) (hb : b k₀ = 1) (hne : (feasible A b).Nonempty) :
    ∃ q : S → ℚ, (fun i => (q i : ℝ)) ∈ feasible A b ∧
      IsMinOn (objective c) (feasible A b) (fun i => (q i : ℝ)) ∧
      (fun i => (q i : ℝ)) ∈ (feasible A b).extremePoints ℝ := by
  classical
  let P (n : ℕ) := ∃ w ∈ feasible A b, IsMinOn (objective c) (feasible A b) w ∧
    (Finset.univ.filter fun i => w i ≠ 0).card = n
  have hex : ∃ n, P n := by
    have hc : Continuous (objective c) := by unfold objective dotProduct; fun_prop
    obtain ⟨w, hw, hm⟩ := (compact_feasible A b k₀ hA hb).exists_isMinOn hne hc.continuousOn
    exact ⟨_, w, hw, hm, rfl⟩
  obtain ⟨w, hw, hmin, hcard⟩ := Nat.find_spec hex
  have hli := active_independent A b c k₀ hA w hw hmin
    (fun v hv vm => hcard.trans_le (Nat.find_min' hex ⟨v, hv, vm, rfl⟩))
  let s := Finset.univ.filter fun i => w i ≠ 0
  let T : Matrix K s ℚ := A.submatrix id Subtype.val
  have hker : LinearMap.ker T.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    apply funext
    apply (Fintype.linearIndependent_iff.mp hli) u
    ext k
    have hh := congrFun hu k
    simpa [mulVec, dotProduct, T, mul_comm] using hh
  obtain ⟨g, hg⟩ := T.mulVecLin.exists_leftInverse_of_injective hker
  let D := g.toMatrix'
  have hDT : D * T = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
    simpa [D, LinearMap.mulVecLin_toMatrix'] using hg
  have hDT' : castMatrix D * castMatrix T = 1 := by
    rw [← Matrix.map_mul (f := Rat.castHom ℝ), hDT]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hrestrict (v : S → ℝ) (hv : v ∈ feasible A b)
      (hz : ∀ j, w j = 0 → v j = 0) :
      castMatrix T *ᵥ (fun j : s => v j) = fun k => (b k : ℝ) := by
    ext k
    let coeff (j : S) : ℝ := (A k j : ℝ) * v j
    change (∑ j : s, coeff j.val) = (b k : ℝ)
    rw [Finset.univ_eq_attach, Finset.sum_attach s coeff]
    apply Eq.trans _ (congrFun hv.2 k)
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have hj' : w j = 0 := by simpa [s] using hj
    simp [coeff, hz j hj']
  have hTw := hrestrict w hw (fun _ h => h)
  have hq : (fun j : s => (((D *ᵥ b) j : ℚ) : ℝ)) = fun j : s => w j := by
    funext j
    change (Rat.castHom ℝ) ((D *ᵥ b) j) = w j
    rw [RingHom.map_mulVec]
    change (castMatrix D *ᵥ (fun k => (b k : ℝ))) j = w j
    rw [← hTw, mulVec_mulVec, hDT', one_mulVec]
  have heq : (fun j => ((if hj : j ∈ s then (D *ᵥ b) ⟨j, hj⟩ else 0 : ℚ) : ℝ)) = w := by
    funext j
    by_cases hj : j ∈ s
    · simpa [hj] using congrFun hq ⟨j, hj⟩
    · have hz : w j = 0 := by simpa [s] using hj
      simp [hj, hz]
  have hext : w ∈ (feasible A b).extremePoints ℝ := by
    refine ⟨hw, ?_⟩
    intro x hx y hy hseg
    obtain ⟨a, a', ha, ha', hab, hsum⟩ := hseg
    have hxzero (j : S) (hj : w j = 0) : x j = 0 := by
      have h := congrFun hsum j
      change a * x j + a' * y j = w j at h
      rw [hj] at h
      by_contra hn
      have hp := mul_pos ha ((hx.1 j).lt_of_ne' hn)
      linarith [mul_nonneg (le_of_lt ha') (hy.1 j)]
    have ht := hrestrict x hx hxzero
    rw [← hTw] at ht
    have hleft := congrArg (fun z => castMatrix D *ᵥ z) ht
    simp only [mulVec_mulVec, hDT', one_mulVec] at hleft
    funext j
    by_cases hj : j ∈ s
    · exact congrFun hleft ⟨j, hj⟩
    · have hj' : w j = 0 := by simpa [s] using hj
      rw [hxzero j hj', hj']
  exact ⟨_, heq ▸ hw, heq ▸ hmin, heq ▸ hext⟩

end

end TensorRepair.RationalLP
