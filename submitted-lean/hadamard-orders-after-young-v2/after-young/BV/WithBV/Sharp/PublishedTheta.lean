/- Source: codex-young-two, GolayProof, PublishedTheta.lean. -/
import WithBV.Sharp.PublishedBMOR
import Young.Two.FiniteTheta

/-! The first level from the published prime estimate used in the density proof. -/

open Finset Real ReviewCutoff ReviewMoments Young.Explicit.GolayLevels

namespace Young.Published

set_option exponentiation.threshold 2000

theorem odd_classes {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.theta x = thetaAP x 4 1 + thetaAP x 4 3 + Real.log 2 := by
  let S := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  let C := fun a : ℕ => (range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 4 = a % 4)
  have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have he : S = insert 2 (C 1 ∪ C 3) := by
    ext p
    simp only [S, C, mem_filter, mem_Ioc, mem_insert, mem_union, mem_range]
    constructor
    · rintro ⟨⟨hp,hl⟩,prime⟩
      rcases prime.eq_two_or_odd with eq | odd
      · exact Or.inl eq
      · rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hv | hv
        · exact Or.inr (Or.inl ⟨by omega,prime,hv⟩)
        · exact Or.inr (Or.inr ⟨by omega,prime,hv⟩)
    · rintro (rfl | ⟨h,hp,_⟩ | ⟨h,hp,_⟩)
      · exact ⟨⟨by decide,h2⟩,Nat.prime_two⟩
      · exact ⟨⟨hp.pos,by omega⟩,hp⟩
      · exact ⟨⟨hp.pos,by omega⟩,hp⟩
  have hd : Disjoint (C 1) (C 3) := by
    rw [disjoint_left]; intro p h1 h3
    simp only [C,mem_filter] at h1 h3
    omega
  change (∑ p ∈ S, Real.log p) = _
  rw [he, sum_insert (by simp [C]), sum_union hd, add_comm]
  rfl

theorem class_error (bmor : BMORTheorem12) {a : ℕ} (ha : a.Coprime 4)
    {x : ℝ} (hx : 2 ^ 1088 ≤ x) :
    |thetaAP x 4 a - x / 2| ≤ x / (840 * Real.log x) := by
  obtain ⟨c,t,_,_,hc,ht,h⟩ := bmor 4 a (by decide) ha
  have h1 : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have ht' : t ≤ x := ht.trans (le_trans (by norm_num [x0]) hx)
  have hc' : c ≤ 1 / 840 := by simpa [c₀] using hc
  specialize h x ht'
  rw [show Nat.totient 4 = 2 by decide, Nat.cast_ofNat] at h
  refine h.le.trans ?_
  rw [← div_div, div_eq_inv_mul x 840]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by simpa using hc') (by linarith)) (Real.log_pos h1).le

theorem theta_error (bmor : BMORTheorem12) {x : ℝ} (hx : 2 ^ 1088 ≤ x) :
    |Chebyshev.theta x - x| ≤ x / (420 * Real.log x) + Real.log 2 := by
  obtain ⟨l1,u1⟩ := abs_le.mp (class_error bmor (a := 1) (by decide) hx)
  obtain ⟨l3,u3⟩ := abs_le.mp (class_error bmor (a := 3) (by decide) hx)
  have e : x / (420 * Real.log x) = 2 * (x / (840 * Real.log x)) := by
    rw [← div_div, ← div_div]; ring
  rw [e,odd_classes (show 2 ≤ x by linarith),abs_le]
  constructor <;> linarith [Real.log_two_gt_d9]

theorem finiteTheta (bmor : BMORTheorem12) : Window.FiniteTheta := by
  intro n hn _
  have hx : (2 : ℝ) ^ 1088 ≤ n := by exact_mod_cast hn
  have hl : 754 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h; push_cast at h
    linarith [Real.log_two_gt_d9]
  refine (theta_error bmor hx).trans ?_
  have h : (n : ℝ) / (420 * Real.log n) ≤ n / (420 * 754 : ℝ) := by gcongr
  linarith [Real.log_two_lt_d9]

theorem twoProducts_first (bmor : BMORTheorem12) : TwoProducts 1391 (2 ^ 22) :=
  Window.twoProducts_of_finite_theta (finiteTheta bmor)

end Young.Published
