/- Source: claude-six-products and codex-young-two, Young/Two/BadBound.lean. -/
import Young.Two.Circle2c
import Young.Two.Divisor

/-! The discarded filler pairs on the rectangle of two.tex, Section 2. -/

open Real Finset MeasureTheory
set_option exponentiation.threshold 2000

namespace Young.Filler.Setup

variable (σ : Setup)

def FewFillers : Prop :=
  ((σ.Ffull \ σ.F).card : ℝ) * (σ.r' : ℝ) ^ 11 ≤ 12 * σ.Ffull.card

theorem D0_card (hb : σ.Basic) : σ.D0 ≤ 2.1 * σ.Ffull.card := by
  have hd : (64 : ℝ) ≤ σ.D0 := le_trans (by norm_num) (σ.D0_ge hb)
  linarith [σ.Ffull_card]

theorem bad_tau (hb : σ.Basic) (hf : σ.FewFillers) :
    (∑ a ∈ σ.Ffull \ σ.F, (a.divisors.card : ℝ)) * (σ.r' : ℝ) ^ 4 ≤ 15 * σ.Ffull.card := by
  set E := σ.Ffull \ σ.F
  set D := ⌊σ.D0⌋₊
  have hd : (64 : ℝ) ≤ σ.D0 := le_trans (by norm_num) (σ.D0_ge hb)
  have hD : (D : ℝ) ≤ σ.D0 := Nat.floor_le (by linarith)
  have hD1 : 1 ≤ D := Nat.le_floor (by norm_num; linarith)
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hsub : E ⊆ Icc 1 D := by
    intro a ha
    have hh := (mem_sdiff.mp ha).1
    rw [σ.Ffull_eq, mem_Icc] at hh
    exact mem_Icc.mpr ⟨le_trans (Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (by linarith : 0 < σ.D0 / 2)).ne') hh.1, hh.2⟩
  have hl : 1 + Real.log D ≤ 2 * σ.r' :=
    (add_le_add_right (Real.log_le_log (by linarith) hD) _).trans (σ.log_D0_le hb)
  have ht : ∑ a ∈ E, (a.divisors.card : ℝ) ^ 2 ≤
      2.1 * σ.Ffull.card * (2 * (σ.r' : ℝ)) ^ 3 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      ((Young.Two.sum_tau_sq D).trans ?_)
    have := Real.log_nonneg hD1'
    gcongr
    exact hD.trans (σ.D0_card hb)
  have hr := σ.r_pos hb
  have he : (E.card : ℝ) * (σ.r' : ℝ) ^ 11 ≤ 12 * σ.Ffull.card := hf
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  refine le_of_mul_le_mul_right ?_ (show 0 < (σ.r' : ℝ) ^ 3 by positivity)
  calc
    _ ≤ ((E.card : ℝ) * ∑ a ∈ E, (a.divisors.card : ℝ) ^ 2) *
        ((σ.r' : ℝ) ^ 4) ^ 2 * (σ.r' : ℝ) ^ 3 := by
          gcongr
          exact sq_sum_le_card_mul_sum_sq
    _ = (E.card * (σ.r' : ℝ) ^ 11) * ∑ a ∈ E, (a.divisors.card : ℝ) ^ 2 := by ring
    _ ≤ (12 * (σ.Ffull.card : ℝ)) * (2.1 * σ.Ffull.card * (2 * (σ.r' : ℝ)) ^ 3) := by
          gcongr
    _ ≤ _ := by ring_nf; gcongr; norm_num

theorem bad_energy_bound (hb : σ.Basic) (hf : σ.FewFillers) :
    27 * (σ.D0 ^ 2 / 0.98) * (∫ x in (0 : ℝ)..1, ‖σ.fbad x‖ ^ 2) ≤
      16000 / (σ.r' : ℝ) ^ 4 := by
  have hd := σ.atoms_D0_pos hb
  have hA := σ.D0_card hb
  have ha : (0 : ℝ) < σ.Ffull.card := by linarith
  have hr := σ.r_pos hb
  refine (mul_le_mul_of_nonneg_left (σ.fbad_energy hb) (by positivity :
    0 ≤ 27 * (σ.D0 ^ 2 / 0.98))).trans ?_
  rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have hD := (Nat.floor_le hd.le).trans hA
  calc
    _ = 27 * (σ.D0 ^ 2 / 0.98) * (4 * ⌊σ.D0⌋₊ *
        ((∑ a ∈ σ.Ffull \ σ.F, (a.divisors.card : ℝ)) * (σ.r' : ℝ) ^ 4)) := by ring
    _ ≤ 27 * ((2.1 * (σ.Ffull.card : ℝ)) ^ 2 / 0.98) *
        (4 * (2.1 * σ.Ffull.card) * (15 * σ.Ffull.card)) := by
          have := σ.bad_tau hb hf
          gcongr
    _ ≤ _ := by ring_nf; gcongr; norm_num

noncomputable def discarded (θ : ℝ) : ℂ :=
  σ.withFull.U θ - ((σ.Ω.card : ℂ) / σ.Ωf.card) ^ 2 * σ.U θ

theorem continuous_discarded : Continuous σ.discarded :=
  σ.withFull.continuous_U.sub (continuous_const.mul σ.continuous_U)

/-- The square of the left side of (10), using the cutoff of the cubic proof. -/
theorem bad_rectangle (hb : σ.Basic) (hf : σ.FewFillers) :
    ∑ p ∈ σ.centersT, ∫ u in -σ.Tc..σ.Tc, ‖σ.discarded (ctr p + u / N σ.h σ.m)‖ ^ 2 ≤
      16000 / (σ.r' : ℝ) ^ 4 := by
  have ht : 1 ≤ σ.Tn := Nat.one_le_two_pow
  have hp : 2 * σ.Tn ≤ P0 σ.h σ.m := by
    unfold Tn P0
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by norm_num)
    have := hb.r_ge
    unfold τ r' at *
    omega
  have hsub : σ.centersT ⊆ Three.allCenters σ.Tn := by
    intro p h
    simp only [centersT, centers, Three.allCenters, mem_filter, mem_sigma, mem_Icc, mem_Ico] at h ⊢
    exact ⟨⟨h.1.1.1, by omega⟩, h.1.2⟩
  have ht1 : 1 ≤ σ.Tc := by rw [σ.Tc_eq]; exact_mod_cast ht
  have ht2 : σ.Tc ^ 2 ≤ σ.D0 := by nlinarith [σ.Tc_sq hb]
  have hrad : σ.Tc * σ.Tn ^ 2 ≤ σ.D0 ^ 2 := by
    rw [← σ.Tc_eq, sq σ.D0]
    exact mul_le_mul (by nlinarith) ht2 (by positivity) (σ.atoms_D0_pos hb).le
  refine (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
    intervalIntegral.integral_nonneg (by linarith) fun u _ => by positivity).trans ?_
  exact (σ.bad_region hb ht hp σ.Tc_pos.le hrad).trans (σ.bad_energy_bound hb hf)

end Young.Filler.Setup
