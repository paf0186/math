/- Source: claude-six-products and codex-young-two, Young/Two/Remainder.lean. -/
import Young.Two.Fourth
import Young.Filler.DecayFinal

/-! The model outside C and the exceptional count on a single interval. -/

open Real Finset MeasureTheory

namespace Young.Filler.Setup

variable (σ : Setup)

noncomputable def modelMajorant (θ : ℝ) : ℝ :=
  ∑ p ∈ σ.centersT, (σ.Bθ p).indicator (fun _ => 256 / σ.Tc ^ 4) θ

theorem majorant_int : Integrable σ.modelMajorant :=
  integrable_finsetSum _ fun _ _ =>
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem majorant_nonneg (θ : ℝ) : 0 ≤ σ.modelMajorant θ :=
  sum_nonneg fun p _ => Set.indicator_nonneg (fun _ _ => by positivity) θ

theorem model_on_tail (hb : σ.Basic) {θ : ℝ} (hθ : θ ∉ σ.Cset) :
    ‖σ.J2 θ‖ ^ 2 ≤ σ.modelMajorant θ := by
  by_cases h : ∃ p ∈ σ.centersT, θ ∈ σ.Bθ p
  · obtain ⟨p, hp, hB⟩ := h
    have hcen := (σ.mem_centersT.mp hp).1
    have ha := σ.Bθ_sub_arc hb p hB
    have hnc : θ ∉ σ.Cθ p := fun hh => hθ ((σ.Cset_on hb hcen ha).mpr ⟨hp, hh⟩)
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast (σ.mem_centers.mp hcen).1.1
    have hn := σ.N_pos' hb
    have ht := σ.Tc_pos
    set u := N σ.h σ.m * (θ - ctr p)
    have hu : σ.ℓT p ≤ |u| := by
      by_contra! hlt
      have hh := abs_lt.mp hlt
      apply hnc
      change θ ∈ Set.Icc (ctr p - σ.ℓT p / N σ.h σ.m) (ctr p + σ.ℓT p / N σ.h σ.m)
      rw [Set.mem_Icc, sub_le_comm, ← sub_le_iff_le_add', le_div_iff₀ hn, le_div_iff₀ hn]
      unfold u at hh
      constructor <;> linarith [hh.1, hh.2]
    have hR : σ.Tc ≤ (1 + |u|) * p.1 := by
      rw [← div_le_iff₀ hd]
      unfold ℓT at hu; linarith
    have hj : ‖σ.Imod u / (p.1 : ℂ)‖ ≤ 4 / σ.Tc := by
      rw [norm_div, Complex.norm_natCast]
      refine (div_le_div_of_nonneg_right (σ.iDecay hb u) hd.le).trans ?_
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) ht hR
    unfold modelMajorant
    refine le_trans ?_ (single_le_sum (f := fun q =>
      (σ.Bθ q).indicator (fun _ => 256 / σ.Tc ^ 4) θ)
      (fun q _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hp)
    rw [σ.J2_on hb hcen ha, if_pos hp, Set.indicator_of_mem hB, Set.indicator_of_mem hB,
      gJ, norm_pow, ← pow_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) hj 4).trans_eq ?_
    rw [div_pow]; norm_num
  · push Not at h
    have hz : σ.J2 θ = 0 := sum_eq_zero fun q hq => Set.indicator_of_notMem (h q hq) _
    rw [hz, norm_zero, zero_pow (by decide)]
    exact σ.majorant_nonneg θ

theorem majorant_bound (hb : σ.Basic) :
    N σ.h σ.m * (∫ θ, σ.modelMajorant θ) ≤ 1 / t σ.h σ.m ^ 20 := by
  have hn := σ.N_pos' hb
  have ht := σ.Tc_pos
  have hu := σ.atoms_t_pos hb
  have hi : ∀ p ∈ σ.centersT, Integrable ((σ.Bθ p).indicator fun _ => 256 / σ.Tc ^ 4) :=
    fun _ _ => continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  unfold modelMajorant
  rw [integral_finsetSum _ hi]
  have hterm : ∀ p ∈ σ.centersT, (∫ θ, (σ.Bθ p).indicator (fun _ => 256 / σ.Tc ^ 4) θ) =
      (2 * σ.Tc / N σ.h σ.m) * (256 / σ.Tc ^ 4) := by
    intro p _
    rw [Bθ, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith [div_pos ht hn])]
    ring
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  calc
    _ ≤ N σ.h σ.m * (σ.Tc ^ 2 * (2 * σ.Tc / N σ.h σ.m * (256 / σ.Tc ^ 4))) := by
        have := σ.centersT_card hb
        gcongr
    _ = 512 / σ.Tc := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ ht (by positivity), one_mul]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le (σ.t_le_rpow hb) 20)
        (by norm_num : (0 : ℝ) ≤ 512)).trans ?_
      rw [← rpow_natCast _ 20, ← rpow_mul (by norm_num),
        show (512 : ℝ) = 2 ^ (9 : ℝ) by norm_num, ← rpow_add (by norm_num), Tc, ← rpow_natCast]
      have hτ : σ.r' ≤ 2 * σ.τ + 41 := by unfold τ; omega
      have he : (σ.r' : ℝ) ≤ 2 * σ.τ + 41 := by exact_mod_cast hτ
      have hr : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; linarith

theorem remainder_bound (hb : σ.Basic) (hd : σ.ArcDecay) (ho : σ.OffArc) :
    N σ.h σ.m * (∫ θ in σ.c0..σ.c0 + 1, ‖σ.Lfun θ‖ ^ 2) ≤ 2 ^ 60 / t σ.h σ.m ^ 20 := by
  have hn := σ.N_pos' hb
  set S := Set.Ioc σ.c0 (σ.c0 + 1)
  have i1 : IntegrableOn σ.fourthTail S := (σ.int_fourthTail _ _).mono_set Set.Ioc_subset_Icc_self
  have i2 : IntegrableOn σ.modelMajorant S := σ.majorant_int.integrableOn
  have i3 : IntegrableOn (fun θ => ‖σ.Lfun θ‖ ^ 2) S :=
    (σ.int_Lsq hb _ _).1
  have hpt : ∀ θ, ‖σ.Lfun θ‖ ^ 2 ≤ 2 * σ.fourthTail θ + 2 * σ.modelMajorant θ := by
    intro θ
    by_cases h : θ ∈ σ.Csetᶜ
    · rw [Lfun, fourthTail, Set.indicator_of_mem h, Set.indicator_of_mem h]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      rw [norm_pow]
      nlinarith only [σ.model_on_tail hb h,
        sq_nonneg (‖σ.U θ‖ ^ 2 - ‖σ.J2 θ‖)]
    · rw [Lfun, fourthTail, Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]
      linarith [σ.majorant_nonneg θ]
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h := setIntegral_mono_on i3 ((i1.const_mul 2).add (i2.const_mul 2))
    measurableSet_Ioc (fun θ _ => hpt θ)
  refine (mul_le_mul_of_nonneg_left h hn.le).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
  have hm := (mul_le_mul_of_nonneg_left (setIntegral_le_integral σ.majorant_int
    (Filter.Eventually.of_forall σ.majorant_nonneg) (s := S)) hn.le).trans (σ.majorant_bound hb)
  have h4 := σ.fourth_moment hb hd ho
  change N σ.h σ.m * (∫ θ in S, σ.fourthTail θ) ≤ _ at h4
  have ht : 0 ≤ 1 / t σ.h σ.m ^ 20 := by positivity
  simp only [div_eq_mul_inv] at hm h4 ht ⊢
  linarith only [hm, h4, ht]

theorem interval_count (hb : σ.Basic) (hf : σ.FewFillers) (hl : σ.SmallLoss) (M : Finset ℕ)
    (hM : ∀ m ∈ M, N σ.h σ.m ≤ m ∧ (m : ℝ) ≤ 1.05 * N σ.h σ.m ∧
      (∫ θ in (0 : ℝ)..1, σ.U θ ^ 2 * e (-((m : ℝ) * θ))) = 0) :
    (M.card : ℝ) * t σ.h σ.m ^ 20 ≤ 1600 * 2 ^ 60 * N σ.h σ.m := by
  have hn := σ.N_pos' hb
  have ht := σ.atoms_t_pos hb
  have he := σ.bessel_window hb M (by positivity : 0 ≤ 1 / 40 / N σ.h σ.m) fun m hm =>
    σ.large_coef hb hf hl (hM m hm).1 (hM m hm).2.1 (hM m hm).2.2
  have hh := (mul_le_mul_of_nonneg_left he hn.le).trans
    (σ.remainder_bound hb (σ.arcDecay hb) (σ.offArc hb (σ.atomBound hb)))
  field_simp at hh
  linarith only [hh]

end Young.Filler.Setup
