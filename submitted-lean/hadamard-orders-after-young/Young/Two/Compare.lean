/- Source: claude-six-products and codex-young-two, Young/Two/Compare.lean. -/
import Young.Two.Central

/-! Comparison of the squared transforms on the central region. -/

open Real Finset MeasureTheory

namespace Young.Filler.Setup

variable (σ : Setup)

theorem replace_sq (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ σ.centersT) {u : ℝ}
    (hu : |u| ≤ σ.ℓT p) :
    ‖σ.withFull.U (σ.θp p u) ^ 2 - (σ.Imod u / (p.1 : ℂ)) ^ 2‖ ≤ 10240 / σ.D0 := by
  obtain ⟨hcen, hdT⟩ := σ.mem_centersT.mp hp
  obtain ⟨⟨hd, -⟩, -, hg⟩ := σ.mem_centers.mp hcen
  have hd0 : (0 : ℝ) < p.1 := by exact_mod_cast hd
  have hdP := (Nat.cast_le (α := ℝ) |>.mpr hdT).trans (σ.Tn_le_P0 hb)
  have hg' : Int.gcd (p.2 : ℤ) p.1 = 1 := by simpa [Int.gcd] using hg.gcd_eq_one
  set R : ℝ := p.1 * (1 + |u|)
  have hr : 0 < R := by positivity
  have hrt : R ≤ σ.Tc := by
    unfold ℓT at hu
    rw [show R = (1 + |u|) * p.1 by unfold R; ring, ← le_div_iff₀ hd0]
    linarith
  set x := σ.withFull.U (σ.θp p u)
  set y := σ.Imod u / (p.1 : ℂ)
  have hxy : ‖x - y‖ ≤ 2 ^ 10 * R / σ.D0 := by
    have := σ.withFull.smallDenominators_gen σ.withFull.basic σ.withFull_F p.2 p.1 u hd hg' hdP
    rw [Int.cast_natCast] at this
    exact this
  have hy : ‖y‖ ≤ 4 / R := by
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hd0 hr]
    have hi := σ.iDecay hb u
    rw [le_div_iff₀ (by positivity)] at hi
    unfold R
    nlinarith
  have hd0' := σ.atoms_D0_pos hb
  have hs : 2 ^ 10 * R / σ.D0 ≤ 1 / R := by
    rw [div_le_div_iff₀ hd0' hr]
    nlinarith [σ.Tc_sq hb, sq_le_sq₀ hr.le σ.Tc_pos.le |>.mpr hrt]
  have hx : ‖x‖ ≤ 5 / R := by
    have h := norm_add_le y (x - y)
    rw [add_sub_cancel] at h
    rw [show (5 : ℝ) / R = 4 / R + 1 / R by ring]
    linarith
  calc ‖x ^ 2 - y ^ 2‖ ≤ (2 : ℕ) * (5 / R) ^ (2 - 1) * ‖x - y‖ :=
        norm_pow_sub_pow_le 2 hx (hy.trans (by gcongr; norm_num))
    _ ≤ 2 * (5 / R) * (2 ^ 10 * R / σ.D0) := by norm_num at hxy ⊢; gcongr
    _ = _ := by field_simp; ring

theorem norm_comparison (x y z : ℂ) {a r c : ℝ} (hr : 690 ≤ r) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (ha2 : 2 * (1 - a) * r ^ 6 ≤ 1)
    (hz : ‖z ^ 2 - y ^ 2‖ ≤ c) :
    0.99 * ‖x ^ 2 - y ^ 2‖ ≤ 2 * c + 321 * r * ‖z - a * x‖ ^ 2 +
      (1 / (300 * r)) * ‖y‖ ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hc : 0 ≤ c := (norm_nonneg _).trans hz
  have ha3 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have ha4 : 1 - a ^ 2 ≤ 1 / (10000 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have h5 : (10000 : ℝ) ≤ r ^ 5 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 5)
    calc
      _ ≤ 2 * (1 - a) * (r ^ 5 * r) := by gcongr; nlinarith
      _ ≤ 1 := by rw [← pow_succ]; exact ha2
  have ha5 : 0.99 ≤ a ^ 2 := by
    have : 1 / (10000 * r) ≤ 0.01 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hzy : ‖z‖ ^ 2 ≤ c + ‖y‖ ^ 2 := by
    have h := norm_sub_norm_le (z ^ 2) (y ^ 2)
    rw [norm_pow, norm_pow] at h
    linarith
  set b := ‖z - a * x‖
  have hb : 0 ≤ b := norm_nonneg _
  have hax : ‖(a * x) ^ 2 - z ^ 2‖ ≤ b * (b + 2 * ‖z‖) := by
    rw [norm_sq_sub_sq, norm_sub_rev]
    apply mul_le_mul_of_nonneg_left _ hb
    have h := norm_add_le ((a : ℂ) * x - z) z
    rw [sub_add_cancel, norm_sub_rev] at h
    linarith [norm_add_le ((a : ℂ) * x) z]
  have htri : ‖(a * x) ^ 2 - (a : ℂ) ^ 2 * y ^ 2‖ ≤
      b * (b + 2 * ‖z‖) + c + (1 - a ^ 2) * ‖y‖ ^ 2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y ^ 2) _).trans (add_le_add
      ((norm_sub_le_norm_sub_add_norm_sub _ (z ^ 2) _).trans (add_le_add hax hz)) ?_)
    rw [← one_sub_mul, norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg ha3, norm_pow]
  rw [mul_pow, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha] at htri
  have ham : b * (b + 2 * ‖z‖) ≤ 321 * r * b ^ 2 + (1 / (320 * r)) * (c + ‖y‖ ^ 2) := by
    have he : 2 * b * ‖z‖ ≤ 320 * r * b ^ 2 + (1 / (320 * r)) * ‖z‖ ^ 2 := by
      field_simp
      nlinarith only [sq_nonneg (320 * r * b - ‖z‖)]
    have hb' := mul_le_mul_of_nonneg_right (show 1 ≤ r by linarith) (sq_nonneg b)
    linarith only [hb', he, mul_le_mul_of_nonneg_left hzy (by positivity : 0 ≤ 1 / (320 * r))]
  have h1 : (1 : ℝ) / (320 * r) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : 1 / (320 * r) + (1 - a ^ 2) ≤ 1 / (300 * r) := by
    refine (add_le_add le_rfl ha4).trans ?_
    field_simp
    norm_num
  refine (mul_le_mul_of_nonneg_right ha5 (norm_nonneg _)).trans (htri.trans ?_)
  linarith only [ham, mul_le_mul_of_nonneg_right h1 hc,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖y‖)]

def SmallLoss : Prop :=
  2 * (1 - ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2) * (σ.r' : ℝ) ^ 6 ≤ 1

theorem central_comparison (hb : σ.Basic) (hf : σ.FewFillers) (hl : σ.SmallLoss) :
    σ.central (fun p u => ‖σ.U (σ.θp p u) ^ 2 - (σ.Imod u / (p.1 : ℂ)) ^ 2‖) ≤ 0.035 := by
  have hr : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
  have hr0 := σ.r_pos hb
  have hd := σ.atoms_D0_pos hb
  have ha : ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2 ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card σ.Ω_sub_Ωf) (by positivity)
  let c := 10240 / σ.D0
  let b := fun p u => ‖σ.discarded (σ.θp p u)‖ ^ 2
  let j := fun p : Σ _ : ℕ, ℕ => fun u => ‖σ.Imod u / (p.1 : ℂ)‖ ^ 2
  let f := fun p u => ‖σ.U (σ.θp p u) ^ 2 - (σ.Imod u / (p.1 : ℂ)) ^ 2‖
  have h : 0.99 * σ.central f ≤ σ.central (fun _ _ => 2*c) +
      321 * σ.r' * σ.central b + 1 / (300 * σ.r') * σ.central j := by
    unfold central
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hc := (σ.ℓT_bounds hb hp).1
    have cf : Continuous (f p) := (((σ.continuous_U.comp (σ.continuous_θp p)).pow 2).sub
      ((σ.continuous_Imod.div_const _).pow 2)).norm
    have cb : Continuous (b p) := (σ.continuous_discarded.comp (σ.continuous_θp p)).norm.pow 2
    have cj : Continuous (j p) := (σ.continuous_Imod.div_const _).norm.pow 2
    have c1 : Continuous fun u => 321 * σ.r' * b p u := continuous_const.mul cb
    have c2 : Continuous fun u => 1 / (300 * σ.r') * j p u := continuous_const.mul cj
    have c3 : Continuous fun u => 2*c + 321 * σ.r' * b p u := continuous_const.add c1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (continuous_const.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (c3.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul cf).intervalIntegrable _ _) ((c3.add c2).intervalIntegrable _ _) ?_
    intro u hu
    have hi := norm_comparison (σ.U (σ.θp p u)) (σ.Imod u / (p.1 : ℂ))
      (σ.withFull.U (σ.θp p u)) hr (by positivity) ha hl
      (σ.replace_sq hb hp (abs_le.mpr hu))
    push_cast at hi
    exact hi
  have hc : σ.central (fun _ _ => 2*c) ≤ 0.0001 := by
    refine (σ.central_const hb (by unfold c; positivity)).trans ?_
    unfold c
    field_simp
    nlinarith [σ.Tc_sq hb, sq_nonneg σ.Tc]
  have hb' : 321 * σ.r' * σ.central b ≤ 0.016 := by
    refine (mul_le_mul_of_nonneg_left (σ.central_bad hb hf) (by positivity :
      0 ≤ 321 * (σ.r' : ℝ))).trans ?_
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) hr 3]
  have hj : 1 / (300 * σ.r') * σ.central j ≤ 1 / 60 := by
    refine (mul_le_mul_of_nonneg_left (σ.central_model hb) (by positivity :
      0 ≤ 1 / (300 * (σ.r' : ℝ)))).trans ?_
    field_simp; norm_num
  change σ.central f ≤ _
  linarith only [h, hc, hb', hj]

theorem coef_C_bound (hb : σ.Basic) (hf : σ.FewFillers) (hl : σ.SmallLoss) (m : ℕ) :
    N σ.h σ.m * ‖σ.coefW (σ.Cset.indicator fun θ => σ.U θ ^ 2 - σ.J2 θ) m‖ ≤ 0.035 := by
  have hn := σ.N_pos' hb
  refine (mul_le_mul_of_nonneg_left (σ.coef_C hb m) hn.le).trans ?_
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  exact σ.central_comparison hb hf hl

end Young.Filler.Setup
