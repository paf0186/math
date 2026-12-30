/- Source: claude-six-products, Young/Three/Assembly.lean. -/
import Young.Filler.Cubic.TailNum

/-!
# three.tex (2) for three products

`N ∫ U^3 e(-mθ)` is the model sum over `d ≤ T` (singular series at least `1/4`,
singular integral at least `.06^2`), plus the arc errors (tails below `2^-13`
by (6), replacement below `2^-22` by (4)), plus the part away from the arcs.
-/

open Real Finset MeasureTheory Filter Topology

set_option exponentiation.threshold 2000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

/-- The integrand of the singular integral for three products. -/
noncomputable def F3 (u : ℝ) : ℂ := σ.Imod u ^ 3 * e (-(3 / 2 * u))

theorem continuous_F3 : Continuous σ.F3 := by
  unfold F3; exact (σ.continuous_Imod.pow 3).mul (continuous_e.comp (by fun_prop))

theorem F3_bound (hi : σ.IDecay) (u : ℝ) : ‖σ.F3 u‖ ≤ 4 ^ 3 * (1 + |u|) ^ (-(3 : ℝ)) := by
  unfold F3
  rw [norm_mul, norm_e, mul_one, norm_pow, rpow_neg (by positivity),
    show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hi u) 3

theorem mainTerm3' (hb : σ.Basic) : (0.06 : ℝ) ^ 2 ≤ (∫ u, σ.F3 u).re := by
  have h := σ.singular_eq hb 2 (by norm_num) (3 / 2)
  have e1 : (∫ u, σ.F3 u) = ∫ u : ℝ, σ.Imod u ^ (2 + 1) * e (-(3 / 2 * u)) := rfl
  rw [e1, h, Complex.ofReal_re]
  exact σ.cr_lower hb 2 (3 / 2) (by norm_num)

theorem integrable_F3 (hb : σ.Basic) : Integrable σ.F3 := by
  by_contra hne
  have := σ.mainTerm3' hb
  rw [integral_undef hne, Complex.zero_re] at this
  exact absurd this (not_le.mpr (by positivity))

theorem J3_tail (hb : σ.Basic) (hi : σ.IDecay) {ℓ' : ℝ} (hℓ : 0 ≤ ℓ') :
    ‖(∫ u, σ.F3 u) - σ.J3 ℓ'‖ ≤ 2 * 4 ^ 3 * ((1 + ℓ') ^ (1 - 3 : ℝ) / (3 - 1)) := by
  have tend := intervalIntegral_tendsto_integral (σ.integrable_F3 hb)
    tendsto_neg_atTop_atBot tendsto_id
  refine le_of_tendsto ((tend.sub_const (σ.J3 ℓ')).norm) ?_
  filter_upwards [eventually_ge_atTop ℓ'] with L hL
  have := tail_bound σ.continuous_F3 hℓ hL (p := 3) (K := 4 ^ 3) (by norm_num)
    fun u _ _ => σ.F3_bound hi u
  simpa [J3, F3, id] using this

theorem sing_series3 (m T₀ : ℕ) (hT : 2 ≤ T₀) :
    1 / 4 ≤ ∑ d ∈ Icc 1 T₀, (ram m d).re / (d : ℝ) ^ 3 := by
  have hsplit : Icc 1 T₀ = insert 1 (insert 2 (Ioc 2 T₀)) := by
    ext d; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp), ram_one]
  simp only [Complex.one_re, Nat.cast_one, one_pow, div_one]
  have h2 : |(ram m 2).re| ≤ 2 := by
    have := (Complex.abs_re_le_norm _).trans (norm_ram_le m 2); simpa using this
  have h2' : -(1 / 4 : ℝ) ≤ (ram m 2).re / ((2 : ℕ) : ℝ) ^ 3 := by
    rw [le_div_iff₀ (by norm_num)]; push_cast; linarith [neg_abs_le (ram m 2).re]
  have tail : ∑ d ∈ Ioc 2 T₀, (d : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 2 := by
    have := sum_rpow_tail (T₀ := 2) (Q₀ := T₀) (p := 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have : -(1 / 2 : ℝ) ≤ ∑ d ∈ Ioc 2 T₀, (ram m d).re / (d : ℝ) ^ 3 := by
    rw [← neg_le_neg_iff, neg_neg, ← sum_neg_distrib]
    refine le_trans (sum_le_sum fun d hd => ?_) tail
    have hd : (0 : ℝ) < d := by
      have := (Finset.mem_Ioc.mp hd).1; exact_mod_cast (by omega : 0 < d)
    have h1 : |(ram m d).re| ≤ d := (Complex.abs_re_le_norm _).trans (norm_ram_le m d)
    have e2 : (d : ℝ) ^ (-(2 : ℝ)) = d / d ^ 3 := by
      rw [rpow_neg hd.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
      field_simp
    rw [e2, neg_le, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [neg_abs_le (ram m d).re]) (by positivity)
  linarith

/-- The model sum over `d ≤ T`. -/
theorem main_sum3 (hb : σ.Basic) (hi : σ.IDecay) :
    1 / 4 * (0.06 : ℝ) ^ 2 - σ.Tn * (64 / σ.Tc ^ 2) ≤
      (∑ d ∈ Icc 1 σ.Tn, ram σ.m d * (σ.J3 (σ.Tc / d - 1) / (d : ℂ) ^ 3)).re := by
  set Ji := ∫ u, σ.F3 u
  have hJ := σ.mainTerm3' hb
  have hT : (0 : ℝ) < σ.Tc := σ.Tc_pos
  have hTn2 : 2 ≤ σ.Tn := by
    unfold Tn; have := σ.τ_ge hb
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ σ.τ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have term : ∀ d ∈ Icc 1 σ.Tn,
      (ram σ.m d).re / (d : ℝ) ^ 3 * Ji.re - 64 / σ.Tc ^ 2 ≤
        (ram σ.m d * (σ.J3 (σ.Tc / d - 1) / (d : ℂ) ^ 3)).re := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hdT : (d : ℝ) ≤ σ.Tc := by rw [σ.Tc_eq]; exact_mod_cast hd.2
    have hℓ : 0 ≤ σ.Tc / d - 1 := by rw [sub_nonneg, le_div_iff₀ hd0, one_mul]; exact hdT
    have tl := σ.J3_tail hb hi hℓ
    rw [show 1 + (σ.Tc / d - 1) = σ.Tc / d by ring,
      show (1 - 3 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity),
      rpow_natCast, div_pow] at tl
    have eq : (ram σ.m d * (σ.J3 (σ.Tc / d - 1) / (d : ℂ) ^ 3)).re =
        (ram σ.m d).re / (d : ℝ) ^ 3 * (σ.J3 (σ.Tc / d - 1)).re := by
      rw [Complex.mul_re, ram_im, zero_mul, sub_zero,
        show ((d : ℂ) ^ 3) = (((d : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
      ring
    rw [eq]
    have hre : |Ji.re - (σ.J3 (σ.Tc / d - 1)).re| ≤
        2 * 4 ^ 3 * (((σ.Tc ^ 2 / d ^ 2)⁻¹) / (3 - 1)) := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans tl
    have hr : |(ram σ.m d).re| ≤ d := (Complex.abs_re_le_norm _).trans (norm_ram_le _ _)
    have key : |(ram σ.m d).re / (d : ℝ) ^ 3 * (Ji.re - (σ.J3 (σ.Tc / d - 1)).re)| ≤
        64 / σ.Tc ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 3)]
      calc |(ram σ.m d).re| / (d : ℝ) ^ 3 * |Ji.re - (σ.J3 (σ.Tc / d - 1)).re| ≤
            d / (d : ℝ) ^ 3 * (2 * 4 ^ 3 * (((σ.Tc ^ 2 / d ^ 2)⁻¹) / (3 - 1))) := by gcongr
        _ = 64 / σ.Tc ^ 2 := by field_simp; ring
    have h5 := (le_abs_self _).trans key
    rw [mul_sub] at h5
    linarith
  calc 1 / 4 * (0.06 : ℝ) ^ 2 - σ.Tn * (64 / σ.Tc ^ 2)
      ≤ (∑ d ∈ Icc 1 σ.Tn, (ram σ.m d).re / (d : ℝ) ^ 3) * Ji.re - σ.Tn * (64 / σ.Tc ^ 2) := by
        have hS := sing_series3 σ.m σ.Tn hTn2
        exact sub_le_sub_right (mul_le_mul hS hJ (by positivity) (by linarith)) _
    _ = ∑ d ∈ Icc 1 σ.Tn, ((ram σ.m d).re / (d : ℝ) ^ 3 * Ji.re - 64 / σ.Tc ^ 2) := by
        rw [sum_sub_distrib, sum_mul, sum_const, nsmul_eq_mul]; simp
    _ ≤ _ := by
        rw [Complex.re_sum]
        exact sum_le_sum term

/-- The model term on the arc at `d`. -/
noncomputable def mainD3 (d : ℕ) : ℂ :=
  if d ≤ σ.Tn then σ.J3 (σ.Tc / d - 1) / (d : ℂ) ^ 3 else 0

/-- Arc integral of `G3` at the center `p`. -/
noncomputable def Gint3 (p : Σ _ : ℕ, ℕ) : ℂ :=
  ∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 (p.2 : ℤ) p.1 u

theorem arc_err3 (hb : σ.Basic) (hF : σ.F = σ.Ffull) (hi : σ.IDecay) {p : Σ _ : ℕ, ℕ} (hp : p ∈ centers σ.Q₀) :
    ‖σ.Gint3 p - σ.mainD3 p.1‖ ≤
      ‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 (p.2 : ℤ) p.1 u) -
          ∫ u in -σ.ℓc p.1..σ.ℓc p.1, σ.G3 (p.2 : ℤ) p.1 u‖ +
        (if p.1 ≤ σ.Tn then 2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (p.1 : ℝ) ^ 2)) else 0) := by
  rw [mem_centers] at hp
  obtain ⟨⟨hd1, -⟩, -, hco⟩ := hp
  have hg : Int.gcd (p.2 : ℤ) p.1 = 1 := by simpa [Int.gcd] using hco
  unfold mainD3 Gint3 ℓc
  split_ifs with hT
  · have hT' : (p.1 : ℝ) ≤ σ.Tc := by rw [σ.Tc_eq]; exact_mod_cast hT
    exact σ.arc_main3 hb hF hi (p.2 : ℤ) p.1 hd1 hT' hg
  · simp

theorem repl_sum (hb : σ.Basic) :
    ∑ p ∈ centers σ.Q₀,
        (if p.1 ≤ σ.Tn then 2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (p.1 : ℝ) ^ 2)) else 0) ≤
      150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 := by
  have hD0 := σ.atoms_D0_pos hb
  calc _ = ∑ d ∈ Icc 1 σ.Q₀, ∑ _a ∈ (range d).filter (fun a => Nat.Coprime a d),
        (if d ≤ σ.Tn then 2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (d : ℝ) ^ 2)) else 0) := by
        unfold centers; rw [sum_sigma]
    _ ≤ ∑ d ∈ Icc 1 σ.Q₀, (if d ≤ σ.Tn then 150 * 2 ^ 10 * σ.Tc / σ.D0 else 0) := by
        refine sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        rw [sum_const, nsmul_eq_mul]
        split_ifs
        · have hc : (((range d).filter (fun a => Nat.Coprime a d)).card : ℝ) ≤ d := by
            exact_mod_cast (card_filter_le _ _).trans (card_range d).le
          have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          calc (((range d).filter (fun a => Nat.Coprime a d)).card : ℝ) *
                (2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (d : ℝ) ^ 2)))
              ≤ d * (2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (d : ℝ) ^ 2))) :=
                mul_le_mul_of_nonneg_right hc (by have := σ.Tc_pos; positivity)
            _ = 150 * 2 ^ 10 * σ.Tc / σ.D0 / d := by field_simp; ring
            _ ≤ 150 * 2 ^ 10 * σ.Tc / σ.D0 := div_le_self (by have := σ.Tc_pos; positivity) hd1'
        · simp
    _ = ((Icc 1 σ.Q₀).filter (· ≤ σ.Tn)).card * (150 * 2 ^ 10 * σ.Tc / σ.D0) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ σ.Tn * (150 * 2 ^ 10 * σ.Tc / σ.D0) := by
        gcongr
        · have := σ.Tc_pos; positivity
        · have : ((Icc 1 σ.Q₀).filter (· ≤ σ.Tn)).card ≤ σ.Tn := by
            calc _ ≤ (Icc 1 σ.Tn).card := card_le_card fun d hd => by
                  rw [Finset.mem_filter, Finset.mem_Icc] at hd
                  exact Finset.mem_Icc.mpr ⟨hd.1.1, hd.2⟩
              _ = σ.Tn := by simp
          exact_mod_cast this
    _ = 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 := by rw [← σ.Tc_eq]; ring

theorem off_small (hb : σ.Basic) :
    X σ.h σ.m ^ (-0.135 : ℝ) *
        (162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ (σ.k + σ.k)) ≤
      2 ^ (-100 : ℝ) := by
  have ht := σ.atoms_t_pos hb
  have ht19 := hb.t_gt
  have hr := σ.r_le_t hb
  have hlog := σ.log_D0_le hb
  have hZ := σ.Z_le hb
  have hX : X σ.h σ.m = 2 ^ t σ.h σ.m := hb.X_eq
  have hkr := hb.kr_le
  have hZ0 : 0 ≤ 808 * t σ.h σ.m ^ 2 / σ.r' := by positivity
  have h1 : (808 * t σ.h σ.m ^ 2 / σ.r') ^ (σ.k + σ.k) ≤ (2 : ℝ) ^ (0.064 * t σ.h σ.m) := by
    calc (808 * t σ.h σ.m ^ 2 / σ.r') ^ (σ.k + σ.k)
        ≤ ((2 : ℝ) ^ (0.032 * (σ.r' : ℝ))) ^ (σ.k + σ.k) := by gcongr
      _ = (2 : ℝ) ^ (0.064 * ((σ.k : ℝ) * σ.r')) := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num)]; push_cast; ring_nf
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : 162 * (1 + Real.log σ.D0) ≤ 324 * t σ.h σ.m := by linarith
  have htl : t σ.h σ.m ≤ (2 : ℝ) ^ (t σ.h σ.m / 1400 + 10) := by
    have hl := logb_le_lin ht
    calc t σ.h σ.m = 2 ^ (logb 2 (t σ.h σ.m)) := (rpow_logb (by norm_num) (by norm_num) ht).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) hl
  have hlog0 : 0 ≤ 162 * (1 + Real.log σ.D0) := by
    have h690 : (1 : ℝ) ≤ 2 ^ 690 := one_le_pow₀ (by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ σ.D0 by linarith [σ.D0_ge hb])
    linarith
  rw [hX, ← rpow_mul (by norm_num)]
  calc (2 : ℝ) ^ (t σ.h σ.m * -0.135) *
        (162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ (σ.k + σ.k))
      ≤ (2 : ℝ) ^ (t σ.h σ.m * -0.135) *
          (324 * 2 ^ (t σ.h σ.m / 1400 + 10) * (2 : ℝ) ^ (0.064 * t σ.h σ.m)) := by
        have hA : 162 * (1 + Real.log σ.D0) ≤ 324 * (2 : ℝ) ^ (t σ.h σ.m / 1400 + 10) := by
          linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul hA h1 (by positivity) (by positivity))
          (by positivity)
    _ ≤ (2 : ℝ) ^ (t σ.h σ.m * -0.135) *
          (2 ^ (9 : ℝ) * 2 ^ (t σ.h σ.m / 1400 + 10) * (2 : ℝ) ^ (0.064 * t σ.h σ.m)) := by
        gcongr; norm_num
    _ = (2 : ℝ) ^ (t σ.h σ.m * -0.135 + (9 + (t σ.h σ.m / 1400 + 10) + 0.064 * t σ.h σ.m)) := by
        simp only [rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 ^ (-100 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- three.tex (2) for three products. -/
theorem circlePos3 (h3 : σ.h = 3) (hb : σ.Basic) (hF : σ.F = σ.Ffull) (hd3 : σ.ArcDecay) (ho : σ.OffArc)
    (hi : σ.IDecay) : σ.CirclePos := by
  have hN : 0 < N σ.h σ.m := by rw [σ.N_eq_Q hb]; exact pow_pos (σ.Q_pos hb) 5
  have hI : (∫ θ in (0 : ℝ)..1, σ.U θ ^ σ.h * e (-(σ.m * θ))) = ∫ θ in (0 : ℝ)..1, σ.f3 θ := by
    unfold f3; rw [h3]
  unfold CirclePos; rw [hI]
  set ep : (Σ _ : ℕ, ℕ) → ℂ := fun p => e (-((p.2 : ℝ) * σ.m / p.1))
  have hTQ := σ.Tn_le_Q₀ hb
  have hdec : (N σ.h σ.m : ℂ) * (∫ θ in (0 : ℝ)..1, σ.f3 θ) =
      (∑ d ∈ Icc 1 σ.Tn, ram σ.m d * (σ.J3 (σ.Tc / d - 1) / (d : ℂ) ^ 3)) +
      (∑ p ∈ centers σ.Q₀, ep p * (σ.Gint3 p - σ.mainD3 p.1)) +
      (N σ.h σ.m : ℂ) * (∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f3 θ) := by
    have hN' : (N σ.h σ.m : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [σ.decomp3 hb, mul_add, mul_sum]
    congr 1
    have h1 : ∀ p ∈ centers σ.Q₀, (N σ.h σ.m : ℂ) * ∫ θ in σ.arc p, σ.f3 θ =
        ep p * σ.mainD3 p.1 + ep p * (σ.Gint3 p - σ.mainD3 p.1) := by
      intro p _
      rw [σ.arc_integral3 hb h3]
      simp only [ep, Gint3]
      field_simp; ring
    rw [sum_congr rfl h1, sum_add_distrib]
    congr 1
    unfold centers; rw [sum_sigma]
    have h2 : ∀ d ∈ Icc 1 σ.Q₀, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d),
        ep ⟨d, a⟩ * σ.mainD3 d = ram σ.m d * σ.mainD3 d := by
      intro d _; rw [← sum_mul]; rfl
    rw [sum_congr rfl h2]
    unfold mainD3
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hTQ⟩, h2⟩
  have hre : N σ.h σ.m * (∫ θ in (0 : ℝ)..1, σ.f3 θ).re =
      ((N σ.h σ.m : ℂ) * (∫ θ in (0 : ℝ)..1, σ.f3 θ)).re := by
    rw [Complex.re_ofReal_mul]
  have b1 := σ.main_sum3 hb hi
  have b2 : ‖∑ p ∈ centers σ.Q₀, ep p * (σ.Gint3 p - σ.mainD3 p.1)‖ ≤
      2 ^ (-13 : ℝ) + 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ centers σ.Q₀, ‖ep p * (σ.Gint3 p - σ.mainD3 p.1)‖
        = ∑ p ∈ centers σ.Q₀, ‖σ.Gint3 p - σ.mainD3 p.1‖ := by
          refine sum_congr rfl fun p _ => ?_
          rw [norm_mul]; simp [ep, norm_e]
      _ ≤ ∑ p ∈ centers σ.Q₀, (‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m),
            σ.G3 (p.2 : ℤ) p.1 u) - ∫ u in -σ.ℓc p.1..σ.ℓc p.1, σ.G3 (p.2 : ℤ) p.1 u‖ +
          (if p.1 ≤ σ.Tn then 2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (p.1 : ℝ) ^ 2)) else 0)) :=
          sum_le_sum fun p hp => σ.arc_err3 hb hF hi hp
      _ = _ := sum_add_distrib
      _ ≤ 2 ^ (-13 : ℝ) + 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 :=
          add_le_add ((σ.tail_total hb hd3).trans (σ.tail_sum hb)) (σ.repl_sum hb)
  have b3 : ‖(N σ.h σ.m : ℂ) * (∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f3 θ)‖ ≤
      2 ^ (-100 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le]
    exact (σ.off_bound3 hb ho).trans (σ.off_small hb)
  -- the numbers
  have hT2 := σ.Tc_sq hb
  have hD0 := σ.atoms_D0_pos hb
  have hTc := σ.Tc_ge hb
  have hTc0 := σ.Tc_pos
  have n1 : 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 ≤ 150 * 2 ^ 10 / 2 ^ 40 := by
    rw [div_le_div_iff₀ hD0 (by norm_num), mul_assoc _ (σ.Tc ^ 2)]
    exact mul_le_mul_of_nonneg_left hT2 (by positivity)
  have n2 : (σ.Tn : ℝ) * (64 / σ.Tc ^ 2) ≤ 64 / 2 ^ 325 := by
    rw [← σ.Tc_eq, show σ.Tc * (64 / σ.Tc ^ 2) = 64 / σ.Tc by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hTc
  have n3 : (2 : ℝ) ^ (-13 : ℝ) = 1 / 8192 := by
    rw [rpow_neg (by norm_num)]; norm_num
  have n4 : (2 : ℝ) ^ (-100 : ℝ) ≤ 1 / 8192 := by
    rw [rpow_neg (by norm_num)]; norm_num
  have num : (0 : ℝ) < 1 / 4 * (0.06 : ℝ) ^ 2 - 64 / 2 ^ 325 -
      (1 / 8192 + 150 * 2 ^ 10 / 2 ^ 40) - 1 / 8192 / 2 ^ 80 := by norm_num
  have n4' : (2 : ℝ) ^ (-100 : ℝ) ≤ 1 / 8192 / 2 ^ 80 := by
    rw [rpow_neg (by norm_num)]; norm_num
  have r2 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans b2)
  have r3 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans b3)
  have hpos : 0 < N σ.h σ.m * (∫ θ in (0 : ℝ)..1, σ.f3 θ).re := by
    rw [hre, hdec, Complex.add_re, Complex.add_re]
    rw [n3] at r2
    have hsum := add_le_add (add_le_add b1 r2) r3
    have hlow : 0 < (1 / 4 * (0.06 : ℝ) ^ 2 - σ.Tn * (64 / σ.Tc ^ 2)) +
        -(1 / 8192 + 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0) + -(2 : ℝ) ^ (-100 : ℝ) := by
      linarith
    linarith
  exact pos_of_mul_pos_right hpos hN.le

end Setup
end Young.Filler
