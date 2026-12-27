/- Source: claude-short-khale, WithBV/ShortKhale/MeanShort.lean. -/
import WithBV.ShortKhale.MeanParts

/-!
# `ShortOfVK`: (short) from the pointwise bound, deduction.tex Sections 5 and 6
-/

open Real Filter MeasureTheory

noncomputable section

namespace ShortKhale

open Review.Almost

lemma ev_P3 (C B : ℝ) : ∀ᶠ u : ℝ in atTop, C + B * Real.log u ≤ 2 * u ^ (9 / 10 : ℝ) := by
  filter_upwards [ev_small_pow |C| 0 (by norm_num), ev_small_pow |B| 0 (by norm_num),
    eventually_ge_atTop (Real.exp 1)] with u h1 h2 hu
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog1 : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  have hu1 : 1 ≤ u := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hu
  simp only [Real.rpow_zero, mul_one] at h1 h2
  have t1 : C ≤ |C| * (1 + Real.log u) := by nlinarith [le_abs_self C, abs_nonneg C]
  have t2 : B * Real.log u ≤ |B| * (1 + Real.log u) := by nlinarith [le_abs_self B, abs_nonneg B]
  have : u ^ (0.28 : ℝ) ≤ u ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have := Real.rpow_nonneg hu0.le (0.28 : ℝ)
  linarith

lemma ev_Q (K : ℝ) : ∀ᶠ u : ℝ in atTop, K ≤ u - u ^ (9 / 10 : ℝ) := by
  have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).eventually_ge_atTop 2
  filter_upwards [h1, eventually_ge_atTop (2 * |K|), eventually_ge_atTop 1] with u h1 h2 h3
  have hu0 : 0 < u := by linarith
  have hsplit : u ^ (0.1 : ℝ) * u ^ (9 / 10 : ℝ) = u := by
    rw [← Real.rpow_add hu0]; norm_num
  have : 2 * u ^ (9 / 10 : ℝ) ≤ u := by
    have := Real.rpow_nonneg hu0.le (9 / 10 : ℝ); nlinarith
  linarith [le_abs_self K]

lemma Q_eq (X : ℕ) (hX : 1 ≤ X) : Q X = Real.exp (Real.log X - Real.log X ^ (9 / 10 : ℝ)) := by
  unfold Q Y
  rw [Real.exp_sub, Real.exp_log (by exact_mod_cast (show 0 < X by omega))]

/-- deduction.tex Sections 5 and 6: the pointwise bound gives (short). -/
theorem shortOfVK : ShortOfVK := by
  intro hVK α β hα hαβ hβ b hb hb0 hbs hb1 φ hφ hφc A hA
  refine ⟨1, one_pos, ?_⟩
  have hvk := hVK b ⟨hb, hb0, hbs, hb1⟩
  obtain ⟨R, hR0, hRt⟩ := hcs_tsupport hφc
  have hR : ∀ s, R < |s| → φ s = 0 := fun s hs => image_eq_zero_of_notMem_tsupport (hRt s hs)
  have hR' : ∀ s, R < |s| → deriv φ s = 0 := fun s hs =>
    image_eq_zero_of_notMem_tsupport fun h' => hRt s hs (tsupport_deriv_subset h')
  obtain ⟨Φ, hΦ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hbc : HasCompactSupport b :=
    HasCompactSupport.intro (isCompact_Icc (a := (1 / 10 : ℝ)) (b := 1 / 3)) fun y hy =>
      Function.notMem_support.mp fun h => hy (Set.Ioo_subset_Icc_self (hbs h))
  obtain ⟨Bb, hBb⟩ := hb.continuous.bounded_above_of_compact_support hbc
  have hΦ' : ∀ s, |φ s| ≤ Φ := fun s => by simpa [Real.norm_eq_abs] using hΦ s
  have hBb' : ∀ y, |b y| ≤ Bb := fun y => by simpa [Real.norm_eq_abs] using hBb y
  have hΦ0 : 0 ≤ Φ := (abs_nonneg _).trans (hΦ' 0)
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb' 0)
  set I0 := ∫ s, |φ s|
  set I1 := ∫ s, |deriv φ s|
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ => abs_nonneg _
  set c1 := 30 * Bb * Φ * (2 * R + 1)
  set c0 := 3 * Bb * I0
  set G2 := 3 * I1 + 3 * I0
  have hc1 : 0 ≤ c1 := by positivity
  have hc0 : 0 ≤ c0 := by positivity
  -- conditions on `u = log X`
  have hlog := Real.tendsto_log_atTop
  have hU2 : ∀ᶠ u : ℝ in atTop, 24 * (c1 + c0) ^ 2 ≤ Real.exp ((A + 8) * Real.log u) := by
    have := hlog.const_mul_atTop (by linarith : (0 : ℝ) < A + 8)
    filter_upwards [this.eventually_ge_atTop (Real.log (24 * (c1 + c0) ^ 2 + 1))] with u hu
    have := Real.exp_le_exp.mpr hu
    rw [Real.exp_log (by positivity)] at this
    linarith
  have hcond : ∀ᶠ u : ℝ in atTop,
      1 ≤ u ∧ 24 * (c1 + c0) ^ 2 ≤ Real.exp ((A + 8) * Real.log u) ∧
      (Real.log (1728 * Bb ^ 2 * G2 ^ 2 + 1) + (6 + A) * Real.log u ≤ 2 * u ^ (9 / 10 : ℝ)) ∧
      (∀ k : ℕ, (k : ℝ) ≤ 3 * u ^ (0.1 : ℝ) →
        Real.log (540 * I0 ^ 2 * Real.exp π + 1) + (4 + 2 * k * (A + 5) + 4 * k + A) * Real.log u +
          k / 70 + (k : ℝ) ^ 2 * (3 + Real.log u) ≤ 2 * u ^ (0.28 : ℝ)) ∧
      Real.log (25 * R + 3) ≤ u - u ^ (9 / 10 : ℝ) :=
    (eventually_ge_atTop 1).and (hU2.and ((ev_P3 _ _).and ((ev_P2_exp A _).and (ev_Q _))))
  have hXlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    hlog.comp tendsto_natCast_atTop_atTop
  filter_upwards [hvk, hXlog.eventually hcond, eventually_ge_atTop 1] with
    X hvkX ⟨hu1, hc2, hc3, hc4, hc5⟩ hX1
  intro d hd hdlog r hr a ha0 haX hsupp
  set u := Real.log X
  set L := Real.log u
  have hu0 : 0 < u := by linarith
  -- the size of `Q X`
  have hQ : 25 * R + 3 ≤ Q X := by
    rw [Q_eq X hX1]
    calc 25 * R + 3 = Real.exp (Real.log (25 * R + 3)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hc5
  have hQ0 : 0 < Q X := by linarith
  have hstd : Std (Q X) φ b := ⟨hQ0, hφ, hφc, hb, hbs⟩
  have hY1 : 1 ≤ Y X := Y_ge_one X hX1
  -- `k` and `N`
  set k := ⌈2 * u ^ (0.1 : ℝ)⌉₊
  have hp1 : 1 ≤ u ^ (0.1 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hkl : 2 * u ^ (0.1 : ℝ) ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 3 * u ^ (0.1 : ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * u ^ (0.1 : ℝ) by positivity)
    have h' : (k : ℝ) < 2 * u ^ (0.1 : ℝ) + 1 := h
    linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  set N := ⌈(β * Y X) ^ k⌉₊
  have hN1 : (β * Y X) ^ k ≤ N := Nat.le_ceil _
  have hβY : 0 ≤ β * Y X := by nlinarith
  have hN2 : (N : ℝ) ≤ (β * Y X) ^ k + 1 := (Nat.ceil_lt_add_one (pow_nonneg hβY k)).le
  have hcore := core_bound b φ X d r a α β hstd hb1 (V := Real.exp (-(u ^ (0.28 : ℝ))))
    (η0 := Real.exp (-(A + 5) * L)) hR0 hR hR' hΦ' hBb' (by omega) (by linarith) (by linarith)
    hY1 (by linarith) hαβ.le hβ hd ha0 haX hsupp (hvkX d hd hdlog r hr) k hk1 N hN1
    (Real.exp_pos _)
  refine hcore.trans ?_
  have p1 := part1_le X A c1 c0 R Φ Bb I0 rfl rfl hc1 hc0 (by linarith) hX1 hu1 hc2
  have p2 := part2_le X A α β I0 k N (by linarith) hαβ.le hβ hX1 hu1 hkl hku hN1 hN2 (hc4 k hku)
  have p3 := part3_le X A Bb G2 hBb0 (by linarith) hX1 hu1 hc3
  have htarget : (1 : ℝ) * Y X ^ 2 * u ^ (-A) = Y X ^ 2 * Real.exp (-A * L) := by
    show _ = Y X ^ 2 * Real.exp (-A * Real.log u)
    rw [Real.rpow_def_of_pos hu0, one_mul, mul_comm (Real.log u) (-A)]
  rw [htarget]
  rw [mul_add, mul_add]
  linarith

end ShortKhale
