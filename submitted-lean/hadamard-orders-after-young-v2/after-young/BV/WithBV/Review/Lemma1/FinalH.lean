/- Source: claude-young-review, Review/Lemma1/FinalH.lean. -/
import WithBV.Review.Lemma1.FinalG

/-!
# The bound for one `T_sigma` at one `X`
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

noncomputable def K1z (z : ℕ) : ℝ := Real.exp 1 * (2 * C1) ^ 3 + cz z + 1
noncomputable def Kz (z : ℕ) : ℝ := 2 + K1z z * 2 ^ 90
noncomputable def Mlog : ℝ := 2 ^ (30 * 57)

/-- The final majorant, a function of `L` tending to zero. -/
noncomputable def Ffun (z : ℕ) (CT cT cS L : ℝ) : ℝ :=
  Aof (Kz z) (K1z z) Mlog CT (CT * 100 ^ (1 / 2 ^ 19 : ℝ)) * L ^ (-(1 / 2 ^ 20) : ℝ) +
    Bof (Kz z) CT Cmc * (L ^ 61 * Real.exp (-(min (1 / 2 ^ 18) cS * L ^ (min cT (1 / 2)))))

theorem K1z_pos (z : ℕ) : 0 < K1z z := by
  unfold K1z; have := cz_nonneg z; have := Real.exp_pos 1; have := C1_pos
  have : 0 < Real.exp 1 * (2 * C1) ^ 3 := by positivity
  linarith

theorem tendsto_Ffun (z : ℕ) (CT cT cS : ℝ) (hcT : 0 < cT) (hcS : 0 < cS) :
    Tendsto (Ffun z CT cT cS) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => L ^ (-(1 / 2 ^ 20) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 := lim_pow_exp 61 (min (1 / 2 ^ 18) cS) (min cT (1 / 2)) (lt_min (by norm_num) hcS)
    (lt_min hcT (by norm_num))
  have h2' : Tendsto (fun L : ℝ => L ^ 61 * Real.exp (-(min (1 / 2 ^ 18) cS * L ^ (min cT (1 / 2)))))
      atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards with L
    rw [show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have := (h1.const_mul (Aof (Kz z) (K1z z) Mlog CT (CT * 100 ^ (1 / 2 ^ 19 : ℝ)))).add
    (h2'.const_mul (Bof (Kz z) CT Cmc))
  simp only [mul_zero, add_zero] at this
  exact this

set_option maxHeartbeats 1000000 in
theorem sigma_final {c0 cT CT cS w0 : ℝ} (hcT : 0 < cT) (hCT : 0 < CT) (hcS : 0 < cS)
    (hT17 : ∀ X H w : ℝ, 2 ≤ X ^ (5 / 8 + 1 / 8 : ℝ) → X ^ (5 / 8 + 1 / 8 : ℝ) ≤ H → H ≤ X →
      2 ≤ w → w ≤ Real.exp (Real.log X ^ (1 / 10 : ℝ)) →
      normI 17 X H (diffT c0 w) ≤ CT * (w ^ (-((2 : ℝ) ^ (-((17 : ℕ) : ℝ) - 2))) +
        Real.exp (-(Real.log X ^ cT))))
    (hsd : ∀ w ≥ w0, ∀ n : ℕ, 1 ≤ n →
      ‖siegelModel c0 w n - (cramer w n : ℂ)‖ ≤ cramer w n * (n : ℝ) ^ (-(cS * w ^ (-ε1))))
    {z : ℕ} (hz : 2 ≤ z) {X : ℕ}
    (hL : 70 ^ 4 ≤ Lg X) (hLz : 100 * ((z : ℝ) + 1) ≤ Lg X) (hLw : 100 * w0 ≤ Lg X)
    (hlog : 1 ≤ Real.log (Lg X)) (hΔ : (Δ X : ℝ) ≤ 4 * Real.log (Lg X))
    (hl3 : Real.log (Lg X) ^ 3 ≤ Lg X / (4 * K1z z + 4))
    (hl10 : C1 * Real.log (Lg X) ≤ Lg X ^ (1 / 10 : ℝ)) (hX : 8 * Y X < X)
    (σ : Fin 4 × Fin 2 → Bool) :
    |Tσ z X σ - M0r (Δ X) (Nn X) (Y X) * ∏ p ∈ primesIn 3 ⌊Lg X / 100⌋₊,
        Ealm p (if p ≤ z then univ else Sσ σ)| ≤
      Y X ^ 7 / (Δ X : ℝ) ^ 6 * Ffun z CT cT cS (Lg X) := by
  have hYe : Y X = Real.exp (Lg X) := Y_eq X
  set L := Lg X with hLdef
  have L1 : 1 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  have hLY : L ≤ Y X := by rw [hYe]; linarith [Real.add_one_le_exp L]
  have hY4 : (70 : ℝ) ^ 4 ≤ Y X := le_trans hL hLY
  set w1 := L ^ C1 with hw1def
  set w2 := L / 100 with hw2def
  have hw1L : L ≤ w1 := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ C1 := Real.rpow_le_rpow_of_exponent_le L1 C1_pos
  have hw2L : w2 ≤ L := by rw [hw2def]; linarith
  have hw23 : (3 : ℝ) ≤ w2 := by rw [hw2def, le_div_iff₀ (by norm_num)]; linarith
  have hw13 : (3 : ℝ) ≤ w1 := by linarith
  have hR3 : 3 ≤ ⌊w2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hRle : (⌊w2⌋₊ : ℝ) ≤ L / 100 := Nat.floor_le (by linarith)
  have hz2 : z ≤ ⌊w2⌋₊ := Nat.le_floor (by rw [hw2def, le_div_iff₀ (by norm_num)]; linarith)
  have h21 : ⌊w2⌋₊ ≤ ⌊w1⌋₊ := Nat.floor_le_floor (hw2L.trans hw1L)
  -- the slot bounds
  have hl3a : Real.log L ^ 3 ≤ L / 4 := hl3.trans
    (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [K1z_pos z]))
  have hl3K : K1z z * Real.log L ^ 3 ≤ L / 4 := by
    rw [le_div_iff₀ (by linarith [K1z_pos z])] at hl3
    have := K1z_pos z
    nlinarith
  have Ew1 := Ew_le_log L1 hlog
  have l3pos : 1 ≤ Real.log L ^ 3 := one_le_pow₀ hlog
  have cz0 := cz_nonneg z
  have hBB1 : Ew w1 + cz z + 1 ≤ K1z z * Real.log L ^ 3 := by
    unfold K1z; nlinarith
  have Ew0 : 0 ≤ Ew w1 := Ew_nonneg _
  have EwL : Ew w1 ≤ L / 4 := by linarith
  have Ew2 : Ew w2 ≤ Ew w1 := Ew_mono h21 (by omega)
  have Ew20 : 0 ≤ Ew w2 := Ew_nonneg _
  have l90 : Real.log L ^ 3 ≤ 2 ^ 90 * L := by
    have := log_pow_le 3 L1
    have h' : L ^ ((3 : ℕ) / 2 ^ 30 : ℝ) ≤ L ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
    rw [Real.rpow_one] at h'
    calc Real.log L ^ 3 ≤ 2 ^ (30 * 3) * L ^ ((3 : ℕ) / 2 ^ 30 : ℝ) := this
      _ ≤ 2 ^ 90 * L := by norm_num; linarith
  have hK1 := K1z_pos z
  have hBBK : Ew w1 + cz z + 1 ≤ Kz z * L := by
    unfold Kz
    have : K1z z * Real.log L ^ 3 ≤ K1z z * (2 ^ 90 * L) := mul_le_mul_of_nonneg_left l90 hK1.le
    linarith only [this, hBB1, L0]
  have hlog15 : Real.log (15 * Real.exp L) = Real.log 15 + L := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp]
  have l15 : Real.log 15 ≤ 14 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 by norm_num); linarith
  have l15' : 0 ≤ Real.log 15 := Real.log_nonneg (by norm_num)
  have hBAK : Real.log (15 * Real.exp L) + Ew w1 + cz z + 1 ≤ Kz z * L := by
    rw [hlog15]
    unfold Kz
    have : K1z z * Real.log L ^ 3 ≤ K1z z * (2 ^ 90 * L) := mul_le_mul_of_nonneg_left l90 hK1.le
    linarith only [this, hBB1, l15, hL]
  have hBA0 : 0 ≤ Real.log (15 * Real.exp L) + Ew w1 + cz z + 1 := by rw [hlog15]; linarith
  have hBt : Btf (Real.exp L) w1 ≤ 2 * L := by unfold Btf; rw [hlog15]; linarith
  have hBt0 : 0 ≤ Btf (Real.exp L) w1 := by unfold Btf; rw [hlog15]; linarith
  have hΔ1 : 1 ≤ Δ X := Δ_pos X
  have hΔL : (Δ X : ℝ) ≤ L := by
    have : Real.log L ≤ Real.log L ^ 3 := le_self_pow₀ hlog (by norm_num)
    linarith
  -- P and N
  have hP1 : 320 * Real.exp L ≤ Pp X := hYe ▸ Pp_ge X
  have hP2 : (Pp X : ℝ) ≤ 680 * Real.exp L := hYe ▸ Pp_le X (by linarith)
  have hN : 2 * (Nn X : ℝ) + 1 ≤ 35 * Real.exp L := hYe ▸ twoN_le X (by linarith)
  -- the Siegel correction
  have hw02 : w0 ≤ w2 := by rw [hw2def, le_div_iff₀ (by norm_num)]; linarith
  have hw01 : w0 ≤ w1 := hw02.trans (hw2L.trans hw1L)
  have hsc : ∀ w ≥ w0, 0 ≤ w → ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w n - cramer w n‖ ≤ cramer w n := by
    intro w hw hw' n hn
    refine (hsd w hw n hn).trans (mul_le_of_le_one_right (cramer_nonneg _ _) ?_)
    have : 0 ≤ cS * w ^ (-ε1) := mul_nonneg hcS.le (Real.rpow_nonneg hw' _)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have hs : ∀ w ≥ w0, 3 ≤ w → ∀ n : ℕ, 3 * Y X ≤ n →
      ‖siegelModel c0 w n - cramer w n‖ ≤ Ew w * (3 * Y X) ^ (-(cS * w ^ (-ε1))) := by
    intro w hw hw3 n hn
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    refine (hsd w hw n hn1).trans ?_
    have x0 : 0 ≤ cS * w ^ (-ε1) := mul_nonneg hcS.le (Real.rpow_nonneg (by linarith) _)
    exact mul_le_mul (cramer_le w hw3 n)
      (Real.rpow_le_rpow_of_nonpos (by linarith) hn (by linarith))
      (Real.rpow_nonneg (by positivity) _) (Ew_nonneg w)
  set s1 := Ew w1 * (3 * Y X) ^ (-(cS * w1 ^ (-ε1))) with hs1def
  set s2 := Ew w2 * (3 * Y X) ^ (-(cS * w2 ^ (-ε1))) with hs2def
  have s10 : 0 ≤ s1 := mul_nonneg Ew0 (Real.rpow_nonneg (by linarith) _)
  have s20 : 0 ≤ s2 := mul_nonneg Ew20 (Real.rpow_nonneg (by linarith) _)
  -- the Teravainen bounds
  have hw1e : w1 ≤ Real.exp (Real.log (Y X) ^ (1 / 10 : ℝ)) := by
    show L ^ C1 ≤ Real.exp (L ^ (1 / 10 : ℝ))
    rw [Real.rpow_def_of_pos L0]
    exact Real.exp_le_exp.mpr (by linarith)
  set c1 := CT * (w1 ^ (-((2 : ℝ) ^ (-((17 : ℕ) : ℝ) - 2))) + Real.exp (-(L ^ cT))) with hc1def
  set c2 := CT * (w2 ^ (-((2 : ℝ) ^ (-((17 : ℕ) : ℝ) - 2))) + Real.exp (-(L ^ cT))) with hc2def
  have c10 : 0 ≤ c1 :=
    mul_nonneg hCT.le (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
  have c20 : 0 ≤ c2 :=
    mul_nonneg hCT.le (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
  have hT1 : ∀ j, normI 17 (X0f (Y X) j) (H0f (Y X) j) (diffT c0 w1) ≤ c1 :=
    fun j => tera_apply hT17 hcT hCT.le hY4 (by linarith) hw1e j
  have hT2 : ∀ j, normI 17 (X0f (Y X) j) (H0f (Y X) j) (diffT c0 w2) ≤ c2 :=
    fun j => tera_apply hT17 hcT hCT.le hY4 (by linarith) ((hw2L.trans hw1L).trans hw1e) j
  -- the main term condition
  have hQ : 8 * Y X + ((2 * Δ X * ∏ p ∈ primesIn 3 ⌊w2⌋₊, p : ℕ) : ℝ) + 1 ≤ Nn X := by
    push_cast
    have pp := primes_prod_le (L := L) hRle
    have pp0 : 0 ≤ ∏ p ∈ primesIn 3 ⌊w2⌋₊, (p : ℝ) := prod_nonneg fun _ _ => by positivity
    have hL2 : L ≤ 2 * Real.exp (L / 2) := by have := Real.add_one_le_exp (L / 2); linarith
    have e1 : Real.exp (L / 2) * Real.exp (L / 50) ≤ Real.exp L := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have a : 2 * (Δ X : ℝ) * ∏ p ∈ primesIn 3 ⌊w2⌋₊, (p : ℝ) ≤ 2 * L * Real.exp (L / 50) := by
      have := mul_le_mul hΔL pp pp0 (by linarith)
      linarith
    have b : 2 * L * Real.exp (L / 50) ≤ 4 * Real.exp L := by
      calc 2 * L * Real.exp (L / 50) ≤ 2 * (2 * Real.exp (L / 2)) * Real.exp (L / 50) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 4 * (Real.exp (L / 2) * Real.exp (L / 50)) := by ring
        _ ≤ 4 * Real.exp L := by linarith
    have c : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
    have := Nn_ge X
    rw [hYe] at this ⊢
    linarith
  have sb := sigma_bound z X hz σ c0 w1 w2 c1 c2 s1 s2 (P := Pp X) (N := Nn X) (Pp_ne_two X)
    (Pp_spec X).2.1 (by linarith) hX (Nn_ge X) hw13 hw23 hz2 h21 c10 c20 hT1 hT2
    (hsc w1 hw01 (by linarith)) (hsc w2 hw02 (by linarith)) s10 s20
    (hs w1 hw01 hw13) (hs w2 hw02 hw23) hQ
  rw [M0c_eq] at sb
  have eL : ((Tσ z X σ : ℝ) : ℂ) - (M0r (Δ X) (Nn X) (Y X) : ℂ) *
      ∏ p ∈ primesIn 3 ⌊w2⌋₊, (Ealm p (if p ≤ z then univ else Sσ σ) : ℂ) =
      ((Tσ z X σ - M0r (Δ X) (Nn X) (Y X) *
        ∏ p ∈ primesIn 3 ⌊w2⌋₊, Ealm p (if p ≤ z then univ else Sσ σ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [eL, Complex.norm_real, Real.norm_eq_abs] at sb
  refine sb.trans ?_
  rw [hYe]
  have rb := rhs_bound (L := L) (by linarith) hP1 hP2 hN hR3 hRle hΔ1 hΔL hBA0
    (show 0 ≤ Ew w1 + cz z + 1 by linarith) hBt0 hBt c10 c20 s10 s20
  have hs1 : s1 ≤ L ^ 1 * Real.exp (-(cS * L ^ (1 / 2 : ℝ))) := by
    rw [hs1def, hYe]
    exact s_conv L1 Ew0 (by linarith) hcS.le (w1_neg L1).ge
  have hs2 : s2 ≤ L ^ 1 * Real.exp (-(cS * L ^ (1 / 2 : ℝ))) := by
    rw [hs2def, hYe]
    exact s_conv L1 Ew20 (by linarith) hcS.le (w2_neg (by linarith))
  have hc1 : c1 ≤ CT * L ^ (-20 : ℝ) + CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))) :=
    le_of_eq (c1_conv L1)
  have hc2 : c2 ≤ CT * 100 ^ (1 / 2 ^ 19 : ℝ) * L ^ (-(1 / 2 ^ 19) : ℝ) +
      CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))) := le_of_eq (c2_conv L1)
  have hM : Real.log L ^ 57 ≤ Mlog * L ^ ((57 : ℕ) / 2 ^ 30 : ℝ) := log_pow_le 57 L1
  have ib := inner_bound (L := L) (Δ := (Δ X : ℝ)) L1 (by positivity) hΔ hΔL hBA0 hBAK
    (show 0 ≤ Ew w1 + cz z + 1 by linarith) hBBK hBB1 (show 0 ≤ Kz z by unfold Kz; positivity)
    hK1.le hCT.le (show 0 ≤ CT * 100 ^ (1 / 2 ^ 19 : ℝ) by positivity) hM
    (show 0 ≤ Cmc by unfold Cmc; positivity) c10 hc1 c20 hc2 s10 hs1 s20 hs2
    (le_min (by norm_num) hcS.le) (min_le_left _ _) (min_le_right _ _) (min_le_left _ _)
    (min_le_right _ _)
  refine rb.trans ?_
  have hD : (0 : ℝ) < (Δ X : ℝ) ^ 6 := by positivity
  have e : Real.exp L ^ 7 * Inner L (Real.log (15 * Real.exp L) + Ew w1 + cz z + 1)
      (Ew w1 + cz z + 1) c1 c2 s1 s2 Cmc = Real.exp L ^ 7 / (Δ X : ℝ) ^ 6 *
      ((Δ X : ℝ) ^ 6 * Inner L (Real.log (15 * Real.exp L) + Ew w1 + cz z + 1)
        (Ew w1 + cz z + 1) c1 c2 s1 s2 Cmc) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left ib (by positivity)

end Review.Lemma1
