/- Source: claude-review-four, Young/Review/GcdFinal.lean. -/
import WithBV.Four.GcdHolder

/-!
# `HolderGcd` from Young's Lemma 5.2
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- `r = d^(1/4)`: `r^4 = d`, `√d = r^2`, `d^(4/3) <= d √d`. -/
theorem quarter_facts {d : ℝ} (hd : 1 ≤ d) :
    (d ^ (1/4:ℝ)) ^ 4 = d ∧ √d = (d ^ (1/4:ℝ)) ^ 2 ∧ d ^ (4/3:ℝ) ≤ d * √d ∧ 1 ≤ d ^ (1/4:ℝ) := by
  have d0 : 0 ≤ d := by linarith
  have h4 : (d ^ (1/4:ℝ)) ^ 4 = d := by
    rw [← rpow_natCast, ← rpow_mul d0]; norm_num
  refine ⟨h4, ?_, ?_, one_le_rpow hd (by norm_num)⟩
  · have e : d = ((d ^ (1/4:ℝ)) ^ 2) ^ 2 := by rw [← pow_mul]; exact h4.symm
    conv_lhs => rw [e]
    exact sqrt_sq (by positivity)
  · calc d ^ (4/3:ℝ) ≤ d ^ (3/2:ℝ) := rpow_le_rpow_of_exponent_le hd (by norm_num)
      _ = d * √d := by
          rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add (by linarith), rpow_one,
            sqrt_eq_rpow]

theorem ev_gcd (Ce : ℝ) (Ce0 : 0 < Ce) : ∀ᶠ Y : ℝ in atTop,
    16 ≤ Y ∧ 16640 * Ce * (log Y ^ 2 * (8 * Y) ^ (1/100:ℝ)) ≤ Y ^ (1/20:ℝ) := by
  have lo := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1/25)).bound
    (c := 1 / (33280 * Ce)) (by positivity)
  filter_upwards [lo, eventually_ge_atTop 16] with Y hY Y16
  refine ⟨Y16, ?_⟩
  have Y0 : 0 < Y := by linarith
  have l0 : 0 ≤ log Y := log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (rpow_nonneg l0 _), Real.norm_of_nonneg (rpow_nonneg Y0.le _),
    show log Y ^ (2:ℝ) = log Y ^ 2 by norm_cast] at hY
  have e8 : (8 * Y) ^ (1/100:ℝ) ≤ 2 * Y ^ (1/100:ℝ) := by
    rw [mul_rpow (by norm_num) Y0.le]
    have : (8:ℝ) ^ (1/100:ℝ) ≤ 2 := by
      calc (8:ℝ) ^ (1/100:ℝ) ≤ 8 ^ (1/3:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by
            rw [show (8:ℝ) = 2 ^ (3:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have ey : Y ^ (1/25:ℝ) * Y ^ (1/100:ℝ) = Y ^ (1/20:ℝ) := by
    rw [← rpow_add Y0]; norm_num
  have p1 : 0 ≤ (8 * Y) ^ (1/100:ℝ) := by positivity
  calc 16640 * Ce * (log Y ^ 2 * (8 * Y) ^ (1/100:ℝ))
      ≤ 16640 * Ce * ((1 / (33280 * Ce) * Y ^ (1/25:ℝ)) * (2 * Y ^ (1/100:ℝ))) := by
        gcongr
    _ = Y ^ (1/25:ℝ) * Y ^ (1/100:ℝ) := by field_simp; ring
    _ = _ := ey

theorem lam8_le {Y : ℝ} (hY : 8 ≤ Y) {L : ℕ} (hL : L ∈ Ls8 Y) : lam (L-1) ≤ 2 * log Y := by
  have Y0 : 0 < Y := by linarith
  have l8 : log (8*Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num) Y0.ne']
    have : log (8:ℝ) ≤ log Y := log_le_log (by norm_num) hY
    linarith
  refine (lam_le (by linarith) (M := 8*Y) ?_).trans l8
  have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
  linarith [(rng8 hL).2]

theorem Gz_nat (n : ℕ) : Gz n = Young.Sieve.G n := by
  unfold Gz Gf Young.Sieve.G; rw [Int.natAbs_natCast]

theorem G6_bound {Ce : ℝ} (hCe : ∀ n : ℕ, 0 < n → Young.Sieve.G n ^ 6 ≤ Ce * (n : ℝ) ^ (1/100:ℝ))
    (Ce0 : 0 < Ce) {Y : ℝ} (hY : 1 ≤ Y) {L L' : ℕ} (hL : L ∈ Ls8 Y) (hL' : L' ∈ Ls8 Y)
    {h : ℤ} (hh : h ∈ Hs Y) (hk : (L:ℤ) - L' + 2*h ≠ 0) :
    (Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3 ≤ Ce * (8 * Y) ^ (1/100:ℝ) := by
  have one : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 8 * Y → Young.Sieve.G n ^ 6 ≤ Ce * (8 * Y) ^ (1/100:ℝ) :=
    fun n hn hb => (hCe n hn).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hb (by norm_num)) Ce0.le)
  have pos : ∀ {L : ℕ}, L ∈ Ls8 Y → 0 < L := fun hL => by
    have := (mem_filter.mp hL).2; omega
  have a := one L (pos hL) (by linarith [(rng8 hL).2])
  have b := one L' (pos hL') (by linarith [(rng8 hL').2])
  have kb : ((L:ℤ) - L' + 2*h).natAbs ≤ (8 * Y) := by
    have b1 := mem_Icc.mp hh
    have f1 : ((-⌊Y⌋ : ℤ) : ℝ) ≤ h := by exact_mod_cast b1.1
    have f2 : (h : ℝ) ≤ ⌊Y⌋ := by exact_mod_cast b1.2
    have fY := Int.floor_le Y
    have e : (((L:ℤ) - L' + 2*h).natAbs : ℝ) = |(((L:ℤ) - L' + 2*h : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [e, abs_le]; push_cast at f1 ⊢
    have := rng8 hL; have := rng8 hL'
    constructor <;> linarith
  have c := one _ (Int.natAbs_pos.mpr hk) kb
  rw [Gz_nat, Gz_nat]
  unfold Gz
  have e : Gf ((L:ℤ) - L' + 2*h).natAbs = Young.Sieve.G ((L:ℤ) - L' + 2*h).natAbs := rfl
  rw [e]
  linarith

/-- The first estimate of (holder), from Young's Lemma 5.2. -/
theorem holderGcd (h52 : YoungLemma52) : HolderGcd := by
  obtain ⟨A6, κ6, A6p, ev6⟩ := blockLG h52 6
  obtain ⟨A0, κ0, A0p, ev0⟩ := blockLG h52 0
  obtain ⟨Ck, Ckp, Ak, hK⟩ := sumK 6
  obtain ⟨CG, CGp, hG⟩ := G_pow_le (κ6 + κ0 + κ0 + Ak)
  obtain ⟨Ce, Cep, hCe⟩ := Young.Sieve.exists_G_pow_le_rpow 6 (ε := 1/100) (by norm_num)
  set K1 := 4 * A6 * A0 + A0 ^ 2 * Ck
  refine ⟨5 * (K1 * CG) + 1, by positivity, ?_⟩
  filter_upwards [ev6, ev0, tendsto_Yof.eventually (ev_gcd Ce Cep)] with X e6 e0 hb
  obtain ⟨Y16, hbig⟩ := hb
  set Y := Yof X
  have Y1 : 1 ≤ Y := by linarith
  have Y0 : 0 < Y := by linarith
  set β := 3328 * Ce * (log Y ^ 2 * (8 * Y) ^ (1/100:ℝ)) / Y ^ (1/20:ℝ)
  have β5 : β ≤ 1/5 := by
    have : 0 < Y ^ (1/20:ℝ) := by positivity
    simp only [β]; rw [div_le_iff₀ this]; linarith
  have β0 : 0 ≤ β := by
    have := log_nonneg Y1
    positivity
  have term : ∀ d ∈ Icc 1 ⌊8*Y⌋₊, (d:ℝ) ^ (4/3:ℝ) * Qd Y d ≤
      Y ^ 3 * (K1 * CG + β) * (1 / ((d:ℝ) * (d:ℝ) ^ (1/4:ℝ))) := by
    intro d hd
    obtain ⟨d1, d8⟩ := mem_Icc.mp hd
    have dr : (1:ℝ) ≤ d := by exact_mod_cast d1
    have d8r : (d:ℝ) ≤ 8 * Y := (Nat.cast_le.mpr d8).trans (Nat.floor_le (by linarith))
    obtain ⟨r4, sq, p43, r1⟩ := quarter_facts dr
    set r := (d:ℝ) ^ (1/4:ℝ)
    have r0 : 0 < r := by linarith
    have Qn : 0 ≤ Qd Y d := by
      unfold Qd
      refine sum_nonneg fun L _ => sum_nonneg fun L' _ => sum_nonneg fun h _ => ?_
      refine mul_nonneg (mul_nonneg (lam_nonneg _) (lam_nonneg _)) ?_
      split_ifs
      · have := Gz6_nonneg L; have := Gz6_nonneg L'
        have := Gz6_nonneg ((L:ℤ) - L' + 2*h); positivity
      · exact le_refl 0
    have step1 : (d:ℝ) ^ (4/3:ℝ) * Qd Y d ≤ r ^ 6 * Qd Y d := by
      refine mul_le_mul_of_nonneg_right ?_ Qn
      calc (d:ℝ) ^ (4/3:ℝ) ≤ d * √d := p43
        _ = r ^ 6 := by rw [sq, ← r4]; ring
    have dr4 : (d:ℝ) = r ^ 4 := r4.symm
    by_cases small : (d:ℝ) ≤ Y ^ (1/5:ℝ)
    · -- Lemma 5.2 range
      have Y5 : Y ^ (1/5:ℝ) ≤ Y := by
        calc Y ^ (1/5:ℝ) ≤ Y ^ (1:ℝ) := rpow_le_rpow_of_exponent_le Y1 (by norm_num)
          _ = Y := rpow_one Y
      have dY : (d:ℝ) ≤ Y := small.trans Y5
      have d3 : (d:ℝ) ≤ √(3*Y) := by
        refine small.trans ?_
        calc Y ^ (1/5:ℝ) ≤ Y ^ (1/2:ℝ) := rpow_le_rpow_of_exponent_le Y1 (by norm_num)
          _ = √Y := (sqrt_eq_rpow Y).symm
          _ ≤ √(3*Y) := sqrt_le_sqrt (by linarith)
      have d0 : (0:ℝ) < d := by linarith
      set g := Gz d
      have g1 : 1 ≤ g := Gz_one_le _
      have a6 := e6 d d1 small
      have a0 := e0 d d1 small
      simp only [pow_zero, mul_one] at a0
      have hH : (((Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2 * h)).card : ℝ) ≤ 6 * Y / d := by
        refine (countH (by linarith) d1).trans ?_
        rw [div_add_one d0.ne', div_le_div_iff_of_pos_right d0]
        linarith
      have qs := Qd_small hH (fun L hL L' hL' dL dL' => hK Y1 d1 d3 hL hL' dL dL') a6 a0
        (by positivity) (by positivity)
      set E := κ6 + κ0 + κ0 + Ak
      have gE1 : g ^ κ6 * g ^ κ0 ≤ g ^ E := by
        rw [← pow_add]; exact pow_le_pow_right₀ g1 (by omega)
      have gE2 : g ^ κ0 * g ^ κ0 * g ^ Ak ≤ g ^ E := by
        rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ g1 (by omega)
      have gk0 : 0 ≤ g ^ κ0 * g ^ κ0 * g ^ Ak := by positivity
      have Qb : Qd Y d ≤ (Y/d)^3 * K1 * (CG * r) := by
        calc Qd Y d ≤ 2 * (A6 * (Y / d) * g ^ κ6 * (A0 * (Y / d) * g ^ κ0) * (6 * Y / d / 3)) +
              A0 * (Y / d) * g ^ κ0 * (A0 * (Y / d) * g ^ κ0) * (Ck * (Y / d) * g ^ Ak / 3) := qs
          _ = (Y/d)^3 * (4 * A6 * A0 * (g ^ κ6 * g ^ κ0) +
              A0 ^ 2 * Ck / 3 * (g ^ κ0 * g ^ κ0 * g ^ Ak)) := by ring
          _ ≤ (Y/d)^3 * (4 * A6 * A0 * g ^ E + A0 ^ 2 * Ck * g ^ E) := by
              have t2 : A0 ^ 2 * Ck / 3 * (g ^ κ0 * g ^ κ0 * g ^ Ak) ≤ A0 ^ 2 * Ck * g ^ E := by
                have : A0 ^ 2 * Ck / 3 * (g ^ κ0 * g ^ κ0 * g ^ Ak) ≤
                    A0 ^ 2 * Ck * (g ^ κ0 * g ^ κ0 * g ^ Ak) := by
                  have : 0 ≤ A0 ^ 2 * Ck * (g ^ κ0 * g ^ κ0 * g ^ Ak) := by positivity
                  linarith
                exact this.trans (mul_le_mul_of_nonneg_left gE2 (by positivity))
              have t1 := mul_le_mul_of_nonneg_left gE1 (by positivity : 0 ≤ 4 * A6 * A0)
              exact mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity)
          _ = (Y/d)^3 * K1 * g ^ E := by simp only [K1]; ring
          _ ≤ (Y/d)^3 * K1 * (CG * r) :=
              mul_le_mul_of_nonneg_left (hG d d1) (by positivity)
      calc (d:ℝ) ^ (4/3:ℝ) * Qd Y d ≤ r ^ 6 * Qd Y d := step1
        _ ≤ r ^ 6 * ((Y/d)^3 * K1 * (CG * r)) := mul_le_mul_of_nonneg_left Qb (by positivity)
        _ = Y ^ 3 * (K1 * CG) * (1 / ((d:ℝ) * r)) := by rw [dr4]; field_simp
        _ ≤ _ := by
            gcongr
            linarith
    · -- trivial bound
      have rY : Y ^ (1/20:ℝ) ≤ r := by
        have := rpow_le_rpow (by positivity) (le_of_lt (not_le.mp small)) (by norm_num : (0:ℝ) ≤ 1/4)
        rwa [← rpow_mul Y0.le, show (1/5:ℝ) * (1/4) = 1/20 by norm_num] at this
      have d0 : (0:ℝ) < d := by linarith
      have lY := log_nonneg Y1
      set M6 := Ce * (8 * Y) ^ (1/100:ℝ)
      have M0 : 0 ≤ M6 := by positivity
      have ql := Qd_large Y1 d1 (lm := 2 * log Y) (by positivity)
        (fun L hL => lam8_le (by linarith) hL)
        (fun L hL L' hL' h hh hk => G6_bound hCe Cep Y1 hL hL' hh hk) M0
      have h13 : (4 * Y + 1) / d + 1 ≤ 13 * Y / d := by
        rw [div_add_one d0.ne', div_le_div_iff_of_pos_right d0]
        linarith
      have Ypos : 0 < Y ^ (1/20:ℝ) := by positivity
      calc (d:ℝ) ^ (4/3:ℝ) * Qd Y d ≤ r ^ 6 * Qd Y d := step1
        _ ≤ r ^ 6 * ((2 * log Y * (2 * log Y) * M6) * ((8 * Y / d) * ((8 * Y / d) * (13 * Y / d)))) := by
            refine mul_le_mul_of_nonneg_left (ql.trans ?_) (by positivity)
            gcongr
        _ = Y ^ 3 * (3328 * Ce * (log Y ^ 2 * (8 * Y) ^ (1/100:ℝ))) * (1 / ((d:ℝ) * r)) * (1 / r) := by
            rw [dr4]; simp only [M6]; field_simp; ring
        _ ≤ Y ^ 3 * (3328 * Ce * (log Y ^ 2 * (8 * Y) ^ (1/100:ℝ))) * (1 / ((d:ℝ) * r)) *
              (1 / Y ^ (1/20:ℝ)) := by
            gcongr
        _ = Y ^ 3 * β * (1 / ((d:ℝ) * r)) := by simp only [β]; ring
        _ ≤ _ := by
            gcongr
            have : 0 ≤ K1 * CG := by positivity
            linarith
  calc _ ≤ ∑ d ∈ Icc 1 ⌊8*Y⌋₊, (d:ℝ) ^ (4/3:ℝ) * Qd Y d := S1_le Y
    _ ≤ ∑ d ∈ Icc 1 ⌊8*Y⌋₊, Y ^ 3 * (K1 * CG + β) * (1 / ((d:ℝ) * (d:ℝ) ^ (1/4:ℝ))) :=
        sum_le_sum term
    _ = Y ^ 3 * (K1 * CG + β) * ∑ d ∈ Icc 1 ⌊8*Y⌋₊, 1 / ((d:ℝ) * (d:ℝ) ^ (1/4:ℝ)) := by
        rw [mul_sum]
    _ ≤ Y ^ 3 * (K1 * CG + β) * 5 :=
        mul_le_mul_of_nonneg_left (sum54 _) (by positivity)
    _ ≤ (5 * (K1 * CG) + 1) * Y ^ 3 := by
        have : 0 ≤ Y ^ 3 := by positivity
        nlinarith

end Young.Review
