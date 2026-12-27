/- Source: claude-review-four, Young/Review/RepMain.lean. -/
import WithBV.Four.RepFinal

/-!
# (replace) from Young's Lemma 5.1 and the two estimates of (holder)
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem ev_big : ∀ᶠ X : ℝ in atTop, 504 * log X ^ 55 ≤ Yof X := by
  have tx : Tendsto (fun X : ℝ => log X ^ (9/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 62
  have ev1 : ∀ᶠ x : ℝ in atTop, x ^ 62 * exp (-x) < 1/504 :=
    (tendsto_order.1 h0).2 _ (by norm_num)
  filter_upwards [tx.eventually ev1, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hX hu
  set u := log X
  set x := u ^ (9/10:ℝ)
  have hx : 504 * x ^ 62 ≤ exp x := by
    rw [exp_neg] at hX
    have := exp_pos x
    rw [mul_inv_lt_iff₀ this] at hX
    linarith
  have hux : u ^ 55 ≤ x ^ 62 := by
    rw [show x ^ 62 = u ^ ((9/10:ℝ) * 62) by
      rw [rpow_mul (by linarith)]; norm_cast]
    rw [show u ^ 55 = u ^ (55:ℝ) by norm_cast]
    exact rpow_le_rpow_of_exponent_le hu (by norm_num)
  have : Yof X = exp x := rfl
  rw [this]; linarith

theorem ev_facts : ∀ᶠ X : ℝ in atTop,
    1 ≤ log X ∧ 1 ≤ Yof X ∧ 64 * Yof X ^ 2 ≤ X / Yof X ∧
      (X / Yof X + 2) ^ (1/100:ℝ) < X / Yof X / 10 ∧ 16 * Yof X ≤ X ∧
      X / Yof X ≤ X ∧ 80 * Yof X < X / Yof X ∧ 1 ≤ X / Yof X ∧ 504 * log X ^ 55 ≤ Yof X := by
  filter_upwards [ev_big, eventually_ge_atTop (exp (2^30))] with X hbig hX
  obtain ⟨-, -, -, -, -, Ysm, Y1, -⟩ := scale_facts hX
  set u := log X
  set Y := Yof X
  have X0 : 0 < X := (exp_pos _).trans_le hX
  have hu : (2:ℝ)^30 ≤ u := by simpa using log_le_log (exp_pos _) hX
  set E := exp (u/8)
  have XE : X = E ^ 8 := by
    rw [← exp_log X0, ← exp_nat_mul]; congr 1; push_cast; ring
  have E2 : (200:ℝ) ≤ E := by
    have := add_one_le_exp (u/8); linarith
  have Y0 : 0 < Y := by linarith
  have QE : E ^ 7 ≤ X / Y := by
    rw [le_div_iff₀ Y0, XE]
    calc E ^ 7 * Y ≤ E ^ 7 * E := mul_le_mul_of_nonneg_left Ysm (by positivity)
      _ = E ^ 8 := by ring
  have E7 : 64 * E ^ 2 ≤ E ^ 7 ∧ 80 * E < E ^ 7 ∧ 200 ≤ E ^ 7 := by
    have h5 : (64:ℝ) ≤ E ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num) E2 5]
    have h6 : (81:ℝ) ≤ E ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) E2 6]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ E ^ 2)]
    · nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0:ℝ) ≤ E)]
    · nlinarith [pow_le_pow_left₀ (by norm_num) E2 7]
  have Q200 : 200 ≤ X / Y := by linarith [E7.2.2]
  refine ⟨?_, Y1, ?_, ?_, ?_, ?_, ?_, ?_, hbig⟩
  · linarith
  · nlinarith [pow_le_pow_left₀ Y0.le Ysm 2, E7.1]
  · set Q := X / Y
    calc (Q + 2) ^ (1/100:ℝ) ≤ (Q + 2) ^ (1/2:ℝ) :=
          rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = √(Q + 2) := (sqrt_eq_rpow _).symm
      _ < Q / 10 := by
          rw [sqrt_lt' (by linarith)]; nlinarith
  · have : E ≤ E ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num) E2 7]
    rw [XE]; nlinarith
  · exact div_le_self X0.le Y1
  · nlinarith [E7.2.1]
  · linarith

/-- (replace) from Young's Lemma 5.1 and the two estimates of (holder). -/
theorem replace_of (h51 : YoungLemma51Two) (hA : HolderGcd) (h4 : FourthMoment) : Replace := by
  obtain ⟨C, C0, hC⟩ := h51
  obtain ⟨A1, A10, hA1⟩ := hA
  obtain ⟨A4, A40, hA4⟩ := h4
  refine ⟨1 + C * (3 * A1 + A4) / 2, by positivity, ?_⟩
  filter_upwards [hA1, hA4, ev_facts] with X h1 h4 hf
  obtain ⟨u1, Y1, hQ64, hQ2, hYX, hQX, h80, Q1, hbig⟩ := hf
  set Y := Yof X
  set Q := X / Y
  set u := log X
  have Y0 : 0 < Y := by linarith
  have u0 : 0 < u := by linarith
  have QY : Q * Y = X := by simp only [Q]; field_simp
  have hb : ∀ L ∈ Ls8 Y, ∀ L' ∈ Ls8 Y, ∀ k : ℤ, k ≠ 0 →
      N2 Q L L' k ≤ 2 * C * (Q * Nat.gcd L L' / Y) * Gf ((L:ℤ) * L' * k).natAbs :=
    fun L hL L' hL' k hk => N2_le_lemma51 C0 hC Y1 hQ64 hQ2 hL hL' hk
  set t := Y / u ^ 3
  have t0 : 0 < t := by positivity
  set κ := 2 * C * (Q / Y)
  have κ0 : 0 ≤ κ := by positivity
  set S1 := ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y,
      lam (L-1) * lam (L'-1) * wA L L' h ^ (4/3:ℝ)
  set S4 := ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y,
      lam (L-1) * lam (L'-1) * Cc (u ^ 12) Y L L' h ^ 4
  set V : ℕ → ℝ := fun L => N2 Q L L 0 * |Cc (u ^ 12) Y L L 0|
  set D : ℕ → ℕ → ℤ → ℝ := fun L L' h => if L' = L then (if h = 0 then V L else 0) else 0
  rw [rep_identity (u ^ 12) Y Q Y1]
  calc _ ≤ ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, lam (L-1) * lam (L'-1) * ∑ h ∈ Hs Y,
        (D L L' h + κ * (3/4 * t * wA L L' h ^ (4/3:ℝ) + 1/4 * Cc (u ^ 12) Y L L' h ^ 4 / t ^ 3)) :=
        sum_le_sum fun L hL => sum_le_sum fun L' hL' =>
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun h _ => pointwise C0 t0 Y1 h80 hb hL hL' h)
            (mul_nonneg (lam_nonneg _) (lam_nonneg _))
    _ = ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y,
        (lam (L-1) * lam (L'-1) * D L L' h +
          (κ * (3/4) * t) * (lam (L-1) * lam (L'-1) * wA L L' h ^ (4/3:ℝ)) +
          (κ / 4 / t ^ 3) * (lam (L-1) * lam (L'-1) * Cc (u ^ 12) Y L L' h ^ 4)) := by
        refine sum_congr rfl fun L _ => sum_congr rfl fun L' _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
    _ = ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, lam (L-1) * lam (L'-1) * ∑ h ∈ Hs Y, D L L' h +
          (κ * (3/4) * t) * S1 + (κ / 4 / t ^ 3) * S4 := by
        simp only [S1, S4, sum_add_distrib, mul_sum]
    _ ≤ X * Y ^ 2 / u ^ 3 + (κ * (3/4) * t) * (A1 * Y ^ 3) +
          (κ / 4 / t ^ 3) * (A4 * Y ^ 7 / u ^ 12) := by
        refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left h1 (by positivity)))
          (mul_le_mul_of_nonneg_left h4 (by positivity))
        simp only [D]
        rw [diag_collapse Y0.le V]
        exact diag_le u1 Y1 QY hYX hQX Q1 hbig
    _ = (1 + C * (3 * A1 + A4) / 2) * X * Y ^ 2 / u ^ 3 := by
        simp only [κ, t]
        rw [← QY]
        field_simp
        ring

end Young.Review
