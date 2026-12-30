/- Source: claude-short-khale, WithBV/ShortKhale/GenMeanParts.lean. -/
import WithBV.ShortKhale.GenMeanCore
import WithBV.ShortKhale.MeanAsymp

/-!
# The three parts of the final bound against `Y^2 (log X)^(-A)`

Throughout `u = log X`, `L = log u`, `η0 = exp(-(A+5) L) = u^(-(A+5))`.
-/

open Real Filter

noncomputable section

namespace ShortKhale.Gen

open Review.Almost (lam)

lemma QY (X : ℝ) : Q X * Y X = X := by
  unfold Q; field_simp [(Y_pos X).ne']

lemma log_Y (X : ℝ) : Real.log (Y X) = Real.log X ^ (9 / 10 : ℝ) := by
  unfold Y; rw [Real.log_exp]

lemma Y_ge_one (X : ℝ) (hX : 1 ≤ X) : 1 ≤ Y X := by
  unfold Y
  apply Real.one_le_exp
  exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hX)) _

lemma log_Q_le (X : ℝ) (hX : 1 ≤ X) (hQ : 0 < Q X) : Real.log (Q X) ≤ Real.log X := by
  apply Real.log_le_log hQ
  unfold Q
  exact div_le_self (by linarith) (Y_ge_one X hX)

/-- The small-`P` part. -/
lemma part1_le (X : ℝ) (A c1 c0 R Φ Bb I0 : ℝ) (hc1 : c1 = 30 * Bb * Φ * (2 * R + 1))
    (hc0 : c0 = 3 * Bb * I0) (hc10 : 0 ≤ c1) (hc00 : 0 ≤ c0) (hQ : 1 ≤ Q X) (hX : 1 ≤ X)
    (hu : 1 ≤ Real.log X)
    (hcond : 24 * (c1 + c0) ^ 2 ≤ Real.exp ((A + 8) * Real.log (Real.log X))) :
    4 * (X : ℝ) ^ 2 * (Real.exp (-(A + 5) * Real.log (Real.log X)) ^ 2 *
      (2 * (10 * Bb * Real.log (Q X) / Q X * (3 * Φ) * (2 * R + 1) +
        Bb * (3 * I0 / Q X)) ^ 2)) ≤
      Y X ^ 2 * Real.exp (-A * Real.log (Real.log X)) / 3 := by
  set u := Real.log X
  set L := Real.log u
  have hQ0 : 0 < Q X := by linarith
  have hlQ : 0 ≤ Real.log (Q X) := Real.log_nonneg hQ
  have hlQu : Real.log (Q X) ≤ u := log_Q_le X hX hQ0
  have hM : 10 * Bb * Real.log (Q X) / Q X * (3 * Φ) * (2 * R + 1) + Bb * (3 * I0 / Q X) =
      (c1 * Real.log (Q X) + c0) / Q X := by
    rw [hc1, hc0]; field_simp; ring
  rw [hM]
  have hX' : (X : ℝ) = Q X * Y X := (QY X).symm
  have hcu : c1 * Real.log (Q X) + c0 ≤ (c1 + c0) * u := by nlinarith
  have hcu0 : 0 ≤ c1 * Real.log (Q X) + c0 := by positivity
  have hu2 : u ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hη : Real.exp (-(A + 5) * L) ^ 2 = Real.exp (-(2 * A + 10) * L) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hη, show (X : ℝ) ^ 2 = (Q X * Y X) ^ 2 by rw [QY]]
  have e1 : 4 * (Q X * Y X) ^ 2 * (Real.exp (-(2 * A + 10) * L) *
      (2 * ((c1 * Real.log (Q X) + c0) / Q X) ^ 2)) =
      8 * Y X ^ 2 * Real.exp (-(2 * A + 10) * L) * (c1 * Real.log (Q X) + c0) ^ 2 := by
    field_simp; ring
  rw [e1]
  have hY2 : 0 < Y X ^ 2 := by have := Y_pos X; positivity
  have h1 : (c1 * Real.log (Q X) + c0) ^ 2 ≤ (c1 + c0) ^ 2 * Real.exp (2 * L) := by
    rw [← hu2, ← mul_pow]; exact pow_le_pow_left₀ hcu0 hcu 2
  have h2 : Real.exp (-(2 * A + 10) * L) * Real.exp (2 * L) * Real.exp ((A + 8) * L) =
      Real.exp (-A * L) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hE := Real.exp_pos (-(2 * A + 10) * L)
  have hE2 := Real.exp_pos (2 * L)
  calc 8 * Y X ^ 2 * Real.exp (-(2 * A + 10) * L) * (c1 * Real.log (Q X) + c0) ^ 2
      ≤ 8 * Y X ^ 2 * Real.exp (-(2 * A + 10) * L) * ((c1 + c0) ^ 2 * Real.exp (2 * L)) := by
        gcongr
    _ = Y X ^ 2 * (Real.exp (-(2 * A + 10) * L) * Real.exp (2 * L)) * (24 * (c1 + c0) ^ 2) / 3 := by
        ring
    _ ≤ Y X ^ 2 * (Real.exp (-(2 * A + 10) * L) * Real.exp (2 * L)) *
          Real.exp ((A + 8) * L) / 3 := by gcongr
    _ = Y X ^ 2 * Real.exp (-A * L) / 3 := by rw [mul_assoc (Y X ^ 2), h2]

/-- The tail part. -/
lemma part3_le (X : ℝ) (A Bb G2 : ℝ) (hBb : 0 ≤ Bb) (hQ : 1 ≤ Q X) (hX : 1 ≤ X)
    (hu : 1 ≤ Real.log X)
    (hcond : Real.log (1728 * Bb ^ 2 * G2 ^ 2 + 1) + (6 + A) * Real.log (Real.log X) ≤
      2 * Real.log X ^ (9 / 10 : ℝ)) :
    4 * (X : ℝ) ^ 2 * ((Real.log X ^ 2) ^ 2 * (10 * Bb * Real.log (Q X) + 2 * Bb) ^ 2 * G2 ^ 2 /
      (2 * π * ((X : ℝ) ^ 2 / (2 * π)))) ≤
      Y X ^ 2 * Real.exp (-A * Real.log (Real.log X)) / 3 := by
  set u := Real.log X
  set L := Real.log u
  have hpi := Real.pi_pos
  have hX' : (0 : ℝ) < X := by linarith
  have hQ0 : 0 < Q X := by linarith
  have hlQ : 0 ≤ Real.log (Q X) := Real.log_nonneg hQ
  have hlQu : Real.log (Q X) ≤ u := log_Q_le X hX hQ0
  have e1 : 4 * (X : ℝ) ^ 2 * ((u ^ 2) ^ 2 * (10 * Bb * Real.log (Q X) + 2 * Bb) ^ 2 * G2 ^ 2 /
      (2 * π * ((X : ℝ) ^ 2 / (2 * π)))) =
      4 * u ^ 4 * (10 * Bb * Real.log (Q X) + 2 * Bb) ^ 2 * G2 ^ 2 := by
    field_simp
  rw [e1]
  have hB : 10 * Bb * Real.log (Q X) + 2 * Bb ≤ 12 * Bb * u := by nlinarith
  have hB0 : 0 ≤ 10 * Bb * Real.log (Q X) + 2 * Bb := by positivity
  have h1 : 4 * u ^ 4 * (10 * Bb * Real.log (Q X) + 2 * Bb) ^ 2 * G2 ^ 2 ≤
      (1728 * Bb ^ 2 * G2 ^ 2 + 1) * u ^ 6 / 3 := by
    have := pow_le_pow_left₀ hB0 hB 2
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have : 4 * u ^ 4 * (10 * Bb * Real.log (Q X) + 2 * Bb) ^ 2 * G2 ^ 2 ≤
        4 * u ^ 4 * (12 * Bb * u) ^ 2 * G2 ^ 2 := by gcongr
    nlinarith [sq_nonneg G2, sq_nonneg Bb, pow_nonneg (show (0:ℝ) ≤ u by linarith) 6]
  refine h1.trans ?_
  -- `(K+1) u^6 ≤ Y^2 u^(-A)` from the condition
  have hu6 : u ^ 6 = Real.exp (6 * L) := by
    rw [show 6 * L = (6 : ℕ) * L by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hY2 : Y X ^ 2 = Real.exp (2 * u ^ (9 / 10 : ℝ)) := by
    simp only [u]; unfold Y; rw [← Real.exp_nat_mul]; norm_num
  have hK : 1728 * Bb ^ 2 * G2 ^ 2 + 1 = Real.exp (Real.log (1728 * Bb ^ 2 * G2 ^ 2 + 1)) :=
    (Real.exp_log (by positivity)).symm
  rw [hu6, hY2, hK, ← Real.exp_add, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith

lemma exp_pow_nat (x : ℝ) (n : ℕ) : Real.exp x ^ n = Real.exp (n * x) := (Real.exp_natCast_mul n x).symm

set_option maxHeartbeats 1000000 in
/-- The large-`P` part. -/
lemma part2_le (X : ℝ) (A α β I0 : ℝ) (k N : ℕ) (hα : 7 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 7.1)
    (hX : 1 ≤ X) (hu : 1 ≤ Real.log X)
    (hkl : 2 * Real.log X ^ (0.1 : ℝ) ≤ k) (hku : (k : ℝ) ≤ 3 * Real.log X ^ (0.1 : ℝ))
    (hN1 : (β * Y X) ^ k ≤ N) (hN2 : (N : ℝ) ≤ (β * Y X) ^ k + 1)
    (hcond : Real.log (540 * I0 ^ 2 * Real.exp π + 1) +
      (4 + 2 * k * (A + 5) + 4 * k + A) * Real.log (Real.log X) + k / 70 +
        (k : ℝ) ^ 2 * (3 + Real.log (Real.log X)) ≤ 2 * Real.log X ^ (0.28 : ℝ)) :
    4 * (X : ℝ) ^ 2 * ((Real.log X ^ 2) ^ 2 * Real.exp (-(Real.log X ^ (0.28 : ℝ))) ^ 2 *
      (3 * I0 / Q X) ^ 2 / Real.exp (-(A + 5) * Real.log (Real.log X)) ^ (2 * k) *
        (Real.exp π * ((X : ℝ) ^ 2 / (2 * π) + 2 * N) * ((Real.log X ^ 2) ^ (2 * k) /
          (α * Y X) ^ k * (1 + Real.log N) ^ (k * k)))) ≤
      Y X ^ 2 * Real.exp (-A * Real.log (Real.log X)) / 3 := by
  set u := Real.log X
  set L := Real.log u
  have hpi := Real.pi_pos
  have hu0 : 0 < u := by linarith
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hY1 : 1 ≤ Y X := Y_ge_one X hX
  have hY0 : 0 < Y X := Y_pos X
  have hQ0 : 0 < Q X := by unfold Q; positivity
  have hXQ : (X : ℝ) = Q X * Y X := (QY X).symm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- exponential forms
  have hu2 : u ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = ((2 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, Real.exp_log hu0]
  have e1 : (u ^ 2) ^ 2 = Real.exp (4 * L) := by
    rw [hu2, exp_pow_nat]; congr 1; push_cast; ring
  have e2 : (u ^ 2) ^ (2 * k) = Real.exp (4 * k * L) := by
    rw [hu2, exp_pow_nat]; congr 1; push_cast; ring
  have e3 : Real.exp (-(u ^ (0.28 : ℝ))) ^ 2 = Real.exp (-2 * u ^ (0.28 : ℝ)) := by
    rw [exp_pow_nat]; congr 1; push_cast; ring
  have e4 : Real.exp (-(A + 5) * L) ^ (2 * k) = (Real.exp (2 * k * (A + 5) * L))⁻¹ := by
    rw [exp_pow_nat, ← Real.exp_neg]; congr 1; push_cast; ring
  -- `Y^k ≥ X^2`
  have hYk : (X : ℝ) ^ 2 ≤ Y X ^ k := by
    have h1 : Y X ^ k = Real.exp (k * u ^ (9 / 10 : ℝ)) := by
      simp only [u]; unfold Y; rw [exp_pow_nat]
    have h2 : (X : ℝ) ^ 2 = Real.exp (2 * u) := by
      rw [show 2 * u = ((2 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul,
        Real.exp_log (by linarith)]
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hsplit : u ^ (0.1 : ℝ) * u ^ (9 / 10 : ℝ) = u := by
      rw [← Real.rpow_add hu0]; norm_num
    have : 0 ≤ u ^ (9 / 10 : ℝ) := Real.rpow_nonneg hu0.le _
    nlinarith
  have hαY : Y X ^ k ≤ (α * Y X) ^ k := by
    rw [mul_pow]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  have hαk : 0 < (α * Y X) ^ k := by positivity
  have hβk1 : 1 ≤ (β * Y X) ^ k := one_le_pow₀ (by nlinarith)
  have hratio : (β * Y X) ^ k / (α * Y X) ^ k ≤ Real.exp (k / 70) := by
    rw [← div_pow, mul_div_mul_right _ _ hY0.ne']
    have h1 : β / α ≤ 1 + 1 / 70 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 1 + 1 / 70 ≤ Real.exp (1 / 70) := by linarith [Real.add_one_le_exp (1 / 70 : ℝ)]
    calc (β / α) ^ k ≤ Real.exp (1 / 70) ^ k :=
          pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) (h1.trans h2) k
      _ = Real.exp (k / 70) := by rw [exp_pow_nat]; ring_nf
  have s3 : ((X : ℝ) ^ 2 / (2 * π) + 2 * N) / (α * Y X) ^ k ≤ 5 * Real.exp (k / 70) := by
    have h1 : (X : ℝ) ^ 2 / (2 * π) / (α * Y X) ^ k ≤ 1 := by
      rw [div_le_one hαk]
      have : (X : ℝ) ^ 2 / (2 * π) ≤ (X : ℝ) ^ 2 := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
      linarith
    have h2 : 2 * (N : ℝ) / (α * Y X) ^ k ≤ 4 * Real.exp (k / 70) := by
      have : 2 * (N : ℝ) ≤ 4 * (β * Y X) ^ k := by linarith
      calc 2 * (N : ℝ) / (α * Y X) ^ k ≤ 4 * (β * Y X) ^ k / (α * Y X) ^ k :=
            div_le_div_of_nonneg_right this hαk.le
        _ = 4 * ((β * Y X) ^ k / (α * Y X) ^ k) := by ring
        _ ≤ 4 * Real.exp (k / 70) := by gcongr
    have he := Real.one_le_exp (show (0 : ℝ) ≤ k / 70 by positivity)
    rw [add_div]; linarith
  -- `(1 + log N)^{k^2} ≤ exp(k^2 (3 + L))`
  have hN0 : (1 : ℝ) ≤ N := hβk1.trans hN1
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN0
  have hlogN : 1 + Real.log N ≤ Real.exp (3 + L) := by
    have h1 : Real.log N ≤ Real.log (2 * (β * Y X) ^ k) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * (β * Y X) ^ k) = Real.log 2 + k * (Real.log β + u ^ (9 / 10 : ℝ)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by linarith) hY0.ne', log_Y]
    have hl2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlb : Real.log β ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      have h := Real.exp_one_gt_d9
      have h' : Real.exp 2 = Real.exp 1 ^ 2 := by rw [exp_pow_nat]; norm_num
      have : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [h']; norm_num at this; linarith
    have hp1 : u ^ (0.1 : ℝ) ≤ u := by
      calc u ^ (0.1 : ℝ) ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
        _ = u := Real.rpow_one u
    have hsplit : u ^ (0.1 : ℝ) * u ^ (9 / 10 : ℝ) = u := by
      rw [← Real.rpow_add hu0]; norm_num
    have hp9 : 0 ≤ u ^ (9 / 10 : ℝ) := Real.rpow_nonneg hu0.le _
    have h3 : 1 + Real.log N ≤ 11 * u := by
      have ha : (k : ℝ) * (2 + u ^ (9 / 10 : ℝ)) ≤ 3 * u ^ (0.1 : ℝ) * (2 + u ^ (9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right hku (by positivity)
      have hb : 3 * u ^ (0.1 : ℝ) * (2 + u ^ (9 / 10 : ℝ)) = 6 * u ^ (0.1 : ℝ) + 3 * u := by
        linear_combination (3 : ℝ) * hsplit
      have hc : (k : ℝ) * Real.log β ≤ k * 2 := mul_le_mul_of_nonneg_left hlb hk0
      have hd : Real.log N ≤ Real.log 2 + k * Real.log β + k * u ^ (9 / 10 : ℝ) := by
        rw [h2] at h1; linarith
      have he : (k : ℝ) * 2 + k * u ^ (9 / 10 : ℝ) = k * (2 + u ^ (9 / 10 : ℝ)) := by ring
      linarith
    have h4 : 11 * u ≤ Real.exp (3 + L) := by
      rw [Real.exp_add, Real.exp_log hu0]
      have : (11 : ℝ) ≤ Real.exp 3 := by
        have h := Real.exp_one_gt_d9
        have h' : Real.exp 3 = Real.exp 1 ^ 3 := by rw [exp_pow_nat]; norm_num
        have : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        rw [h']; norm_num at this ⊢; linarith
      nlinarith
    linarith
  have s4 : (1 + Real.log N) ^ (k * k) ≤ Real.exp ((k : ℝ) ^ 2 * (3 + L)) := by
    calc (1 + Real.log N) ^ (k * k) ≤ Real.exp (3 + L) ^ (k * k) :=
          pow_le_pow_left₀ (by linarith) hlogN _
      _ = _ := by rw [exp_pow_nat]; push_cast; ring_nf
  -- assemble
  rw [e1, e2, e3, e4]
  set E := Real.exp (k / 70)
  have hE0 : 0 < E := Real.exp_pos _
  have hq : 4 * (X : ℝ) ^ 2 * (3 * I0 / Q X) ^ 2 = 36 * I0 ^ 2 * Y X ^ 2 := by
    rw [show (X : ℝ) ^ 2 = (Q X * Y X) ^ 2 by rw [QY], div_pow, mul_pow]
    have : Q X ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have key : 4 * (X : ℝ) ^ 2 * (Real.exp (4 * L) * Real.exp (-2 * u ^ (0.28 : ℝ)) *
      (3 * I0 / Q X) ^ 2 / (Real.exp (2 * k * (A + 5) * L))⁻¹ *
        (Real.exp π * ((X : ℝ) ^ 2 / (2 * π) + 2 * N) * (Real.exp (4 * k * L) /
          (α * Y X) ^ k * (1 + Real.log N) ^ (k * k)))) =
      36 * I0 ^ 2 * Real.exp π * Y X ^ 2 *
        (Real.exp (4 * L) * Real.exp (-2 * u ^ (0.28 : ℝ)) * Real.exp (2 * k * (A + 5) * L) *
          Real.exp (4 * k * L)) *
        (((X : ℝ) ^ 2 / (2 * π) + 2 * N) / (α * Y X) ^ k) * (1 + Real.log N) ^ (k * k) := by
    have key1 : 4 * (X : ℝ) ^ 2 * (Real.exp (4 * L) * Real.exp (-2 * u ^ (0.28 : ℝ)) *
        (3 * I0 / Q X) ^ 2 / (Real.exp (2 * k * (A + 5) * L))⁻¹ *
          (Real.exp π * ((X : ℝ) ^ 2 / (2 * π) + 2 * N) * (Real.exp (4 * k * L) /
            (α * Y X) ^ k * (1 + Real.log N) ^ (k * k)))) =
        (4 * (X : ℝ) ^ 2 * (3 * I0 / Q X) ^ 2) * (Real.exp (4 * L) * Real.exp (-2 * u ^ (0.28 : ℝ)) /
          (Real.exp (2 * k * (A + 5) * L))⁻¹ *
          (Real.exp π * ((X : ℝ) ^ 2 / (2 * π) + 2 * N) * (Real.exp (4 * k * L) /
            (α * Y X) ^ k * (1 + Real.log N) ^ (k * k)))) := by ring
    rw [key1, hq]; simp only [div_inv_eq_mul]; ring
  rw [key]
  have hcomb : Real.exp (4 * L) * Real.exp (-2 * u ^ (0.28 : ℝ)) * Real.exp (2 * k * (A + 5) * L) *
      Real.exp (4 * k * L) * (5 * E) * Real.exp ((k : ℝ) ^ 2 * (3 + L)) =
      5 * Real.exp (4 * L - 2 * u ^ (0.28 : ℝ) + 2 * k * (A + 5) * L + 4 * k * L + k / 70 +
        (k : ℝ) ^ 2 * (3 + L)) := by
    have h6 : ∀ a b c d f g : ℝ, Real.exp a * Real.exp b * Real.exp c * Real.exp d *
        (5 * Real.exp f) * Real.exp g = 5 * Real.exp (a + b + c + d + f + g) := by
      intros; simp only [Real.exp_add]; ring
    simp only [E]; rw [h6]; congr 2; ring
  have hI : 0 ≤ 36 * I0 ^ 2 * Real.exp π * Y X ^ 2 := by positivity
  have hP : 0 ≤ Real.exp (4 * L) * Real.exp (-2 * u ^ (0.28 : ℝ)) * Real.exp (2 * k * (A + 5) * L) *
      Real.exp (4 * k * L) := by positivity
  calc 36 * I0 ^ 2 * Real.exp π * Y X ^ 2 *
        (Real.exp (4 * L) * Real.exp (-2 * u ^ (0.28 : ℝ)) * Real.exp (2 * k * (A + 5) * L) *
          Real.exp (4 * k * L)) *
        (((X : ℝ) ^ 2 / (2 * π) + 2 * N) / (α * Y X) ^ k) * (1 + Real.log N) ^ (k * k)
      ≤ 36 * I0 ^ 2 * Real.exp π * Y X ^ 2 *
        (Real.exp (4 * L) * Real.exp (-2 * u ^ (0.28 : ℝ)) * Real.exp (2 * k * (A + 5) * L) *
          Real.exp (4 * k * L)) * (5 * E) * Real.exp ((k : ℝ) ^ 2 * (3 + L)) := by
        gcongr
    _ = 36 * I0 ^ 2 * Real.exp π * Y X ^ 2 * (5 * Real.exp (4 * L - 2 * u ^ (0.28 : ℝ) +
          2 * k * (A + 5) * L + 4 * k * L + k / 70 + (k : ℝ) ^ 2 * (3 + L))) := by
        rw [← hcomb]; ring
    _ ≤ Y X ^ 2 * Real.exp (-A * L) / 3 := by
        set C2 := Real.log (540 * I0 ^ 2 * Real.exp π + 1)
        have hC2 : 540 * I0 ^ 2 * Real.exp π ≤ Real.exp C2 := by
          rw [Real.exp_log (by positivity)]; linarith
        have hexp : Real.exp C2 * Real.exp (4 * L - 2 * u ^ (0.28 : ℝ) +
            2 * k * (A + 5) * L + 4 * k * L + k / 70 + (k : ℝ) ^ 2 * (3 + L)) ≤
            Real.exp (-A * L) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : (4 + 2 * k * (A + 5) + 4 * k + A) * L =
              4 * L + 2 * k * (A + 5) * L + 4 * k * L + A * L := by ring
          linarith
        have hY2 : 0 ≤ Y X ^ 2 := by positivity
        have hpos := Real.exp_pos (4 * L - 2 * u ^ (0.28 : ℝ) + 2 * k * (A + 5) * L + 4 * k * L +
          k / 70 + (k : ℝ) ^ 2 * (3 + L))
        have : 36 * I0 ^ 2 * Real.exp π * 5 * 3 ≤ Real.exp C2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right this hpos.le]

end ShortKhale.Gen
