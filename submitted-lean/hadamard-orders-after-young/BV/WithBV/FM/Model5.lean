/- Source: claude-review-base, Young/FM/Model5.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Model4

/-! `FormsHyp` from `TransferHyp`: the model count of `Model4` with the sieve
depth `K = ⌊200 (c0+1) log log X⌋`, and the Euler product extended from
`R = (log X)^c0` to `Y`. -/

open Finset Filter Real

namespace Young.FM
open Young.Review Count1

/-- The sieve depth. -/
noncomputable def Kdep (c0 : ℕ) (u : ℝ) : ℕ := ⌊(200 * ((c0:ℝ) + 1)) * log u⌋₊

lemma exp_two_lt : exp 2 < 7.4 := by
  have := Real.exp_one_lt_d9
  have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [e]; nlinarith [exp_pos 1]

lemma pow_div_aux (a : ℝ) (n : ℕ) (hn : 0 < n) :
    a ^ n / ((n:ℝ) ^ n / exp n) = (a * exp 1 / n) ^ n := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_pow, mul_pow, ← exp_nat_mul, mul_one]
  field_simp

lemma factorial_ge (n : ℕ) : (n:ℝ) ^ n / exp n ≤ n.factorial := by
  have := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n
  rw [div_le_iff₀ (exp_pos _)]
  rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos)] at this
  linarith [mul_comm (exp (n:ℝ)) (n.factorial : ℝ)]

/-- The first sieve error is at most `Y^7 / u^13`. -/
theorem part1 (c0 : ℕ) {u : ℝ} (hu : exp 35 ≤ u) {Y : ℝ} (hY : 1 ≤ Y) :
    (u ^ c0) ^ 18 * (2 * (8 * Y + 1) ^ 7 * ((18 * (1 + log (u ^ c0))) ^ (Kdep c0 u + 1) /
      (Kdep c0 u + 1).factorial * exp (18 * (1 + log (u ^ c0))))) ≤ Y ^ 7 / u ^ 13 := by
  have u0 : 0 < u := (exp_pos 35).trans_le hu
  set L := log u with hL
  have L35 : 35 ≤ L := by rw [hL, ← log_exp 35]; exact log_le_log (exp_pos _) hu
  have ue : u = exp L := (exp_log u0).symm
  set B : ℝ := 200 * ((c0:ℝ) + 1)
  set K := Kdep c0 u
  have hK : B * L ≤ (K:ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have c00 : (0:ℝ) ≤ c0 := Nat.cast_nonneg _
  have lR : log (u ^ c0) = c0 * L := by rw [log_pow]
  rw [lR]
  set s0 := 18 * (1 + c0 * L)
  have s00 : 0 < s0 := by positivity
  have hs : s0 * exp 2 ≤ (K:ℝ) + 1 := by
    have e2 := exp_two_lt
    have : s0 * exp 2 ≤ s0 * 7.4 := mul_le_mul_of_nonneg_left e2.le s00.le
    have : s0 * 7.4 ≤ B * L := by simp only [s0, B]; nlinarith
    linarith
  have K1 : (0:ℝ) < (K:ℝ) + 1 := by positivity
  -- s0^(K+1)/(K+1)! ≤ exp(-(K+1))
  have fac := factorial_ge (K + 1)
  push_cast at fac
  have T1 : s0 ^ (K + 1) / ((K + 1).factorial : ℝ) ≤ exp (-(B * L)) := by
    have fpos : (0:ℝ) < ((K:ℝ) + 1) ^ (K + 1) / exp ((K:ℝ) + 1) := by positivity
    calc s0 ^ (K + 1) / ((K + 1).factorial : ℝ)
        ≤ s0 ^ (K + 1) / (((K:ℝ) + 1) ^ (K + 1) / exp ((K:ℝ) + 1)) := by
          gcongr
      _ = (s0 * exp 1 / ((K:ℝ) + 1)) ^ (K + 1) := by
          have := pow_div_aux s0 (K + 1) (by omega)
          push_cast at this
          exact this
      _ ≤ (exp (-1)) ^ (K + 1) := by
          gcongr
          rw [div_le_iff₀ K1]
          have : exp (-1) * ((K:ℝ) + 1) ≥ exp (-1) * (s0 * exp 2) :=
            mul_le_mul_of_nonneg_left hs (exp_pos _).le
          have e : exp (-1) * (s0 * exp 2) = s0 * exp 1 := by
            rw [mul_comm s0, ← mul_assoc, ← exp_add]; norm_num; ring
          linarith
      _ = exp (-((K:ℝ) + 1)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ exp (-(B * L)) := exp_le_exp.mpr (by linarith)
  have Rp : (u ^ c0) ^ 18 = exp (18 * (c0 * L)) := by
    rw [ue, ← exp_nat_mul, ← exp_nat_mul]; congr 1
  have u13 : u ^ 13 = exp (13 * L) := by rw [ue, ← exp_nat_mul]; push_cast; ring_nf
  have Y9 : (8 * Y + 1) ^ 7 ≤ 9 ^ 7 * Y ^ 7 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 7
  have c17 : (2:ℝ) * 9 ^ 7 ≤ exp 17 := by
    have := Real.add_one_le_exp (17:ℝ)
    have h : (2:ℝ) * 9 ^ 7 ≤ (exp 1) ^ 17 := by
      have : (2.7:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (2:ℝ) * 9 ^ 7 ≤ 2.7 ^ 17 := by norm_num
        _ ≤ (exp 1) ^ 17 := by gcongr
    rwa [← exp_nat_mul, show ((17:ℕ):ℝ) * 1 = 17 by norm_num] at h
  rw [Rp, u13, le_div_iff₀ (exp_pos _)]
  have Y7 : 0 < Y ^ 7 := by positivity
  calc exp (18 * (c0 * L)) * (2 * (8 * Y + 1) ^ 7 * (s0 ^ (K + 1) / ((K + 1).factorial : ℝ) *
        exp s0)) * exp (13 * L)
      ≤ exp (18 * (c0 * L)) * (2 * (9 ^ 7 * Y ^ 7) * (exp (-(B * L)) * exp s0)) *
          exp (13 * L) := by gcongr
    _ = Y ^ 7 * ((2 * 9 ^ 7) * exp (18 * (c0 * L) - B * L + s0 + 13 * L)) := by
        rw [show 18 * (c0 * L) - B * L + s0 + 13 * L =
          18 * (c0 * L) + -(B * L) + s0 + 13 * L by ring, exp_add, exp_add, exp_add]; ring
    _ ≤ Y ^ 7 * (exp 17 * exp (-17)) := by
        gcongr
        simp only [s0, B]
        nlinarith
    _ = Y ^ 7 := by rw [← exp_add]; simp

/-- The second sieve error is at most `Y^7 / u^13` once `u^(1/10) ≥ 7 D`. -/
theorem part2 (c0 : ℕ) {u : ℝ} (hu : exp 35 ≤ u)
    (hD : 7 * (18 * (c0:ℝ) + 200 * ((c0:ℝ) + 1) + 1 + (4 + 7 * c0) * (200 * ((c0:ℝ) + 1) + 1) +
      31) ≤ u ^ (1/10 : ℝ)) :
    (u ^ c0) ^ 18 * ((Kdep c0 u + 2) * (1 + 36 * (u ^ c0) ^ 7) ^ (Kdep c0 u + 1) *
      (100 * (8 * exp (u ^ (9/10 : ℝ)) + 1) ^ 6)) ≤ exp (u ^ (9/10 : ℝ)) ^ 7 / u ^ 13 := by
  have u0 : 0 < u := (exp_pos 35).trans_le hu
  set L := log u with hL
  have L35 : 35 ≤ L := by rw [hL, ← log_exp 35]; exact log_le_log (exp_pos _) hu
  have ue : u = exp L := (exp_log u0).symm
  set B : ℝ := 200 * ((c0:ℝ) + 1)
  set K := Kdep c0 u
  have c00 : (0:ℝ) ≤ c0 := Nat.cast_nonneg _
  have hK : (K:ℝ) ≤ B * L := Nat.floor_le (by positivity)
  set Y := exp (u ^ (9/10 : ℝ))
  have Y1 : 1 ≤ Y := one_le_exp (by positivity)
  have R1 : (1:ℝ) ≤ u ^ c0 := one_le_pow₀ (by linarith [add_one_le_exp (35:ℝ)])
  have Rp : u ^ c0 = exp (c0 * L) := by rw [ue, ← exp_nat_mul]
  have u13 : u ^ 13 = exp (13 * L) := by rw [ue, ← exp_nat_mul]; push_cast; ring_nf
  -- each factor as an exponential
  have f1 : ((K:ℝ) + 2) ≤ exp (B * L + 1) := by
    have := add_one_le_exp (B * L + 1); linarith
  have f2 : 1 + 36 * (u ^ c0) ^ 7 ≤ exp (4 + 7 * (c0 * L)) := by
    have e4 : (37:ℝ) ≤ exp 4 := by
      have := Real.exp_one_gt_d9
      have : (2.7:ℝ) ^ 4 ≤ exp 1 ^ 4 := by gcongr; linarith
      rw [← exp_nat_mul] at this; norm_num at this; linarith
    have R7 : 1 ≤ (u ^ c0) ^ 7 := one_le_pow₀ R1
    calc 1 + 36 * (u ^ c0) ^ 7 ≤ 37 * (u ^ c0) ^ 7 := by linarith
      _ ≤ exp 4 * exp (7 * (c0 * L)) := by
          rw [Rp, ← exp_nat_mul]; push_cast
          exact mul_le_mul_of_nonneg_right e4 (exp_pos _).le
      _ = _ := by rw [← exp_add]
  have f3 : (1 + 36 * (u ^ c0) ^ 7) ^ (K + 1) ≤ exp ((4 + 7 * (c0 * L)) * (B * L + 1)) := by
    calc (1 + 36 * (u ^ c0) ^ 7) ^ (K + 1) ≤ exp (4 + 7 * (c0 * L)) ^ (K + 1) :=
          pow_le_pow_left₀ (by positivity) f2 _
      _ = exp ((4 + 7 * (c0 * L)) * ((K:ℝ) + 1)) := by rw [← exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have f4 : 100 * (8 * Y + 1) ^ 6 ≤ exp 18 * Y ^ 6 := by
    have e18 : (100:ℝ) * 9 ^ 6 ≤ exp 18 := by
      have := Real.exp_one_gt_d9
      have : (2.7:ℝ) ^ 18 ≤ exp 1 ^ 18 := by gcongr; linarith
      rw [← exp_nat_mul] at this; norm_num at this; linarith
    have : (8 * Y + 1) ^ 6 ≤ 9 ^ 6 * Y ^ 6 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 6
    nlinarith [pow_pos (by linarith : (0:ℝ) < Y) 6]
  have f0 : (u ^ c0) ^ 18 = exp (18 * (c0 * L)) := by
    rw [Rp, ← exp_nat_mul]; push_cast; ring_nf
  -- the exponent is at most u^(9/10)
  set E := 18 * (c0 * L) + (B * L + 1) + (4 + 7 * (c0 * L)) * (B * L + 1) + 18 + 13 * L
  set D := 18 * (c0:ℝ) + B + 1 + (4 + 7 * c0) * (B + 1) + 31
  have hE : E ≤ D * L ^ 2 := by
    simp only [E, D]
    have L1 : 1 ≤ L := by linarith
    nlinarith [mul_nonneg c00 (by linarith : (0:ℝ) ≤ L), sq_nonneg L,
      mul_nonneg (mul_nonneg c00 (by positivity : (0:ℝ) ≤ B)) (sq_nonneg L)]
  have Llog : L ≤ u ^ (4/10 : ℝ) / (4/10) := log_le_rpow_div u0.le (by norm_num)
  have L2 : L ^ 2 ≤ 7 * u ^ (8/10 : ℝ) := by
    have L0 : 0 ≤ L := by linarith
    have : L ^ 2 ≤ (u ^ (4/10 : ℝ) / (4/10)) ^ 2 := pow_le_pow_left₀ L0 Llog 2
    have e : (u ^ (4/10 : ℝ) / (4/10)) ^ 2 = 6.25 * u ^ (8/10 : ℝ) := by
      rw [div_pow, ← rpow_natCast, ← rpow_mul u0.le]; norm_num; ring
    have : 0 ≤ u ^ (8/10 : ℝ) := by positivity
    linarith
  have D0 : 0 ≤ D := by simp only [D, B]; positivity
  have u9 : u ^ (9/10 : ℝ) = u ^ (8/10 : ℝ) * u ^ (1/10 : ℝ) := by
    rw [← rpow_add u0]; norm_num
  have hEu : E ≤ u ^ (9/10 : ℝ) := by
    calc E ≤ D * L ^ 2 := hE
      _ ≤ D * (7 * u ^ (8/10 : ℝ)) := mul_le_mul_of_nonneg_left L2 D0
      _ = u ^ (8/10 : ℝ) * (7 * D) := by ring
      _ ≤ u ^ (8/10 : ℝ) * u ^ (1/10 : ℝ) :=
          mul_le_mul_of_nonneg_left (by simpa [D, B] using hD) (by positivity)
      _ = _ := u9.symm
  rw [u13, le_div_iff₀ (exp_pos _), f0]
  have Y6 : 0 < Y ^ 6 := by positivity
  calc exp (18 * (c0 * L)) * (((K:ℝ) + 2) * (1 + 36 * (u ^ c0) ^ 7) ^ (K + 1) *
        (100 * (8 * Y + 1) ^ 6)) * exp (13 * L)
      ≤ exp (18 * (c0 * L)) * (exp (B * L + 1) * exp ((4 + 7 * (c0 * L)) * (B * L + 1)) *
          (exp 18 * Y ^ 6)) * exp (13 * L) := by
        gcongr
    _ = Y ^ 6 * exp E := by
        simp only [E, exp_add]; ring
    _ ≤ Y ^ 6 * Y := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hEu) Y6.le
    _ = Y ^ 7 := by ring

end Young.FM
