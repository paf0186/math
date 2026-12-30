/- Source: claude-young-review, Review/Lemma1/FinalD.lean. -/
import WithBV.Review.Lemma1.FinalC

/-!
# The von Neumann error and the main term error against `Y^7`
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

theorem gerr_piece {L : ℝ} (hL : 15 ≤ L) {P N : ℕ} (hP1 : 320 * Real.exp L ≤ P)
    (hP2 : (P : ℝ) ≤ 680 * Real.exp L) (hN : 2 * (N : ℝ) + 1 ≤ 35 * Real.exp L) {B Bt c : ℝ}
    (hB : 0 ≤ B) (hBt0 : 0 ≤ Bt) (hBt : Bt ≤ 2 * L) (hc : 0 ≤ c) :
    Gerr P N (Real.exp L) B Bt c ≤ Real.exp L ^ 7 * (B ^ 17 * (680 ^ 7 * c +
      680 ^ 7 * 4 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L ^ (1 : ℝ)))) +
      70 * 35 ^ 6 * (L ^ 1 * Real.exp (-(1 * L ^ (1 : ℝ)))))) := by
  set Y := Real.exp L with hYdef
  have hY0 : 0 < Y := Real.exp_pos L
  have hY1 : 1 ≤ Y := Real.one_le_exp (by linarith)
  have hP : 0 < (P : ℝ) := by linarith
  have G := Gerr_le P N Y B Bt c hP hB hBt0 hc hY1
  set S := (2 * √(15 * Y) * Real.log (15 * Y)) / P
  have eh : Real.exp (L / 2) * Real.exp (L / 2) = Y := by rw [← Real.exp_add]; congr 1; ring
  have h2 : 0 < Real.exp (L / 2) := Real.exp_pos _
  have sq : √(15 * Y) ≤ 4 * Real.exp (L / 2) := by
    rw [Real.sqrt_mul (by norm_num), ← Real.exp_half]
    have s0 := Real.sqrt_nonneg 15
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    have : √15 ≤ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right this h2.le
  have lg : Real.log (15 * Y) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hY0.ne', hYdef, Real.log_exp]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 by norm_num)
    linarith
  have lg0 : 0 ≤ Real.log (15 * Y) := Real.log_nonneg (by linarith)
  have S0 : 0 ≤ S := by positivity
  have hS : S ≤ L * Real.exp (-(L / 2)) := by
    rw [div_le_iff₀ hP]
    have e3 : Real.exp (-(L / 2)) * Y = Real.exp (L / 2) := by
      rw [← eh, ← mul_assoc, ← Real.exp_add]; simp
    calc 2 * √(15 * Y) * Real.log (15 * Y) ≤ 2 * (4 * Real.exp (L / 2)) * (2 * L) := by
          gcongr
      _ = 16 * L * Real.exp (L / 2) := by ring
      _ ≤ 320 * L * Real.exp (L / 2) := by
          have : 0 ≤ L * Real.exp (L / 2) := by positivity
          nlinarith
      _ = L * Real.exp (-(L / 2)) * (320 * Y) := by rw [← e3]; ring
      _ ≤ L * Real.exp (-(L / 2)) * P := by gcongr
  set r : ℝ := 1 / 2 ^ 17
  have hr0 : 0 ≤ r := by positivity
  have hSr : S ^ r ≤ L * Real.exp (-(1 / 2 ^ 18 * L)) := by
    calc S ^ r ≤ (L * Real.exp (-(L / 2))) ^ r := Real.rpow_le_rpow S0 hS hr0
      _ = L ^ r * Real.exp (-(L / 2) * r) := by
          rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]
      _ ≤ L * Real.exp (-(1 / 2 ^ 18 * L)) := by
          have : L ^ r ≤ L := by
            calc L ^ r ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp [r]; norm_num)
              _ = L := Real.rpow_one L
          have e4 : -(L / 2) * r = -(1 / 2 ^ 18 * L) := by simp only [r]; ring
          rw [e4]
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have hY6 : Y ^ 6 = Y ^ 7 * Real.exp (-(1 * L)) := by
    have : Y * Real.exp (-(1 * L)) = 1 := by rw [hYdef, ← Real.exp_add]; simp
    calc Y ^ 6 = Y ^ 6 * (Y * Real.exp (-(1 * L))) := by rw [this, mul_one]
      _ = Y ^ 7 * Real.exp (-(1 * L)) := by ring
  rw [Real.rpow_one, pow_one]
  refine G.trans ?_
  have p7 : (P : ℝ) ^ 7 ≤ 680 ^ 7 * Y ^ 7 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hP.le hP2 7
  have n6 : (2 * (N : ℝ) + 1) ^ 6 ≤ 35 ^ 6 * Y ^ 6 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hN 6
  have hB17 : 0 ≤ B ^ 17 := by positivity
  have t1 : 2 * Bt * S ^ r ≤ 4 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L))) := by
    have := Real.rpow_nonneg S0 r
    calc 2 * Bt * S ^ r ≤ 2 * (2 * L) * (L * Real.exp (-(1 / 2 ^ 18 * L))) := by gcongr
      _ = 4 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L))) := by ring
  have hE : 0 ≤ Real.exp (-(1 * L)) := (Real.exp_pos _).le
  calc (P : ℝ) ^ 7 * B ^ 17 * (c + 2 * Bt * S ^ r) + (2 * N + 1) ^ 6 * (B ^ 17 * Bt)
      ≤ (680 ^ 7 * Y ^ 7) * B ^ 17 * (c + 4 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L)))) +
          (35 ^ 6 * Y ^ 6) * (B ^ 17 * (2 * L)) := by
        have : 0 ≤ 2 * Bt * S ^ r := by have := Real.rpow_nonneg S0 r; positivity
        gcongr
    _ = Y ^ 7 * (B ^ 17 * (680 ^ 7 * c + 680 ^ 7 * 4 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L))) +
          2 * 35 ^ 6 * (L * Real.exp (-(1 * L))))) := by rw [hY6]; ring
    _ ≤ Y ^ 7 * (B ^ 17 * (680 ^ 7 * c + 680 ^ 7 * 4 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L))) +
          70 * 35 ^ 6 * (L * Real.exp (-(1 * L))))) := by
        have : 0 ≤ L * Real.exp (-(1 * L)) := by positivity
        gcongr
        norm_num

theorem primesIn_sub (R : ℕ) : primesIn 3 R ⊆ EP.primesTo R := by
  intro p hp
  simp only [primesIn, EP.primesTo, mem_filter, mem_Icc, mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

theorem euler_le {L : ℝ} (hL : 1 ≤ L) {R : ℕ} (hR3 : 3 ≤ R) (hR : (R : ℝ) ≤ L) :
    ∏ p ∈ primesIn 3 R, (1 - 1 / (p : ℝ))⁻¹ ≤ 8 * Real.exp 1 * L ^ 3 := by
  have f1 : ∀ p ∈ EP.primesTo R, 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have h0 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact this
    have h1 : 1 - 1 / (p : ℝ) ≤ 1 := by have : 0 ≤ 1 / (p : ℝ) := by positivity
                                        linarith
    exact one_le_inv₀ h0 |>.mpr h1
  calc ∏ p ∈ primesIn 3 R, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ EP.primesTo R, (1 - 1 / (p : ℝ))⁻¹ :=
        prod_le_prod_of_subset_of_one_le₀ (primesIn_sub R)
          (fun p hp => zero_le_one.trans (f1 p (primesIn_sub R hp))) (fun p hp _ => f1 p hp)
    _ ≤ Real.exp 1 * (1 + Real.log R) ^ 3 := EP.euler_prod_le hR3
    _ ≤ Real.exp 1 * (2 * L) ^ 3 := by
        have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
        have := log_le_self' hR1
        have : 0 ≤ Real.log R := Real.log_nonneg hR1
        gcongr; linarith
    _ = 8 * Real.exp 1 * L ^ 3 := by ring

theorem primes_prod_le {L : ℝ} {R : ℕ} (hR : (R : ℝ) ≤ L / 100) :
    ∏ p ∈ primesIn 3 R, (p : ℝ) ≤ Real.exp (L / 50) := by
  have h1 : ∏ p ∈ primesIn 3 R, p ≤ primorial R := by
    unfold primorial
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp; simp only [primesIn, mem_filter, mem_Icc, mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
    · intro p hp _; exact (mem_filter.mp hp).2.one_lt.le
  have h2 := primorial_le_four_pow R
  have e4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  calc ∏ p ∈ primesIn 3 R, (p : ℝ) = ((∏ p ∈ primesIn 3 R, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((4 ^ R : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    _ = (4 : ℝ) ^ R := by push_cast; rfl
    _ ≤ Real.exp 2 ^ R := pow_le_pow_left₀ (by norm_num) e4 R
    _ = Real.exp (R * 2) := (Real.exp_natCast_mul R 2).symm
    _ ≤ Real.exp (L / 50) := Real.exp_le_exp.mpr (by linarith)

theorem merr_piece {L : ℝ} (hL : 15 ≤ L) {Δ N R : ℕ} (hR3 : 3 ≤ R) (hR : (R : ℝ) ≤ L / 100)
    (hΔ1 : 1 ≤ Δ) (hΔ : (Δ : ℝ) ≤ L) (hN : 2 * (N : ℝ) + 1 ≤ 35 * Real.exp L) :
    Merr Δ N R ≤ Real.exp L ^ 7 * (2 ^ 18 * (8 * Real.exp 1) ^ 18 * 35 ^ 6 * 1480 *
      (L ^ 55 * Real.exp (-(1 / 2 * L ^ (1 : ℝ))))) := by
  set Y := Real.exp L with hYdef
  have hL1 : (1 : ℝ) ≤ L := by linarith
  set E := ∏ p ∈ primesIn 3 R, (1 - 1 / (p : ℝ))⁻¹
  have E0 : 0 ≤ E := prod_nonneg fun p hp => by
    have : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have h0 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact this
    exact (inv_pos.mpr h0).le
  have hE := euler_le hL1 hR3 (by linarith)
  set Q := ∏ p ∈ primesIn 3 R, (p : ℝ)
  have hQ := primes_prod_le hR
  have Q1 : 1 ≤ Q := by
    calc (1 : ℝ) = ∏ _p ∈ primesIn 3 R, (1 : ℝ) := by simp
      _ ≤ Q := prod_le_prod₀ (fun _ _ => zero_le_one)
          fun p hp => by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
  have hD : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have n6 : (2 * (N : ℝ) + 1) ^ 6 ≤ 35 ^ 6 * Y ^ 6 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hN 6
  have br : 4 + 18 * (2 * (2 * (10 * (2 * (Δ : ℝ) * Q)) + 1)) ≤ 1480 * (L * Real.exp (L / 50)) := by
    have : (Δ : ℝ) * Q ≤ L * Real.exp (L / 50) := mul_le_mul hΔ hQ (by linarith) (by linarith)
    have : 1 ≤ (Δ : ℝ) * Q := by nlinarith
    nlinarith
  have hY : Y ^ 6 * Real.exp (L / 50) ≤ Y ^ 7 * Real.exp (-(1 / 2 * L)) := by
    have : Y * Real.exp (-(1 / 2 * L)) = Real.exp (L / 50) * Real.exp (L / 2 - L / 50) := by
      rw [hYdef, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : 1 ≤ Real.exp (L / 2 - L / 50) := Real.one_le_exp (by linarith)
    calc Y ^ 6 * Real.exp (L / 50) ≤ Y ^ 6 * (Real.exp (L / 50) * Real.exp (L / 2 - L / 50)) := by
          have : 0 ≤ Y ^ 6 * Real.exp (L / 50) := by positivity
          nlinarith
      _ = Y ^ 7 * Real.exp (-(1 / 2 * L)) := by rw [← this]; ring
  unfold Merr
  rw [Real.rpow_one]
  have eQ : (∏ p ∈ primesIn 3 R, (p : ℝ)) = Q := rfl
  push_cast
  rw [prod_pow, eQ]
  have E18 : E ^ 18 ≤ (8 * Real.exp 1) ^ 18 * L ^ 54 := by
    calc E ^ 18 ≤ (8 * Real.exp 1 * L ^ 3) ^ 18 := pow_le_pow_left₀ E0 hE 18
      _ = (8 * Real.exp 1) ^ 18 * L ^ 54 := by ring
  calc 2 ^ 18 * E ^ 18 * ((2 * (N : ℝ) + 1) ^ 6 * (4 + 18 * (2 * (2 * (10 * (2 * (Δ : ℝ) * Q)) + 1))))
      ≤ 2 ^ 18 * ((8 * Real.exp 1) ^ 18 * L ^ 54) * ((35 ^ 6 * Y ^ 6) * (1480 * (L * Real.exp (L / 50)))) := by
        gcongr
    _ = 2 ^ 18 * (8 * Real.exp 1) ^ 18 * 35 ^ 6 * 1480 * L ^ 55 * (Y ^ 6 * Real.exp (L / 50)) := by ring
    _ ≤ 2 ^ 18 * (8 * Real.exp 1) ^ 18 * 35 ^ 6 * 1480 * L ^ 55 * (Y ^ 7 * Real.exp (-(1 / 2 * L))) := by
        gcongr
    _ = Y ^ 7 * (2 ^ 18 * (8 * Real.exp 1) ^ 18 * 35 ^ 6 * 1480 * (L ^ 55 * Real.exp (-(1 / 2 * L)))) := by
        ring

end Review.Lemma1
