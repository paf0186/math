/- Source: claude-young-review, Review/Almost/Harmonic.lean. -/
import WithBV.Review.Almost.AuxBlock
import WithBV.Review.Almost.Defs

/-!
# Harmonic sums over a residue class (almost.tex Section 5)

`sum_{7Y <= L <= 7.1Y, L = L0 mod d} lambda(2L-1)/L >= 0.007/phi(d)` for large
`Y`, `2d <= log(14Y)` and `2L0 - 1` prime to `2d`: the primes `p = 2L - 1` in
`(14Y, 14.2Y - 1]` in one reduced class modulo `2d` have
`theta`-mass `>= 0.1 Y/phi(2d)` by Siegel-Walfisz and the prime number theorem.
-/

open Finset Real Filter Chebyshev

namespace Review.Almost

open Classical in
/-- `theta(y; N, a)`. -/
noncomputable def thetaC (y N : ℕ) (a : ZMod N) : ℝ :=
  ∑ p ∈ (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ ((p : ZMod N) = a)), log (p : ℝ)

theorem psiAP_le_C (y N : ℕ) (a : ZMod N) :
    Review.Published.psiAP y N a ≤ thetaC y N a + (ψ y - θ y) := by
  classical
  have hψθ : ψ y - θ y = ∑ n ∈ Icc 1 y, if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
    rw [← psiN_eq]
    unfold Review.Published.psiN theta
    rw [Nat.floor_natCast, ← Icc_one_eq_Ioc, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; ring
    · ring
  unfold Review.Published.psiAP thetaC
  rw [hψθ, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have v0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  by_cases hm : a = (n : ZMod N)
  · by_cases hp : n.Prime
    · simp [hm, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hm, hp]
  · by_cases hp : n.Prime
    · simp [hm, hp, Ne.symm hm]
    · simp [hm, hp, Ne.symm hm, v0]

theorem thetaC_le (y N : ℕ) (a : ZMod N) : thetaC y N a ≤ Review.Published.psiAP y N a := by
  classical
  unfold Review.Published.psiAP thetaC
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  have v0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  by_cases hm : a = (n : ZMod N)
  · by_cases hp : n.Prime
    · simp [hm, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hm, hp, v0]
  · by_cases hp : n.Prime
    · simp [hm, hp, Ne.symm hm]
    · simp [hm, hp, Ne.symm hm]

/-- `psi - theta` is monotone. -/
theorem psi_sub_theta_mono {a b : ℕ} (h : a ≤ b) : ψ a - θ a ≤ ψ b - θ b := by
  classical
  have e : ∀ y : ℕ, ψ y - θ y = ∑ n ∈ Icc 1 y, if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
    intro y
    rw [← psiN_eq]
    unfold Review.Published.psiN theta
    rw [Nat.floor_natCast, ← Icc_one_eq_Ioc, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; ring
    · ring
  rw [e, e]
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
  intro n _ _; split_ifs
  · rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

set_option maxHeartbeats 1000000 in
/-- The class theta mass on `(u1, u2]`, given the size conditions. -/
theorem class_theta_lower {c C E : ℝ} (hc : 0 < c) (hC : 0 < C) (hE : 0 ≤ E)
    (hsw : ∀ {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) {x : ℕ}, 2 ≤ x → (N : ℝ) ≤ log x ^ (1 : ℝ) →
      |Review.Published.psiAP x N a - Review.Published.psiN x / N.totient| ≤
        C * (x * exp (-(c * sqrt (log x)))) + log N * log x / log 2)
    (hpnt : ∀ t ≥ (2 : ℝ), |θ t - t| ≤ E * t / log t ^ 1)
    (Y : ℝ) (hY : 600 ≤ Y)
    (s1 : 2 * (C * (15 * Y * exp (-(c * sqrt (log (14 * Y))))) +
        log (log (14 * Y)) * log (15 * Y) / log 2) + 2 * sqrt (15 * Y) * log (15 * Y) ≤
        0.09 * Y / log (14 * Y))
    (s2 : 30 * E * Y / log (14 * Y) ≤ 0.005 * Y)
    (N : ℕ) (hN : 2 ≤ N) (hNl : (N : ℝ) ≤ log (14 * Y)) (a : (ZMod N)ˣ) :
    0.1 * Y / N.totient ≤ thetaC (⌊14.2 * Y⌋₊ - 1) N a - thetaC ⌈14 * Y⌉₊ N a := by
  haveI : NeZero N := ⟨by omega⟩
  set u1 := ⌈14 * Y⌉₊
  set u2 := ⌊14.2 * Y⌋₊ - 1
  have Yp : 0 < Y := by linarith
  have u1lo : 14 * Y ≤ u1 := Nat.le_ceil _
  have u1hi : (u1 : ℝ) < 14 * Y + 1 := Nat.ceil_lt_add_one (by positivity)
  have fl := Nat.floor_le (show 0 ≤ 14.2 * Y by positivity)
  have fl2 := Nat.lt_floor_add_one (14.2 * Y)
  have flpos : 1 ≤ ⌊14.2 * Y⌋₊ := by
    have : (1 : ℝ) < ⌊14.2 * Y⌋₊ + 1 := by linarith
    have : (0 : ℝ) < ⌊14.2 * Y⌋₊ := by linarith
    exact_mod_cast this
  have u2R : (u2 : ℝ) = ⌊14.2 * Y⌋₊ - 1 := by simp only [u2]; rw [Nat.cast_sub flpos]; simp
  have u2hi : (u2 : ℝ) ≤ 14.2 * Y - 1 := by linarith
  have u2lo : 14.2 * Y - 2 ≤ (u2 : ℝ) := by linarith
  have u12 : u1 ≤ u2 := by
    have : (u1 : ℝ) ≤ u2 := by linarith
    exact_mod_cast this
  have l14 : 0 < log (14 * Y) := log_pos (by linarith)
  have tot : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have totN : (N.totient : ℝ) ≤ N := by exact_mod_cast Nat.totient_le N
  -- PNT on the interval
  have pt : 0.19 * Y ≤ θ u2 - θ u1 := by
    have h2 := hpnt u2 (by linarith)
    have h1 := hpnt u1 (by linarith)
    have lu2 : log (14 * Y) ≤ log (u2 : ℝ) := log_le_log (by positivity) (by linarith)
    have lu1 : log (14 * Y) ≤ log (u1 : ℝ) := log_le_log (by positivity) u1lo
    have e2 : E * u2 / log u2 ^ 1 ≤ E * (15 * Y) / log (14 * Y) := by
      rw [pow_one]
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hE) l14 lu2
    have e1 : E * u1 / log u1 ^ 1 ≤ E * (15 * Y) / log (14 * Y) := by
      rw [pow_one]
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hE) l14 lu1
    have := (abs_le.mp h2).1
    have := (abs_le.mp h1).2
    have : E * (15 * Y) / log (14 * Y) + E * (15 * Y) / log (14 * Y) = 30 * E * Y / log (14 * Y) := by
      ring
    linarith
  have pp : θ u2 - θ u1 ≤ ψ u2 - ψ u1 := by
    have := psi_sub_theta_mono u12; linarith
  -- Siegel-Walfisz at both ends
  have lN1 : (N : ℝ) ≤ log (u1 : ℝ) ^ (1 : ℝ) := by
    rw [rpow_one]; exact hNl.trans (log_le_log (by positivity) u1lo)
  have lN2 : (N : ℝ) ≤ log (u2 : ℝ) ^ (1 : ℝ) := by
    rw [rpow_one]; exact hNl.trans (log_le_log (by positivity) (by linarith))
  have sw1 := hsw a (x := u1) (by
    have : (2 : ℝ) ≤ u1 := by linarith
    exact_mod_cast this) lN1
  have sw2 := hsw a (x := u2) (by
    have : (2 : ℝ) ≤ u2 := by linarith
    exact_mod_cast this) lN2
  rw [psiN_eq] at sw1 sw2
  -- bound the errors
  have Nlog : log (N : ℝ) ≤ log (log (14 * Y)) := log_le_log (by positivity) hNl
  have err : ∀ u : ℕ, 14 * Y ≤ u → (u : ℝ) ≤ 15 * Y →
      C * (u * exp (-(c * sqrt (log u)))) + log N * log u / log 2 ≤
        C * (15 * Y * exp (-(c * sqrt (log (14 * Y))))) + log (log (14 * Y)) * log (15 * Y) / log 2 := by
    intro u h1 h2
    have lu : log (14 * Y) ≤ log (u : ℝ) := log_le_log (by positivity) h1
    have lu' : log (u : ℝ) ≤ log (15 * Y) := log_le_log (by linarith) h2
    have ex : exp (-(c * sqrt (log u))) ≤ exp (-(c * sqrt (log (14 * Y)))) := by
      apply exp_le_exp.mpr
      have := sqrt_le_sqrt lu
      nlinarith
    have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have lN0 : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have lu0 : 0 ≤ log (u : ℝ) := le_trans l14.le lu
    have ll0 : 0 ≤ log (log (14 * Y)) := by
      apply log_nonneg
      rw [le_log_iff_exp_le (by linarith)]
      have := exp_one_lt_d9; linarith
    gcongr
  have e1 := err u1 u1lo (by linarith)
  have e2 := err u2 (by linarith) (by linarith)
  have pst := psi_sub_theta_le (x := (u2 : ℝ)) (by linarith)
  have sq : 2 * sqrt (u2 : ℝ) * log u2 ≤ 2 * sqrt (15 * Y) * log (15 * Y) := by
    have : sqrt (u2 : ℝ) ≤ sqrt (15 * Y) := sqrt_le_sqrt (by linarith)
    have : log (u2 : ℝ) ≤ log (15 * Y) := log_le_log (by linarith) (by linarith)
    have : 0 ≤ log (u2 : ℝ) := log_nonneg (by linarith)
    gcongr
  have a1 := psiAP_le_C u2 N a
  have a2 := thetaC_le u1 N a
  have small : 0.09 * Y / log (14 * Y) ≤ 0.09 * Y / N.totient :=
    div_le_div_of_nonneg_left (by positivity) tot (totN.trans hNl)
  have main : 0.19 * Y / N.totient ≤ (ψ u2 - ψ u1) / N.totient :=
    div_le_div_of_nonneg_right (by linarith) tot.le
  have ab2 := (abs_le.mp sw2).1
  have ab1 := (abs_le.mp sw1).2
  have : (ψ u2 - ψ u1) / N.totient = ψ u2 / N.totient - ψ u1 / N.totient := by ring
  have : 0.19 * Y / N.totient - 0.09 * Y / N.totient = 0.1 * Y / N.totient := by ring
  linarith

/-- The size conditions of `class_theta_lower`, for large `Y`. -/
theorem ev_harm (c C E : ℝ) (hc : 0 < c) (hC : 0 < C) (hE : 0 ≤ E) : ∃ Y0 : ℝ, ∀ Y ≥ Y0,
    600 ≤ Y ∧
    2 * (C * (15 * Y * exp (-(c * sqrt (log (14 * Y))))) +
        log (log (14 * Y)) * log (15 * Y) / log 2) + 2 * sqrt (15 * Y) * log (15 * Y) ≤
        0.09 * Y / log (14 * Y) ∧
    30 * E * Y / log (14 * Y) ≤ 0.005 * Y := by
  set L0 : ℝ := max (max 67200 (6000 * E)) (24000 * C / c ^ 4)
  refine ⟨max 600 (exp L0), fun Y hY => ?_⟩
  have Y600 : 600 ≤ Y := le_trans (le_max_left _ _) hY
  have YL : exp L0 ≤ Y := le_trans (le_max_right _ _) hY
  have Yp : 0 < Y := by linarith
  set l := log (14 * Y)
  have hl : L0 ≤ l := by
    have : log (exp L0) ≤ log (14 * Y) := log_le_log (exp_pos _) (by linarith)
    rw [log_exp] at this; exact this
  have l1 : 67200 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl
  have lE : 6000 * E ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have lC : 24000 * C / c ^ 4 ≤ l := le_trans (le_max_right _ _) hl
  have l0 : 0 < l := by linarith
  have hY14 : 14 * Y = exp l := (exp_log (by positivity)).symm
  have l15 : log (15 * Y) ≤ 2 * l := by
    have : log (15 * Y) ≤ log (14 * Y * 2) := log_le_log (by positivity) (by linarith)
    rw [log_mul (x := 14 * Y) (y := 2) (ne_of_gt (by linarith)) (by norm_num)] at this
    have : log (2 : ℝ) ≤ 1 := by have := log_two_lt_d9; linarith
    linarith
  have l150 : 0 ≤ log (15 * Y) := log_nonneg (by linarith)
  have ll : log l ≤ l := (log_le_sub_one_of_pos l0).trans (by linarith)
  have ll0 : 0 ≤ log l := log_nonneg (by linarith)
  have lt2 := log_two_gt_d9
  refine ⟨Y600, ?_, ?_⟩
  · -- three terms, each at most 0.03 Y/l
    have T1 : 2 * (C * (15 * Y * exp (-(c * sqrt l)))) ≤ 0.03 * Y / l := by
      have c4 : 0 < c ^ 4 := by positivity
      have e4 := pow_div_factorial_le_exp (c * sqrt l) (by positivity) 4
      have f : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      have s4 : (c * sqrt l) ^ 4 = c ^ 4 * l ^ 2 := by
        rw [mul_pow, show sqrt l ^ 4 = (sqrt l ^ 2) ^ 2 by ring, sq_sqrt l0.le]
      rw [f, s4] at e4
      have hb : 24000 * C ≤ c ^ 4 * l := by rw [div_le_iff₀ c4] at lC; linarith
      have key : 1000 * C * l ≤ exp (c * sqrt l) := by
        have : 1000 * C * l ≤ c ^ 4 * l ^ 2 / 24 := by
          rw [le_div_iff₀ (by norm_num)]
          have := mul_le_mul_of_nonneg_right hb l0.le
          nlinarith
        linarith
      have ep := exp_pos (c * sqrt l)
      rw [exp_neg, le_div_iff₀ l0]
      calc 2 * (C * (15 * Y * (exp (c * sqrt l))⁻¹)) * l = 0.03 * Y * (1000 * C * l) / exp (c * sqrt l) := by
            field_simp; ring
        _ ≤ 0.03 * Y * exp (c * sqrt l) / exp (c * sqrt l) := by gcongr
        _ = 0.03 * Y := by field_simp
    have T2 : 2 * (log l * log (15 * Y) / log 2) ≤ 0.03 * Y / l := by
      have a : 2 * (log l * log (15 * Y) / log 2) ≤ 6 * l ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        have := mul_le_mul ll l15 l150 l0.le
        nlinarith
      have b : 6 * l ^ 2 ≤ 0.03 * Y / l := by
        rw [le_div_iff₀ l0]
        have e := pow_div_factorial_le_exp l l0.le 4
        norm_num [Nat.factorial] at e
        have : 2800 * l ^ 3 ≤ l ^ 4 / 24 := by
          rw [le_div_iff₀ (by norm_num), show l ^ 4 = l * l ^ 3 by ring]
          have : 0 ≤ l ^ 3 := by positivity
          nlinarith
        nlinarith
      linarith
    have T3 : 2 * sqrt (15 * Y) * log (15 * Y) ≤ 0.03 * Y / l := by
      have sY : sqrt (15 * Y) ≤ 2 * exp (l / 2) := by
        rw [sqrt_le_left (by positivity)]
        have : exp (l / 2) ^ 2 = 14 * Y := by rw [← exp_nat_mul, hY14]; ring_nf
        nlinarith
      have e5 := pow_div_factorial_le_exp (l / 2) (by positivity) 5
      norm_num [Nat.factorial] at e5
      have big : 4000 * l ^ 2 ≤ exp (l / 2) := by
        have : 4000 * l ^ 2 ≤ (l / 2) ^ 5 / 120 := by
          rw [le_div_iff₀ (by norm_num), div_pow, show l ^ 5 = l ^ 3 * l ^ 2 by ring]
          have : (67200 : ℝ) ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by norm_num) l1 3
          have : 0 ≤ l ^ 2 := by positivity
          nlinarith
        linarith
      have eY : exp (l / 2) * exp (l / 2) = 14 * Y := by rw [← exp_add, hY14]; ring_nf
      have ex0 := exp_pos (l / 2)
      rw [le_div_iff₀ l0]
      calc 2 * sqrt (15 * Y) * log (15 * Y) * l ≤ 2 * (2 * exp (l / 2)) * (2 * l) * l := by
            gcongr
        _ = 8 * l ^ 2 * exp (l / 2) := by ring
        _ ≤ (8 / 4000) * exp (l / 2) * exp (l / 2) := by
            have := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 8 / 4000 * exp (l / 2) by positivity)
            nlinarith
        _ ≤ 0.03 * Y := by rw [mul_assoc, eY]; linarith
    have : log (log (14 * Y)) = log l := rfl
    rw [this]
    have e : 0.09 * Y / l = 0.03 * Y / l + 0.03 * Y / l + 0.03 * Y / l := by ring
    linarith
  · rw [div_le_iff₀ l0]
    nlinarith

open Classical in
/-- `L` in `[7Y, 7.1Y]`. -/
noncomputable def Lwin (Y : ℝ) : Finset ℕ := (range (⌊7.1 * Y⌋₊ + 1)).filter fun L => 7 * Y ≤ L

theorem totient_two_mul_le (d : ℕ) : (2 * d).totient ≤ 2 * d.totient := by
  rcases Nat.even_or_odd d with he | ho
  · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.mp he)]
  · rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two]; omega

open Classical in
theorem thetaC_diff (u1 u2 N : ℕ) (a : ZMod N) (h : u1 ≤ u2) :
    thetaC u2 N a - thetaC u1 N a =
      ∑ p ∈ (Ioc u1 u2).filter (fun p : ℕ => p.Prime ∧ ((p : ZMod N) = a)), log (p : ℝ) := by
  unfold thetaC
  rw [sub_eq_iff_eq_add', ← sum_union]
  · congr 1; ext p; simp only [mem_filter, mem_Icc, mem_Ioc, mem_union]; constructor
    · rintro ⟨⟨a1, b1⟩, c1⟩
      by_cases hp : p ≤ u1
      · exact Or.inl ⟨⟨a1, hp⟩, c1⟩
      · exact Or.inr ⟨⟨by omega, b1⟩, c1⟩
    · rintro (⟨⟨a1, b1⟩, c1⟩ | ⟨⟨a1, b1⟩, c1⟩)
      · exact ⟨⟨a1, by omega⟩, c1⟩
      · exact ⟨⟨by omega, b1⟩, c1⟩
  · rw [disjoint_left]; intro p h1 h2
    simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega

open Classical in
/-- The harmonic sum over a residue class of `L`, from the class theta mass. -/
theorem harmonic_of_theta (Y : ℝ) (hY : 600 ≤ Y) (d L0 : ℕ) (hd : 1 ≤ d) (hL0 : 1 ≤ L0)
    (hc : Nat.Coprime (2 * L0 - 1) (2 * d))
    (mass : 0.1 * Y / (2 * d).totient ≤
      thetaC (⌊14.2 * Y⌋₊ - 1) (2 * d) (((2 * L0 - 1 : ℕ) : ZMod (2 * d))) -
        thetaC ⌈14 * Y⌉₊ (2 * d) (((2 * L0 - 1 : ℕ) : ZMod (2 * d)))) :
    0.007 / d.totient ≤ ∑ L ∈ (Lwin Y).filter (fun L => L % d = L0 % d), lam (2 * L - 1) / L := by
  set u1 := ⌈14 * Y⌉₊
  set u2 := ⌊14.2 * Y⌋₊ - 1
  set a : ZMod (2 * d) := ((2 * L0 - 1 : ℕ) : ZMod (2 * d))
  have Yp : 0 < Y := by linarith
  have u1lo : 14 * Y ≤ u1 := Nat.le_ceil _
  have fl := Nat.floor_le (show 0 ≤ 14.2 * Y by positivity)
  have u2hi : (u2 : ℝ) ≤ 14.2 * Y - 1 := by
    simp only [u2]
    have : 1 ≤ ⌊14.2 * Y⌋₊ := Nat.le_floor (by norm_num; linarith)
    rw [Nat.cast_sub this]; push_cast; linarith
  set P := (Ioc u1 u2).filter (fun p : ℕ => p.Prime ∧ ((p : ZMod (2 * d)) = a))
  have u12 : u1 ≤ u2 ∨ u2 < u1 := le_or_gt u1 u2
  -- the injection p -> (p + 1)/2
  have podd : ∀ p ∈ P, p % 2 = 1 := by
    intro p hp
    obtain ⟨hI, pp, -⟩ := mem_filter.mp hp
    have : (14 * Y : ℝ) < p := lt_of_le_of_lt u1lo (by exact_mod_cast (mem_Ioc.mp hI).1)
    have : 2 < p := by
      have : (2 : ℝ) < p := by linarith
      exact_mod_cast this
    exact Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have maps : ∀ p ∈ P, (p + 1) / 2 ∈ (Lwin Y).filter (fun L => L % d = L0 % d) := by
    intro p hp
    obtain ⟨hI, pp, hpa⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
    have po := podd p hp
    have e2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have pR1 : (u1 : ℝ) < p := by exact_mod_cast h1
    have pR2 : (p : ℝ) ≤ u2 := by exact_mod_cast h2
    have LR : (((p + 1) / 2 : ℕ) : ℝ) * 2 = p + 1 := by
      have : (((p + 1) / 2 : ℕ) : ℝ) * 2 = ((2 * ((p + 1) / 2) : ℕ) : ℝ) := by push_cast; ring
      rw [this, e2]; push_cast; ring
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
    · have : (((p + 1) / 2 : ℕ) : ℝ) ≤ 7.1 * Y := by linarith
      exact Nat.lt_succ_of_le (Nat.le_floor this)
    · linarith
    · -- (2L - 1 : ZMod 2d) = 2 L0 - 1 gives L = L0 mod d
      have hm : p ≡ 2 * L0 - 1 [MOD 2 * d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hpa
      have hm2 : 2 * ((p + 1) / 2) ≡ 2 * L0 [MOD 2 * d] := by
        rw [e2]
        have := Nat.ModEq.add_right 1 hm
        rwa [Nat.sub_add_cancel (by omega)] at this
      exact Nat.ModEq.mul_left_cancel' (by norm_num) hm2
  have inj : Set.InjOn (fun p => (p + 1) / 2) P := by
    intro a ha b hb e
    have := podd a ha; have := podd b hb
    simp only at e; omega
  have sub := image_subset_iff.mpr maps
  have nonneg : ∀ L ∈ (Lwin Y).filter (fun L => L % d = L0 % d), 0 ≤ lam (2 * L - 1) / L :=
    fun L _ => div_nonneg (lam_nonneg _) (Nat.cast_nonneg _)
  have lowerP : ∑ p ∈ P, log (p : ℝ) / (7.1 * Y) ≤
      ∑ L ∈ (Lwin Y).filter (fun L => L % d = L0 % d), lam (2 * L - 1) / L := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun L h _ => nonneg L h)
    rw [sum_image inj]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hI, pp, -⟩ := mem_filter.mp hp
    have po := podd p hp
    have e2 : 2 * ((p + 1) / 2) - 1 = p := by omega
    rw [e2]
    unfold lam; rw [if_pos pp]
    have L7 : (((p + 1) / 2 : ℕ) : ℝ) ≤ 7.1 * Y := by
      have pR2 : (p : ℝ) ≤ u2 := by exact_mod_cast (mem_Ioc.mp hI).2
      have : (((p + 1) / 2 : ℕ) : ℝ) * 2 ≤ p + 1 := by
        have : ((((p + 1) / 2) * 2 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (p + 1) 2
        push_cast at this; linarith
      linarith
    have Lp : (0 : ℝ) < (((p + 1) / 2 : ℕ) : ℝ) := by
      have : 1 ≤ (p + 1) / 2 := by have := pp.two_le; omega
      exact_mod_cast this
    exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast pp.one_lt.le)) Lp L7
  rcases u12 with u12 | u21
  · rw [thetaC_diff u1 u2 _ a u12] at mass
    have : ∑ p ∈ P, log (p : ℝ) / (7.1 * Y) = (∑ p ∈ P, log (p : ℝ)) / (7.1 * Y) := by
      rw [sum_div]
    rw [this] at lowerP
    have tp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have t2 : ((2 * d).totient : ℝ) ≤ 2 * d.totient := by exact_mod_cast totient_two_mul_le d
    have t2p : (0 : ℝ) < (2 * d).totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    calc 0.007 / (d.totient : ℝ) ≤ 0.1 / (7.1 * (2 * d.totient)) := by
          rw [div_le_div_iff₀ tp (by positivity)]; nlinarith
      _ ≤ 0.1 / (7.1 * (2 * d).totient) := by gcongr
      _ = (0.1 * Y / (2 * d).totient) / (7.1 * Y) := by field_simp
      _ ≤ (∑ p ∈ P, log (p : ℝ)) / (7.1 * Y) := by gcongr
      _ ≤ _ := lowerP
  · exfalso
    have : (u2 : ℝ) < u1 := by exact_mod_cast u21
    have u1hi : (u1 : ℝ) < 14 * Y + 1 := Nat.ceil_lt_add_one (by positivity)
    have fl2 := Nat.lt_floor_add_one (14.2 * Y)
    have u2lo : 14.2 * Y - 2 ≤ (u2 : ℝ) := by
      simp only [u2]
      have h1 : 1 ≤ ⌊14.2 * Y⌋₊ := Nat.le_floor (by norm_num; linarith)
      rw [Nat.cast_sub h1]; push_cast; linarith
    linarith

/-- Harmonic sums over a residue class of `L`, from Siegel-Walfisz and the PNT. -/
theorem harmonic_class (sw : Review.Published.SiegelWalfiszAP) (pnt : Review.Published.ThetaPNT) :
    ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ d L0 : ℕ, 1 ≤ d → 1 ≤ L0 → ((2 * d : ℕ) : ℝ) ≤ log (14 * Y) →
      Nat.Coprime (2 * L0 - 1) (2 * d) →
      0.007 / d.totient ≤ ∑ L ∈ (Lwin Y).filter (fun L => L % d = L0 % d), lam (2 * L - 1) / L := by
  obtain ⟨c, hc, sw1⟩ := sw
  obtain ⟨C, hC, hsw⟩ := sw1 1 one_pos
  obtain ⟨E, hE, hpnt⟩ := pnt 1
  obtain ⟨Y0, hY0⟩ := ev_harm c C E hc hC hE
  refine ⟨Y0, fun Y hY d L0 hd hL0 hdl hcop => ?_⟩
  obtain ⟨h600, s1, s2⟩ := hY0 Y hY
  have mass := class_theta_lower hc hC hE hsw hpnt Y h600 s1 s2 (2 * d)
    (by omega) hdl (ZMod.unitOfCoprime (2 * L0 - 1) hcop)
  rw [ZMod.coe_unitOfCoprime] at mass
  exact harmonic_of_theta Y h600 d L0 hd hL0 hcop mass

end Review.Almost
