/- Source: claude-lean-analytic, Young/Explicit3/Numerics.lean. -/
/-
Appendix A at `log log Y ≥ 10¹²`: the parameters `R = l^{0.02}`, `P = l^{30}`, `X = Y^{1/4}`
(`l = log Y`) satisfy the conditions of `assembly`, and every error is below `0.01 Y²`.
Conclusion: `PairCountHyp` (with `0 < Y`) from `BMOR12` and `HelfgottWeak`.
-/
import WithBV.Explicit3.Assembly

open Real Finset
open Young.Explicit3.RM

namespace Young.Explicit3

noncomputable section

theorem exp_ge_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  Real.pow_div_factorial_le_exp x hx k

/-- `x + c ≤ exp (a x)` type bounds: `exp y ≥ y²/2`. -/
theorem exp_ge_sq {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ Real.exp y := by
  have := exp_ge_pow y hy 2; norm_num [Nat.factorial] at this; linarith

theorem log_le_of_le_exp {x y : ℝ} (hx : 0 < x) (h : x ≤ Real.exp y) : Real.log x ≤ y := by
  rw [← Real.log_exp y]; exact Real.log_le_log hx h

/-- Floors of large reals. -/
theorem floor_facts {R : ℝ} (hR : 2 ≤ R) :
    R / 2 ≤ (⌊R⌋₊ : ℝ) ∧ (⌊R⌋₊ : ℝ) ≤ R ∧ 0 < (⌊R⌋₊ : ℝ) := by
  have h1 := Nat.floor_le (by linarith : 0 ≤ R)
  have h2 := Nat.lt_floor_add_one R
  refine ⟨by linarith, h1, by linarith⟩

theorem rpow_neg_fifth_le {T a : ℝ} (hT : 0 < T) (ha : a ≤ Real.log T) :
    T ^ (-(1 / 5) : ℝ) ≤ Real.exp (-(a / 5)) := by
  rw [Real.rpow_def_of_pos hT, Real.exp_le_exp]; linarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9; linarith

theorem mass_le (lo hi : ℕ) (hhi : 1 ≤ hi) :
    mass lo hi ≤ Real.log hi * (1.3863 * hi) := by
  unfold mass
  have hl : 0 ≤ Real.log (hi : ℝ) := Real.log_nonneg (by exact_mod_cast hhi)
  have each : ∀ p ∈ Young.Linear.P1 lo hi, Real.log p ^ 2 ≤ Real.log hi * Real.log p := by
    intro p hp
    obtain ⟨⟨_, b⟩, pr, _⟩ := by simpa [Young.Linear.P1] using hp
    have l0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have l1 : Real.log (p : ℝ) ≤ Real.log hi :=
      Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast b)
    nlinarith
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hl
  exact sum_log_primes_le _ hi fun p hp => by
    obtain ⟨⟨_, b⟩, pr, _⟩ := by simpa [Young.Linear.P1] using hp
    exact ⟨pr, b⟩

/-- The model-tail error is below `0.01 Y²`. -/
theorem errT_le {Y L TR N len2 : ℝ} (hL : 1e12 ≤ L) (hY : 0 < Y)
    (hR : Real.exp (0.02 * L) / 2 ≤ TR) (hRle : Real.log TR ≤ 0.02 * L) (hN : N ≤ Y)
    (hN0 : 0 < N) (hlen : len2 ≤ 2 * Y + 1) (hlen0 : 0 ≤ len2) (hY1 : 2 ≤ Y) :
    4 * (1 + Real.log TR) * (22 * ((len2 + 32 * Y + 1) / (2 * (TR / N)))) ≤ 0.01 * Y ^ 2 := by
  have eR := exp_ge_sq (by positivity : (0 : ℝ) ≤ 0.02 * L)
  set R := Real.exp (0.02 * L)
  have R0 : 0 < R := Real.exp_pos _
  have TR0 : 0 < TR := by linarith
  have lTR : 0 ≤ 1 + Real.log TR := by
    have : Real.log (R / 2) ≤ Real.log TR := Real.log_le_log (by positivity) hR
    rw [Real.log_div R0.ne' (by norm_num), Real.log_exp] at this
    have := log_two_le_one; nlinarith
  have q : (len2 + 32 * Y + 1) / (2 * (TR / N)) ≤ 35 * Y * Y / R := by
    rw [div_le_div_iff₀ (by positivity) R0]
    have h1 : len2 + 32 * Y + 1 ≤ 35 * Y := by linarith
    have h2 : 0 ≤ len2 + 32 * Y + 1 := by linarith
    have h3 : (len2 + 32 * Y + 1) * R ≤ 35 * Y * (2 * TR) := by nlinarith
    have h4 : 35 * Y * (2 * TR) * N ≤ 35 * Y * Y * (2 * TR) := by
      have : 0 ≤ 35 * Y * (2 * TR) := by positivity
      nlinarith
    rw [show 2 * (TR / N) = 2 * TR / N by ring, mul_div_assoc']
    rw [le_div_iff₀ hN0]
    nlinarith
  have key : 4 * (1 + 0.02 * L) * (22 * 35) ≤ 0.01 * R := by nlinarith
  have step : 4 * (1 + Real.log TR) * (22 * ((len2 + 32 * Y + 1) / (2 * (TR / N)))) ≤
      4 * (1 + 0.02 * L) * (22 * (35 * Y * Y / R)) := by
    have : 0 ≤ (len2 + 32 * Y + 1) / (2 * (TR / N)) := by positivity
    gcongr
  refine step.trans ?_
  rw [show 4 * (1 + 0.02 * L) * (22 * (35 * Y * Y / R)) =
    (4 * (1 + 0.02 * L) * (22 * 35)) * (Y ^ 2 / R) by ring]
  calc (4 * (1 + 0.02 * L) * (22 * 35)) * (Y ^ 2 / R) ≤ (0.01 * R) * (Y ^ 2 / R) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = 0.01 * Y ^ 2 := by field_simp

theorem exp_100 : (1e16 : ℝ) ≤ Real.exp 100 := by
  have := exp_ge_pow 100 (by norm_num) 20
  norm_num [Nat.factorial] at this
  linarith

theorem exp_gap {a b : ℝ} (h : a + 100 ≤ b) : 1e16 * Real.exp a ≤ Real.exp b := by
  have e : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
  rw [e]
  have : Real.exp 100 ≤ Real.exp (b - a) := Real.exp_le_exp.mpr (by linarith)
  have := exp_100
  have := Real.exp_pos a
  nlinarith

/-- Sizes at `L ≥ 10¹²`, `l = e^L`: `l ≥ L²/2` and `l ≥ 2 e^{0.02 L} ≥ 2 · 10⁻⁴ L²`. -/
theorem sizes {L : ℝ} (hL : 1e12 ≤ L) :
    L ^ 2 / 2 ≤ Real.exp L ∧ 2 * Real.exp (0.02 * L) ≤ Real.exp L ∧
      (0.02 * L) ^ 2 / 2 ≤ Real.exp (0.02 * L) := by
  refine ⟨exp_ge_sq (by linarith), ?_, exp_ge_sq (by positivity)⟩
  have e : Real.exp L = Real.exp (0.02 * L) * Real.exp (0.98 * L) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have : 2 ≤ Real.exp (0.98 * L) := by
    have := Real.add_one_le_exp (0.98 * L); linarith
  have := Real.exp_pos (0.02 * L)
  nlinarith

theorem sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

theorem final_M {Y N T : ℝ} (hY : 0 < Y) (hN : Y / 2 ≤ N) (h2 : T ≤ 5.6e-14 * Y) :
    87588864000 * T * Y ^ 2 ≤ 0.01 * Y ^ 2 * N := by
  have Y2 : 0 ≤ Y ^ 2 := by positivity
  have h3 : 87588864000 * T ≤ 0.01 * N := by linarith
  have := mul_le_mul_of_nonneg_right h3 Y2
  linarith

set_option maxHeartbeats 1000000 in
/-- The major-arc error is below `0.01 Y²`. -/
theorem errM_le {Y L l TR N E X0 : ℝ} (hL : 1e12 ≤ L) (hl : l = Real.exp L)
    (hYl : Y = Real.exp l) (hTR0 : 0 < TR) (hTR : TR ≤ Real.exp (0.02 * L)) (hN : Y / 2 ≤ N)
    (hE : E ≤ 0.4 * Y / l + (6 * Real.sqrt Y + X0) * (l + 5)) (hE0 : 0 ≤ E)
    (hX0 : X0 ≤ 2 * Real.exp (Real.exp (0.02 * L))) (hX00 : 0 ≤ X0) :
    22 * (TR ^ 2 * (2 * (TR / N) * (3 * (2 * (10 * (128 * TR) ^ 2 * (2 + 2 * E))) * (45 * Y) ^ 2)))
      ≤ 0.01 * Y ^ 2 := by
  obtain ⟨s1, s2, s3⟩ := sizes hL
  have Y0 : 0 < Y := by rw [hYl]; exact Real.exp_pos _
  have l0 : 0 < l := by rw [hl]; exact Real.exp_pos _
  have N0 : 0 < N := by linarith
  have A0 : 0 < Real.exp (0.1 * L) := Real.exp_pos _
  have hA : Real.exp (0.02 * L) ^ 5 = Real.exp (0.1 * L) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have T5 : TR ^ 5 ≤ Real.exp (0.1 * L) := by rw [← hA]; exact pow_le_pow_left₀ hTR0.le hTR 5
  have L2 : L ^ 2 ≥ 1e12 * L := by nlinarith
  have lL : l ≥ L ^ 2 / 2 := by rw [hl]; exact s1
  have l2R : l ≥ 2 * Real.exp (0.02 * L) := by rw [hl]; exact s2
  have eY : Real.exp l = Y := hYl.symm
  -- the four pieces
  have c1 : 2 * Real.exp (0.1 * L) ≤ 1.4e-14 * Y := by
    have g := exp_gap (a := 0.1 * L) (b := l) (by nlinarith)
    rw [eY] at g; nlinarith
  have c2 : Real.exp (0.1 * L) * (0.4 * Y / l) ≤ 0.7e-14 * Y := by
    have g := exp_gap (a := 0.1 * L) (b := L) (by nlinarith)
    rw [← hl] at g
    rw [mul_div_assoc', div_le_iff₀ l0]
    have : 0.4 * Real.exp (0.1 * L) ≤ 0.7e-14 * l := by nlinarith
    have := mul_le_mul_of_nonneg_left this Y0.le
    nlinarith
  have c3 : Real.exp (0.1 * L) * (6 * Real.sqrt Y * (l + 5)) ≤ 0.7e-14 * Y := by
    have sY : Real.sqrt Y = Real.exp (l / 2) := by rw [hYl, sqrt_exp]
    have l5 : l + 5 ≤ 2 * Real.exp L := by rw [← hl]; nlinarith
    have g := exp_gap (a := 0.1 * L + L + l / 2) (b := l) (by nlinarith)
    rw [eY] at g
    rw [sY]
    have e : Real.exp (0.1 * L) * Real.exp L * Real.exp (l / 2) =
        Real.exp (0.1 * L + L + l / 2) := by rw [← Real.exp_add, ← Real.exp_add]
    have p : 0 ≤ Real.exp (0.1 * L) * (6 * Real.exp (l / 2)) := by positivity
    have q := mul_le_mul_of_nonneg_left l5 p
    have r : Real.exp (0.1 * L) * (6 * Real.exp (l / 2)) * (2 * Real.exp L) =
        12 * Real.exp (0.1 * L + L + l / 2) := by rw [← e]; ring
    have := Real.exp_pos (0.1 * L + L + l / 2)
    nlinarith
  have c4 : Real.exp (0.1 * L) * (X0 * (l + 5)) ≤ 0.7e-14 * Y := by
    have l5 : l + 5 ≤ 2 * Real.exp L := by rw [← hl]; nlinarith
    have g := exp_gap (a := 0.1 * L + Real.exp (0.02 * L) + L) (b := l) (by nlinarith)
    rw [eY] at g
    have e : Real.exp (0.1 * L) * Real.exp (Real.exp (0.02 * L)) * Real.exp L =
        Real.exp (0.1 * L + Real.exp (0.02 * L) + L) := by rw [← Real.exp_add, ← Real.exp_add]
    have m1 : X0 * (l + 5) ≤ (2 * Real.exp (Real.exp (0.02 * L))) * (2 * Real.exp L) :=
      mul_le_mul hX0 l5 (by linarith) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left m1 A0.le
    have r : Real.exp (0.1 * L) * ((2 * Real.exp (Real.exp (0.02 * L))) * (2 * Real.exp L)) =
        4 * Real.exp (0.1 * L + Real.exp (0.02 * L) + L) := by rw [← e]; ring
    have := Real.exp_pos (0.1 * L + Real.exp (0.02 * L) + L)
    linarith
  -- combine
  have AE : Real.exp (0.1 * L) * E ≤ Real.exp (0.1 * L) * (0.4 * Y / l) +
      Real.exp (0.1 * L) * (6 * Real.sqrt Y * (l + 5)) +
        Real.exp (0.1 * L) * (X0 * (l + 5)) := by
    have := mul_le_mul_of_nonneg_left hE A0.le
    have e : Real.exp (0.1 * L) * (0.4 * Y / l + (6 * Real.sqrt Y + X0) * (l + 5)) =
        Real.exp (0.1 * L) * (0.4 * Y / l) + Real.exp (0.1 * L) * (6 * Real.sqrt Y * (l + 5)) +
          Real.exp (0.1 * L) * (X0 * (l + 5)) := by ring
    linarith
  have twoE : Real.exp (0.1 * L) * (2 + 2 * E) ≤ 5.6e-14 * Y := by
    have e : Real.exp (0.1 * L) * (2 + 2 * E) = 2 * Real.exp (0.1 * L) + 2 * (Real.exp (0.1 * L) * E) := by
      ring
    rw [e]; linarith
  have expand : 22 * (TR ^ 2 * (2 * (TR / N) * (3 * (2 * (10 * (128 * TR) ^ 2 * (2 + 2 * E))) *
      (45 * Y) ^ 2))) = 87588864000 * (TR ^ 5 * (2 + 2 * E)) * Y ^ 2 / N := by
    field_simp; ring
  rw [expand, div_le_iff₀ N0]
  have k0 : (0 : ℝ) ≤ 2 + 2 * E := add_nonneg (by norm_num) (mul_nonneg (by norm_num) hE0)
  have h1 : TR ^ 5 * (2 + 2 * E) ≤ Real.exp (0.1 * L) * (2 + 2 * E) :=
    mul_le_mul_of_nonneg_right T5 k0
  exact final_M Y0 hN (h1.trans twoE)

set_option maxHeartbeats 1000000 in
/-- The minor-arc error is below `0.01 Y²`. -/
theorem errMin_le {Y L l TR TP TP2 X1 m1 m2 : ℝ} (hL : 1e12 ≤ L) (hl : l = Real.exp L)
    (hYl : Y = Real.exp l) (TR0 : 0 < TR) (hTR : 0.02 * L - 1 ≤ Real.log TR) (TP0 : 0 < TP)
    (hTP : 30 * L - 1 ≤ Real.log TP) (hTPu : Real.log TP ≤ 30 * L)
    (hTP2 : Real.log TP2 ≤ 30 * L + 1) (hTP2l : 0 ≤ 1 + Real.log TP2)
    (hX : l / 4 ≤ Real.log X1) (m10 : 0 ≤ m1) (hm1 : m1 ≤ 5.7 * Y * l) (m20 : 0 ≤ m2)
    (hm2 : m2 ≤ 8.5 * Y * l) :
    100000 * Y * TR ^ (-(1 / 5) : ℝ) / 2 *
        (Real.exp 1 * (1 + Real.log TP) ^ 3 / Real.log X1 * m1 +
          Real.exp 1 * (1 + Real.log TP2) ^ 3 / Real.log X1 * m2) +
      100000 * Y * TP ^ (-(1 / 5) : ℝ) / 2 * (m1 + m2) ≤ 0.01 * Y ^ 2 := by
  have Y0 : 0 < Y := by rw [hYl]; exact Real.exp_pos _
  have l0 : 0 < l := by rw [hl]; exact Real.exp_pos _
  have lX : 0 < Real.log X1 := by linarith
  have e3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have e0 : 0 < Real.exp 1 := Real.exp_pos 1
  have kA : TR ^ (-(1 / 5) : ℝ) ≤ Real.exp (0.2 - 0.004 * L) := by
    have := rpow_neg_fifth_le TR0 hTR
    rwa [show -((0.02 * L - 1) / 5) = 0.2 - 0.004 * L by ring] at this
  have kP : TP ^ (-(1 / 5) : ℝ) ≤ Real.exp (0.2 - 6 * L) := by
    have := rpow_neg_fifth_le TP0 hTP
    rwa [show -((30 * L - 1) / 5) = 0.2 - 6 * L by ring] at this
  have q1 : m1 / Real.log X1 ≤ 22.8 * Y := by
    rw [div_le_iff₀ lX]; nlinarith
  have q2 : m2 / Real.log X1 ≤ 34 * Y := by
    rw [div_le_iff₀ lX]; nlinarith
  have q10 : 0 ≤ m1 / Real.log X1 := by positivity
  have q20 : 0 ≤ m2 / Real.log X1 := by positivity
  have p1 : 0 ≤ 1 + Real.log TP := by linarith
  have c1 : (1 + Real.log TP) ^ 3 ≤ (31 * L) ^ 3 := pow_le_pow_left₀ p1 (by linarith) 3
  have c2 : (1 + Real.log TP2) ^ 3 ≤ (31 * L) ^ 3 := pow_le_pow_left₀ hTP2l (by linarith) 3
  have L3 : 0 ≤ (31 * L) ^ 3 := by positivity
  have B : Real.exp 1 * (1 + Real.log TP) ^ 3 / Real.log X1 * m1 +
      Real.exp 1 * (1 + Real.log TP2) ^ 3 / Real.log X1 * m2 ≤ 3 * (31 * L) ^ 3 * (56.8 * Y) := by
    have r1 : Real.exp 1 * (1 + Real.log TP) ^ 3 / Real.log X1 * m1 =
        Real.exp 1 * (1 + Real.log TP) ^ 3 * (m1 / Real.log X1) := by ring
    have r2 : Real.exp 1 * (1 + Real.log TP2) ^ 3 / Real.log X1 * m2 =
        Real.exp 1 * (1 + Real.log TP2) ^ 3 * (m2 / Real.log X1) := by ring
    rw [r1, r2]
    have a1 : Real.exp 1 * (1 + Real.log TP) ^ 3 ≤ 3 * (31 * L) ^ 3 :=
      mul_le_mul e3 c1 (by positivity) (by norm_num)
    have a2 : Real.exp 1 * (1 + Real.log TP2) ^ 3 ≤ 3 * (31 * L) ^ 3 :=
      mul_le_mul e3 c2 (by positivity) (by norm_num)
    have b1 := mul_le_mul a1 q1 q10 (by positivity)
    have b2 := mul_le_mul a2 q2 q20 (by positivity)
    nlinarith
  have B0 : 0 ≤ Real.exp 1 * (1 + Real.log TP) ^ 3 / Real.log X1 * m1 +
      Real.exp 1 * (1 + Real.log TP2) ^ 3 / Real.log X1 * m2 := by positivity
  -- L³ e^{0.2 - 0.004 L} ≤ 10⁻¹⁷
  have kC : L ^ 3 * Real.exp (0.2 - 0.004 * L) ≤ 1e-17 := by
    have x0 : 0 ≤ 0.004 * L - 0.2 := by linarith
    have ex := exp_ge_pow (0.004 * L - 0.2) x0 6
    norm_num [Nat.factorial] at ex
    have hx : 0.0039 * L ≤ 0.004 * L - 0.2 := by linarith
    have h6 : (0.0039 * L) ^ 6 ≤ (0.004 * L - 0.2) ^ 6 := pow_le_pow_left₀ (by positivity) hx 6
    have L3 : (1e36 : ℝ) ≤ L ^ 3 := by
      have : (1e12 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
      norm_num at this ⊢; linarith
    have big : 1e17 * L ^ 3 ≤ Real.exp (0.004 * L - 0.2) := by
      have : (0.0039 * L) ^ 6 = 0.0039 ^ 6 * (L ^ 3 * L ^ 3) := by ring
      nlinarith
    have em : Real.exp (0.2 - 0.004 * L) * Real.exp (0.004 * L - 0.2) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have := Real.exp_pos (0.2 - 0.004 * L)
    nlinarith
  have first : 100000 * Y * TR ^ (-(1 / 5) : ℝ) / 2 *
      (Real.exp 1 * (1 + Real.log TP) ^ 3 / Real.log X1 * m1 +
        Real.exp 1 * (1 + Real.log TP2) ^ 3 / Real.log X1 * m2) ≤ 0.005 * Y ^ 2 := by
    have t0 : 0 ≤ TR ^ (-(1 / 5) : ℝ) := by positivity
    have s1 : 100000 * Y * TR ^ (-(1 / 5) : ℝ) / 2 ≤ 100000 * Y * Real.exp (0.2 - 0.004 * L) / 2 := by
      gcongr
    have s2 := mul_le_mul s1 B B0 (by positivity)
    have s3 : 100000 * Y * Real.exp (0.2 - 0.004 * L) / 2 * (3 * (31 * L) ^ 3 * (56.8 * Y)) =
        (100000 / 2 * 3 * 31 ^ 3 * 56.8) * (L ^ 3 * Real.exp (0.2 - 0.004 * L)) * Y ^ 2 := by ring
    have s4 : (100000 / 2 * 3 * 31 ^ 3 * 56.8 : ℝ) * (L ^ 3 * Real.exp (0.2 - 0.004 * L)) ≤ 0.005 := by
      have : (0 : ℝ) ≤ 100000 / 2 * 3 * 31 ^ 3 * 56.8 := by norm_num
      have := mul_le_mul_of_nonneg_left kC this
      norm_num at this ⊢; linarith
    have Y2 : 0 ≤ Y ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right s4 Y2
    linarith
  have second : 100000 * Y * TP ^ (-(1 / 5) : ℝ) / 2 * (m1 + m2) ≤ 0.005 * Y ^ 2 := by
    have t0 : 0 ≤ TP ^ (-(1 / 5) : ℝ) := by positivity
    have mm : m1 + m2 ≤ 14.2 * Y * Real.exp L := by rw [← hl]; linarith
    have g := exp_gap (a := 0.2 - 5 * L) (b := 0) (by linarith)
    rw [Real.exp_zero] at g
    have e : Real.exp (0.2 - 6 * L) * Real.exp L = Real.exp (0.2 - 5 * L) := by
      rw [← Real.exp_add]; ring_nf
    have s1 : 100000 * Y * TP ^ (-(1 / 5) : ℝ) / 2 ≤ 100000 * Y * Real.exp (0.2 - 6 * L) / 2 := by
      gcongr
    have s2 := mul_le_mul s1 mm (by positivity) (by positivity)
    have s3 : 100000 * Y * Real.exp (0.2 - 6 * L) / 2 * (14.2 * Y * Real.exp L) =
        710000 * Real.exp (0.2 - 5 * L) * Y ^ 2 := by rw [← e]; ring
    have Y2 : 0 ≤ Y ^ 2 := by positivity
    have s4 : 710000 * Real.exp (0.2 - 5 * L) ≤ 0.005 := by
      have := Real.exp_pos (0.2 - 5 * L); nlinarith
    have := mul_le_mul_of_nonneg_right s4 Y2
    linarith
  linarith

end

end Young.Explicit3
