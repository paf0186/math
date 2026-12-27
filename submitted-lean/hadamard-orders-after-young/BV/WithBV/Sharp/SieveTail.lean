/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.PairUpper

open Finset ReviewSieve ReviewB2
namespace ReviewSecond

/-- The tail of (B2) per point is below `0.001/λ²`. -/
lemma tail_small (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam) :
    2 * ((16 : ℝ) ^ (16 ^ 1000 : ℕ) * (10 * Y) ^ ((1 : ℝ) / 1000)) / Real.exp (lam / 100) ≤
      0.001 / lam ^ 2 := by
  have hl := lam_facts lam hlam
  have hG := G_le lam hlam
  have hG0 : (0 : ℝ) ≤ (16 : ℝ) ^ (16 ^ 1000 : ℕ) := by positivity
  generalize (16 : ℝ) ^ (16 ^ 1000 : ℕ) = G at hG hG0 ⊢
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have he3 : (20 : ℝ) ≤ Real.exp 3 := by
    have := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
  have hlog10 : Real.log 10 ≤ 3 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  have hrp : (10 * Y) ^ ((1 : ℝ) / 1000) ≤ Real.exp ((3 + lam) / 1000) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) hY0.ne', hY, Real.log_exp]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hlog := log_small lam (by linarith) (1 / 1000) (by norm_num) (by nlinarith)
  have hl2 : 2000 * lam ^ 2 ≤ Real.exp (8 + 2 * (lam / 1000)) := by
    have h8 : (2000 : ℝ) ≤ Real.exp 8 := by
      have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      have := Real.exp_one_gt_d9
      calc (2000 : ℝ) ≤ 2.7182818283 ^ 8 := by norm_num
        _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) this.le 8
    have hlam_e : lam ≤ Real.exp (lam / 1000) := by
      calc lam = Real.exp (Real.log lam) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (lam / 1000) := Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (2 * (lam / 1000)) = Real.exp (lam / 1000) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [Real.exp_add, e2]
    have : lam ^ 2 ≤ Real.exp (lam / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) hlam_e 2
    nlinarith [Real.exp_pos 8]
  have hE0 : 0 < Real.exp (lam / 100) := Real.exp_pos _
  rw [div_le_div_iff₀ hE0 (by positivity)]
  have hprod : 2 * (G * (10 * Y) ^ ((1 : ℝ) / 1000)) * lam ^ 2 * 1000 ≤
      Real.exp (lam / 10 ^ 6) * Real.exp ((3 + lam) / 1000) * Real.exp (8 + 2 * (lam / 1000)) := by
    have hr0 : (0 : ℝ) ≤ (10 * Y) ^ ((1 : ℝ) / 1000) := by positivity
    calc 2 * (G * (10 * Y) ^ ((1 : ℝ) / 1000)) * lam ^ 2 * 1000
        = (G * (10 * Y) ^ ((1 : ℝ) / 1000)) * (2000 * lam ^ 2) := by ring
      _ ≤ (Real.exp (lam / 10 ^ 6) * Real.exp ((3 + lam) / 1000)) * Real.exp (8 + 2 * (lam / 1000)) := by
          gcongr
  rw [← Real.exp_add, ← Real.exp_add] at hprod
  have : Real.exp (lam / 10 ^ 6 + (3 + lam) / 1000 + (8 + 2 * (lam / 1000))) ≤ Real.exp (lam / 100) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith


/-- `log V ≥ 0.97 λ` for `V = ⌊B/(mR)⌋ + 1`, `B ≥ Y = e^λ`, `mR ≤ 8λ e^{λ/50}`. -/
lemma logV_lower (lam Y : ℝ) (B mR : ℕ) (hl : 10 ^ 20 ≤ lam) (hY : Y = Real.exp lam)
    (hB : Y ≤ B) (hmR0 : 0 < mR) (hmR : (mR : ℝ) ≤ 8 * lam * Real.exp (lam / 50)) :
    0.97 * lam ≤ Real.log ((B / mR + 1 : ℕ) : ℝ) := by
  have hmR' : (0 : ℝ) < mR := by exact_mod_cast hmR0
  have hV : (B : ℝ) / mR ≤ ((B / mR + 1 : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := B) hmR0
    have : (B : ℝ) < ((B / mR : ℕ) : ℝ) * mR + mR := by exact_mod_cast this
    rw [div_le_iff₀ hmR']; push_cast; linarith
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have h1 : Y / (8 * lam * Real.exp (lam / 50)) ≤ (B : ℝ) / mR :=
    div_le_div₀ (by linarith) hB hmR' hmR
  have hpos : 0 < Y / (8 * lam * Real.exp (lam / 50)) := by positivity
  refine le_trans ?_ (Real.log_le_log hpos (h1.trans hV))
  rw [Real.log_div hY0.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, hY, Real.log_exp]
  have := log_small (8 * lam) (by linarith) (1 / 800) (by norm_num) (by nlinarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- (B2) in the range used: `Y = e^λ`, `Y ≤ B ≤ 3Y`, modulus at most `8 λ e^{λ/100}`. -/
theorem B2c (ls : ArithLS) (j : ℕ) (hj : j = 1 ∨ j = 2) (K : ℕ) (hK : K ≠ 0) (a b : Fin j → ℤ)
    (hgood : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ K →
      (∀ i, ¬ (p : ℤ) ∣ a i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)))
    (M0 c z : ℤ) (B m : ℕ) (hm : 0 < m) (X : ℝ) (r : ℕ) (hr : r ≤ 6)
    (lam Y Eb : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (hB1 : Y ≤ B) (hB2 : (B : ℝ) ≤ 3 * Y) (hmE : (m : ℝ) ≤ 8 * lam * Real.exp (lam / 100))
    (hX : Real.sqrt (B + 1) ≤ X)
    (hW : ∀ x ∈ Sset a b M0 c z B m X, (((x - z).natAbs : ℕ) : ℝ) ≤ 10 * Y)
    (hEb : ∀ N : ℕ, ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ r - 1) * fp p ^ j / p) ≤ Eb) :
    ∑ x ∈ Sset a b M0 c z B m X, FK (x - z).natAbs ^ r ≤
      (B / m : ℝ) * ((if j = 1 then 6.5 else 80) / lam ^ j) * (FK K * FK m) ^ j * FK m ^ r * Eb := by
  have hl := lam_facts lam hlam
  have hlam0 : 0 < lam := by linarith
  set E0 := Real.exp (lam / 100) with hE0def
  have hE01 : 1 ≤ E0 := Real.one_le_exp (by positivity)
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have hcond : ∀ R : ℕ, 0 < R → (R : ℝ) ≤ E0 →
      0.97 * lam ≤ Real.log ((B / (m * R) + 1 : ℕ) : ℝ) ∧
        (10 : ℝ) ^ 8 ≤ Real.log ((B / (m * R) + 1 : ℕ) : ℝ) ∧
        Real.sqrt ((B / (m * R) + 1 : ℕ) : ℝ) ≤ X := by
    intro R hR hRE
    have hmR : ((m * R : ℕ) : ℝ) ≤ 8 * lam * Real.exp (lam / 50) := by
      push_cast
      have : Real.exp (lam / 50) = E0 * E0 := by rw [hE0def, ← Real.exp_add]; ring_nf
      rw [this]
      have := mul_le_mul hmE hRE (by positivity) (by positivity)
      linarith
    have h1 := logV_lower lam Y B (m * R) hl hY hB1 (Nat.mul_pos hm hR) hmR
    refine ⟨h1, by linarith, ?_⟩
    refine le_trans (Real.sqrt_le_sqrt ?_) hX
    have : B / (m * R) ≤ B := Nat.div_le_self _ _
    have : ((B / (m * R) + 1 : ℕ) : ℝ) ≤ B + 1 := by exact_mod_cast Nat.add_le_add_right this 1
    exact this
  have hB2' := B2 ls j hj K hK a b hgood M0 c z B m hm X r hr E0 (0.97 * lam) (10 * Y) hE01
    (by positivity) hcond hW (by positivity)
  set S := Sset a b M0 c z B m X
  set Cj : ℝ := if j = 1 then 6.1 else 73
  set Cj' : ℝ := if j = 1 then 6.5 else 80
  set P := (FK K * FK m) ^ j
  set Fm := FK m ^ r
  set Ep := ∏ p ∈ (Icc 5 ⌊E0⌋₊).filter Nat.Prime, (1 + (fp p ^ r - 1) * fp p ^ j / p)
  set Q : ℝ := B / m
  have htail := tail_small lam Y hlam hY
  have hG00 : (0 : ℝ) ≤ (16 : ℝ) ^ (16 ^ 1000 : ℕ) := by positivity
  generalize (16 : ℝ) ^ (16 ^ 1000 : ℕ) = G0 at hB2' htail hG00
  set G := G0 * (10 * Y) ^ ((1 : ℝ) / 1000)
  have hP : 1 ≤ P := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (FK_one_le K) (FK_one_le m))
  have hFm : 1 ≤ Fm := one_le_pow₀ (FK_one_le m)
  have hEp : Ep ≤ Eb := hEb _
  have hEp0 : 0 ≤ Ep := by
    apply Finset.prod_nonneg; intro p hp
    simp only [mem_filter, mem_Icc] at hp
    have := fp_pow_sub_nonneg p r hp.1.1
    have := fp_ge_one p hp.1.1
    have : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have : 0 ≤ (fp p ^ r - 1) * fp p ^ j / p := by positivity
    linarith
  have hEb1 : 1 ≤ Eb := by
    have := hEb 0; simp at this; exact this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- Q is large
  have hQ : Y / (8 * lam * E0) ≤ Q := div_le_div₀ (by linarith) hB1 hm' hmE
  have hE0sq : E0 ^ 2 ≤ 0.001 * Q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ (by norm_num))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hlog := log_small lam (by linarith) (1 / 1000) (by norm_num) (by nlinarith)
    have hlam_e : lam ≤ Real.exp (lam / 1000) :=
      calc lam = Real.exp (Real.log lam) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (lam / 1000) := Real.exp_le_exp.mpr (by linarith)
    have h2 : lam ^ 2 ≤ Real.exp (lam / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) hlam_e 2
    have e1 : Real.exp (lam / 1000) ^ 2 * E0 ^ 3 = Real.exp (lam / 500 + 3 * (lam / 100)) := by
      rw [hE0def, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have h3 : Real.exp (lam / 500 + 3 * (lam / 100)) ≤ Y := by
      rw [hY]; exact Real.exp_le_exp.mpr (by linarith)
    have h4 : 8000 * lam ≤ lam ^ 2 := by nlinarith
    have hE03 : 0 ≤ E0 ^ 3 := by positivity
    calc E0 ^ 2 * (8 * lam * E0) = 8 * lam * E0 ^ 3 := by ring
      _ ≤ 0.001 * (lam ^ 2 * E0 ^ 3) := by nlinarith
      _ ≤ 0.001 * (Real.exp (lam / 1000) ^ 2 * E0 ^ 3) := by gcongr
      _ ≤ 0.001 * Y := by rw [e1]; linarith
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ E0 ^ 2 := one_le_pow₀ hE01
    linarith
  -- S.card ≤ 2Q
  have hS : (S.card : ℝ) ≤ 2 * Q := by
    have := prog_card M0 c B m hm S (by
      intro x hx
      simp only [S, Sset, mem_filter, mem_Ioc] at hx
      exact ⟨hx.1.1, hx.1.2, hx.2.1⟩)
    linarith
  have hlj1 : 1 ≤ lam ^ j := one_le_pow₀ (by linarith)
  have hlj2 : lam ^ j ≤ lam ^ 2 := by
    apply pow_le_pow_right₀ (by linarith); rcases hj with rfl | rfl <;> norm_num
  set X1 := Q * P * Fm * Eb
  have hX1 : Q ≤ X1 := by
    have : 1 ≤ P * Fm * Eb := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hP hFm) hEb1
    calc Q = Q * 1 := by ring
      _ ≤ Q * (P * Fm * Eb) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = X1 := by simp only [X1]; ring
  have hG0 : 0 ≤ G := by positivity
  have hE0p : 0 < E0 := by linarith
  have t2 : (S.card : ℝ) * G / E0 ≤ 0.001 / lam ^ j * X1 := by
    have a1 : (S.card : ℝ) * G / E0 ≤ Q * (2 * G / E0) := by
      rw [show (S.card : ℝ) * G / E0 = S.card * (G / E0) by ring,
        show Q * (2 * G / E0) = 2 * Q * (G / E0) by ring]
      exact mul_le_mul_of_nonneg_right hS (by positivity)
    have a2 : Q * (2 * G / E0) ≤ Q * (0.001 / lam ^ 2) := mul_le_mul_of_nonneg_left htail (by linarith)
    have a3 : 0.001 / lam ^ 2 ≤ 0.001 / lam ^ j := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlj2
    have a4 : Q * (0.001 / lam ^ j) ≤ X1 * (0.001 / lam ^ j) := mul_le_mul_of_nonneg_right hX1 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left a3 (show 0 ≤ Q by linarith)]
  have hCj : 0 < Cj := by simp only [Cj]; split_ifs <;> norm_num
  have t1 : Cj * P / (0.97 * lam) ^ j * (Q * Fm * Ep + E0 ^ 2) ≤ Cj * 1.001 / 0.97 ^ j / lam ^ j * X1 := by
    have b1 : Q * Fm * Ep + E0 ^ 2 ≤ 1.001 * (Q * Fm * Eb) := by
      have : Q * Fm * Ep ≤ Q * Fm * Eb := mul_le_mul_of_nonneg_left hEp (by positivity)
      have : Q ≤ Q * Fm * Eb := by
        have : 1 ≤ Fm * Eb := one_le_mul_of_one_le_of_one_le hFm hEb1
        nlinarith
      linarith
    have b2 : Cj * P / (0.97 * lam) ^ j * (Q * Fm * Ep + E0 ^ 2) ≤
        Cj * P / (0.97 * lam) ^ j * (1.001 * (Q * Fm * Eb)) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    refine b2.trans (le_of_eq ?_)
    simp only [X1]; rw [mul_pow]; field_simp
  have hcoef : Cj * 1.001 / 0.97 ^ j + 0.001 ≤ (if j = 1 then 6.5 else 80) := by
    simp only [Cj]; rcases hj with rfl | rfl <;> norm_num
  calc ∑ x ∈ S, FK (x - z).natAbs ^ r
      ≤ Cj * P / (0.97 * lam) ^ j * (Q * Fm * Ep + E0 ^ 2) + (S.card : ℝ) * G / E0 := hB2'
    _ ≤ Cj * 1.001 / 0.97 ^ j / lam ^ j * X1 + 0.001 / lam ^ j * X1 := add_le_add t1 t2
    _ = (Cj * 1.001 / 0.97 ^ j + 0.001) / lam ^ j * X1 := by ring
    _ ≤ (if j = 1 then 6.5 else 80) / lam ^ j * X1 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hcoef (by positivity)
    _ = _ := by simp only [X1]; ring


lemma Eb26 (N : ℕ) : ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ 6 - 1) * fp p ^ 2 / p) ≤ 16 / 5 := by
  calc ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ 6 - 1) * fp p ^ 2 / p)
      = ((∏ p ∈ (Icc 5 N).filter Nat.Prime, ReviewEuler.f26 p : ℚ) : ℝ) := by
        rw [Rat.cast_prod]; apply prod_congr rfl; intro p _
        simp only [ReviewEuler.f26, fp]; push_cast; ring
    _ ≤ ((16 / 5 : ℚ) : ℝ) := Rat.cast_le.mpr (ReviewEuler.E26_lt N)
    _ = 16 / 5 := by norm_num

lemma Eb12 (N : ℕ) : ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ 2 - 1) * fp p ^ 1 / p) ≤ 131 / 100 := by
  calc ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ 2 - 1) * fp p ^ 1 / p)
      = ((∏ p ∈ (Icc 5 N).filter Nat.Prime, ReviewEuler.f12 p : ℚ) : ℝ) := by
        rw [Rat.cast_prod]; apply prod_congr rfl; intro p _
        simp only [ReviewEuler.f12, fp]; push_cast; ring
    _ ≤ ((131 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr (ReviewEuler.E12_lt N)
    _ = 131 / 100 := by norm_num

lemma Eb0 (j N : ℕ) : ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ 0 - 1) * fp p ^ j / p) ≤ 1 := by
  simp

/-- The `v` with `L = u + 2v` an odd multiple of `h` and `2v-1`, `2L-1` prime. -/
noncomputable def Vset (Y : ℝ) (u h : ℕ) : Finset ℕ :=
  (Icc ⌈2 * Y⌉₊ ⌊3 * Y⌋₊).filter
    (fun v => Odd v ∧ (2 * v - 1).Prime ∧ (2 * (u + 2 * v) - 1).Prime ∧ h ∣ u + 2 * v)

end ReviewSecond
