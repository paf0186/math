/- Source: claude-young-review, Review/Lemma1/FinalC.lean. -/
import WithBV.Review.Lemma1.FinalB

/-!
# Elementary bounds for the error terms

Polylogarithms are absorbed by tiny powers (`log L <= 2^30 L^(2^-30)`),
so every error term is bounded by `A L^(-d)` or `B L^61 exp(-b L^c)`.
-/

open Finset Real Filter Topology

namespace Review.Lemma1

theorem log_pow_le (k : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    Real.log L ^ k ≤ 2 ^ (30 * k) * L ^ ((k : ℝ) / 2 ^ 30) := by
  have h0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h1 : Real.log L ≤ 2 ^ 30 * L ^ (1 / 2 ^ 30 : ℝ) := by
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ L) (by positivity : (0 : ℝ) < 1 / 2 ^ 30)
    rw [div_eq_mul_inv, inv_div, div_one, mul_comm] at this
    exact this
  calc Real.log L ^ k ≤ (2 ^ 30 * L ^ (1 / 2 ^ 30 : ℝ)) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = 2 ^ (30 * k) * L ^ ((k : ℝ) / 2 ^ 30) := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul (by linarith)]
        congr 2; ring

theorem rp3 {L : ℝ} (hL : 1 ≤ L) (a b c e : ℝ) (h : a + b + c ≤ e) :
    L ^ a * L ^ b * L ^ c ≤ L ^ e := by
  rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hL h

theorem npow_rp (L : ℝ) (n : ℕ) : L ^ n = L ^ (n : ℝ) := (Real.rpow_natCast L n).symm

/-- A term with polynomial decay and a linear factor. -/
theorem poly_lin {L Δ B c K C : ℝ} (hL : 1 ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 4 * Real.log L)
    (hB0 : 0 ≤ B) (hB : B ≤ K * L) (hc0 : 0 ≤ c) (hc : c ≤ C * L ^ (-20 : ℝ)) (hK0 : 0 ≤ K) (hC : 0 ≤ C) :
    Δ ^ 6 * B ^ 17 * c ≤ 4 ^ 6 * 2 ^ 180 * K ^ 17 * C * L ^ (-1 : ℝ) := by
  have hK : 0 ≤ K * L := hB0.trans hB
  have l6 := log_pow_le 6 hL
  have d6 : Δ ^ 6 ≤ 4 ^ 6 * (2 ^ 180 * L ^ ((6 : ℕ) / 2 ^ 30 : ℝ)) := by
    calc Δ ^ 6 ≤ (4 * Real.log L) ^ 6 := pow_le_pow_left₀ hΔ0 hΔ 6
      _ = 4 ^ 6 * Real.log L ^ 6 := by ring
      _ ≤ _ := by gcongr
  have b17 : B ^ 17 ≤ K ^ 17 * L ^ (17 : ℝ) := by
    rw [Real.rpow_ofNat]
    calc B ^ 17 ≤ (K * L) ^ 17 := pow_le_pow_left₀ hB0 hB 17
      _ = K ^ 17 * L ^ 17 := mul_pow K L 17
  have e := rp3 hL ((6 : ℕ) / 2 ^ 30 : ℝ) 17 (-20) (-1) (by norm_num)
  have p0 : 0 ≤ C * L ^ (-20 : ℝ) := hc0.trans hc
  have Lp : ∀ r : ℝ, 0 ≤ L ^ r := fun r => Real.rpow_nonneg (by linarith) r
  have hK17 : 0 ≤ K ^ 17 * L ^ (17 : ℝ) := (pow_nonneg hB0 17).trans b17
  calc Δ ^ 6 * B ^ 17 * c
      ≤ (4 ^ 6 * (2 ^ 180 * L ^ ((6 : ℕ) / 2 ^ 30 : ℝ))) * (K ^ 17 * L ^ (17 : ℝ)) *
          (C * L ^ (-20 : ℝ)) := by
        apply mul_le_mul (mul_le_mul d6 b17 (by positivity) (by positivity)) hc hc0
        exact mul_nonneg (by positivity) hK17
    _ = 4 ^ 6 * 2 ^ 180 * (K ^ 17 * C) *
          (L ^ ((6 : ℕ) / 2 ^ 30 : ℝ) * L ^ (17 : ℝ) * L ^ (-20 : ℝ)) := by ring
    _ ≤ 4 ^ 6 * 2 ^ 180 * (K ^ 17 * C) * L ^ (-1 : ℝ) := by
        exact mul_le_mul_of_nonneg_left e (by positivity)
    _ = 4 ^ 6 * 2 ^ 180 * K ^ 17 * C * L ^ (-1 : ℝ) := by ring

/-- A term with polynomial decay and a polylogarithmic factor. -/
theorem poly_log {L Δ B c K C d e M r : ℝ} (hL : 1 ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 4 * Real.log L)
    (hB0 : 0 ≤ B) (hB : B ≤ K * Real.log L ^ 3) (hc0 : 0 ≤ c) (hc : c ≤ C * L ^ (-d))
    (hK0 : 0 ≤ K) (hC : 0 ≤ C) (hM : Real.log L ^ 57 ≤ M * L ^ r) (hde : r - d ≤ -e) :
    Δ ^ 6 * B ^ 17 * c ≤ 4 ^ 6 * K ^ 17 * M * C * L ^ (-e) := by
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have d6 : Δ ^ 6 ≤ 4 ^ 6 * Real.log L ^ 6 := by
    calc Δ ^ 6 ≤ (4 * Real.log L) ^ 6 := pow_le_pow_left₀ hΔ0 hΔ 6
      _ = 4 ^ 6 * Real.log L ^ 6 := by ring
  have b17 : B ^ 17 ≤ K ^ 17 * Real.log L ^ 51 := by
    calc B ^ 17 ≤ (K * Real.log L ^ 3) ^ 17 := pow_le_pow_left₀ hB0 hB 17
      _ = K ^ 17 * Real.log L ^ 51 := by ring
  have e2 : L ^ r * L ^ (-d) ≤ L ^ (-e) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have Lp : ∀ r : ℝ, 0 ≤ L ^ r := fun r => Real.rpow_nonneg (by linarith) r
  have n1 : 0 ≤ 4 ^ 6 * Real.log L ^ 6 := by positivity
  have n2 : 0 ≤ K ^ 17 * Real.log L ^ 51 := by positivity
  have n3 : 0 ≤ Real.log L ^ 57 := by positivity
  have hM0 : 0 ≤ M * L ^ r := n3.trans hM
  calc Δ ^ 6 * B ^ 17 * c ≤ (4 ^ 6 * Real.log L ^ 6) * (K ^ 17 * Real.log L ^ 51) * (C * L ^ (-d)) := by
        apply mul_le_mul (mul_le_mul d6 b17 (by positivity) n1) hc hc0 (mul_nonneg n1 n2)
    _ = (4 ^ 6 * K ^ 17 * C) * (Real.log L ^ 57 * L ^ (-d)) := by ring
    _ ≤ (4 ^ 6 * K ^ 17 * C) * ((M * L ^ r) * L ^ (-d)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hM (Lp _)
    _ = (4 ^ 6 * K ^ 17 * C) * M * (L ^ r * L ^ (-d)) := by ring
    _ ≤ (4 ^ 6 * K ^ 17 * C) * M * L ^ (-e) := by
        apply mul_le_mul_of_nonneg_left e2
        rcases le_or_gt 0 M with h | h
        · positivity
        · exfalso
          have : 0 < L ^ r := Real.rpow_pos_of_pos (by linarith) r
          nlinarith
    _ = 4 ^ 6 * K ^ 17 * M * C * L ^ (-e) := by ring

theorem log_le_self' {L : ℝ} (hL : 1 ≤ L) : Real.log L ≤ L := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < L); linarith

/-- A term with exponential decay. -/
theorem exp_term {L Δ B t K E b c : ℝ} (m : ℕ) (hL : 1 ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 4 * Real.log L)
    (hB0 : 0 ≤ B) (hB : B ≤ K * L) (ht0 : 0 ≤ t) (ht : t ≤ E * (L ^ m * Real.exp (-(b * L ^ c))))
    (hK0 : 0 ≤ K) :
    Δ ^ 6 * B ^ 17 * t ≤ 4 ^ 6 * K ^ 17 * E * (L ^ (23 + m) * Real.exp (-(b * L ^ c))) := by
  have d6 : Δ ^ 6 ≤ 4 ^ 6 * L ^ 6 := by
    calc Δ ^ 6 ≤ (4 * L) ^ 6 := pow_le_pow_left₀ hΔ0 (hΔ.trans (by linarith [log_le_self' hL])) 6
      _ = 4 ^ 6 * L ^ 6 := by ring
  have b17 : B ^ 17 ≤ K ^ 17 * L ^ 17 := by
    calc B ^ 17 ≤ (K * L) ^ 17 := pow_le_pow_left₀ hB0 hB 17
      _ = K ^ 17 * L ^ 17 := by ring
  have : 0 ≤ L := by linarith
  calc Δ ^ 6 * B ^ 17 * t ≤ (4 ^ 6 * L ^ 6) * (K ^ 17 * L ^ 17) *
        (E * (L ^ m * Real.exp (-(b * L ^ c)))) := by
        apply mul_le_mul (mul_le_mul d6 b17 (by positivity) (by positivity)) ht ht0 (by positivity)
    _ = 4 ^ 6 * K ^ 17 * E * (L ^ (23 + m) * Real.exp (-(b * L ^ c))) := by ring

theorem exp_cmp {L b c b' c' : ℝ} (hL : 1 ≤ L) (hb' : 0 ≤ b') (hb : b' ≤ b) (hc : c' ≤ c) :
    Real.exp (-(b * L ^ c)) ≤ Real.exp (-(b' * L ^ c')) := by
  apply Real.exp_le_exp.mpr
  have h1 : L ^ c' ≤ L ^ c := Real.rpow_le_rpow_of_exponent_le hL hc
  have h2 : 0 ≤ L ^ c' := Real.rpow_nonneg (by linarith) c'
  nlinarith

theorem pow_mono_L {L : ℝ} (hL : 1 ≤ L) {m n : ℕ} (h : m ≤ n) : L ^ m ≤ L ^ n :=
  pow_le_pow_right₀ hL h

end Review.Lemma1
