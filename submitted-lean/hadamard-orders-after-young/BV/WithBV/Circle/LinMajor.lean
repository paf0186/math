/- Source: claude-lean-analytic, LinMajor.lean. -/
/-
Major arcs for the restricted sums `F a b`: `a/q + j/4` in lowest terms, the
coefficient `kappa`, and the approximation of `F` from approximations of `S`.
-/
import WithBV.Circle.LinBasic
import WithBV.Circle.VinogradovMajorArc

open Real Complex Finset
open RHDirect.Vinogradov

namespace Young.Linear

noncomputable section

/-- `a/q + j/4 = aj/qj` in lowest terms. -/
def gj (a q j : ℕ) : ℕ := Nat.gcd (4 * a + j * q) (4 * q)
def aj (a q j : ℕ) : ℕ := (4 * a + j * q) / gj a q j
def qj (a q j : ℕ) : ℕ := 4 * q / gj a q j

theorem gj_pos {a q : ℕ} (hq : q ≠ 0) (j : ℕ) : 0 < gj a q j :=
  Nat.gcd_pos_of_pos_right _ (by omega)

theorem qj_ne_zero {a q : ℕ} (hq : q ≠ 0) (j : ℕ) : qj a q j ≠ 0 := by
  unfold qj
  have := Nat.gcd_dvd_right (4 * a + j * q) (4 * q)
  exact (Nat.div_pos (Nat.le_of_dvd (by omega) this) (gj_pos hq j)).ne'

theorem qj_le {a q : ℕ} (j : ℕ) : qj a q j ≤ 4 * q := Nat.div_le_self _ _

theorem aj_coprime {a q : ℕ} (hq : q ≠ 0) (j : ℕ) : Nat.Coprime (aj a q j) (qj a q j) :=
  Nat.coprime_div_gcd_div_gcd (gj_pos hq j)

theorem aj_div_qj {a q : ℕ} (hq : q ≠ 0) (j : ℕ) :
    (aj a q j : ℝ) / qj a q j = (a : ℝ) / q + (j : ℝ) / 4 := by
  unfold aj qj
  have g0 := gj_pos (a := a) hq j
  have d1 : gj a q j ∣ 4 * a + j * q := Nat.gcd_dvd_left _ _
  have d2 : gj a q j ∣ 4 * q := Nat.gcd_dvd_right _ _
  rw [Nat.cast_div d1 (by exact_mod_cast g0.ne'), Nat.cast_div d2 (by exact_mod_cast g0.ne')]
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have : (gj a q j : ℝ) ≠ 0 := by exact_mod_cast g0.ne'
  push_cast
  field_simp

/-- The major-arc coefficient of `F` at `a/q`. -/
def kappa (a q : ℕ) : ℂ :=
  (1 / 4 : ℂ) * ∑ j ∈ range 4, e (-((j : ℝ) / 4)) *
    ((ArithmeticFunction.moebius (qj a q j) : ℂ) / ((qj a q j).totient : ℂ))

/-- `F` near `a/q` from the approximations of `S` at both endpoints. -/
theorem F_major {lo hi : ℕ} (hlh : lo ≤ hi) {a q : ℕ} (hq : q ≠ 0) (β ε : ℝ)
    (h : ∀ j ∈ range 4, ∀ L ∈ ({lo, hi} : Finset ℕ),
      ‖S L ((aj a q j : ℝ) / qj a q j + β) -
        ((ArithmeticFunction.moebius (qj a q j) : ℂ) / ((qj a q j).totient : ℂ)) * v L β‖ ≤ ε) :
    ‖F lo hi ((a : ℝ) / q + β) - kappa a q * (v hi β - v lo β)‖ ≤ 2 * ε := by
  rw [F_eq_shift hlh, kappa]
  have shift : ∀ j : ℕ, (a : ℝ) / q + β + (j : ℝ) / 4 = (aj a q j : ℝ) / qj a q j + β := by
    intro j; rw [aj_div_qj hq]; ring
  simp_rw [shift]
  set c : ℕ → ℂ := fun j =>
    (ArithmeticFunction.moebius (qj a q j) : ℂ) / ((qj a q j).totient : ℂ)
  have e1 : (1 / 4 : ℂ) * ∑ j ∈ range 4, e (-((j : ℝ) / 4)) *
        (S hi ((aj a q j : ℝ) / qj a q j + β) - S lo ((aj a q j : ℝ) / qj a q j + β)) -
      (1 / 4 : ℂ) * ∑ j ∈ range 4, e (-((j : ℝ) / 4)) * c j * (v hi β - v lo β) =
      (1 / 4 : ℂ) * ∑ j ∈ range 4, e (-((j : ℝ) / 4)) *
        ((S hi ((aj a q j : ℝ) / qj a q j + β) - c j * v hi β) -
          (S lo ((aj a q j : ℝ) / qj a q j + β) - c j * v lo β)) := by
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1; refine sum_congr rfl fun j _ => by ring
  rw [show (1 / 4 : ℂ) * ∑ j ∈ range 4, e (-((j : ℝ) / 4)) * c j * (v hi β - v lo β) =
      ((1 / 4 : ℂ) * ∑ j ∈ range 4, e (-((j : ℝ) / 4)) * c j) * (v hi β - v lo β) by
      rw [mul_assoc, sum_mul]] at e1
  rw [e1, norm_mul]
  have n4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [n4]
  have hsum : ‖∑ j ∈ range 4, e (-((j : ℝ) / 4)) *
      ((S hi ((aj a q j : ℝ) / qj a q j + β) - c j * v hi β) -
        (S lo ((aj a q j : ℝ) / qj a q j + β) - c j * v lo β))‖ ≤ ∑ _j ∈ range 4, 2 * ε := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul, norm_e, one_mul]
    refine (norm_sub_le _ _).trans ?_
    have := h j hj hi (by simp)
    have := h j hj lo (by simp)
    linarith
  rw [sum_const, card_range] at hsum
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsum
  linarith

/-- `2a/q` in lowest terms. -/
def a2 (a q : ℕ) : ℕ := 2 * a / Nat.gcd (2 * a) q
def q2 (a q : ℕ) : ℕ := q / Nat.gcd (2 * a) q

theorem q2_ne_zero {a q : ℕ} (hq : q ≠ 0) : q2 a q ≠ 0 := by
  unfold q2
  have := Nat.gcd_dvd_right (2 * a) q
  exact (Nat.div_pos (Nat.le_of_dvd (by omega) this) (Nat.gcd_pos_of_pos_right _ (by omega))).ne'

theorem q2_le {a q : ℕ} : q2 a q ≤ q := Nat.div_le_self _ _

theorem a2_div_q2 {a q : ℕ} (hq : q ≠ 0) :
    (a2 a q : ℝ) / q2 a q = 2 * ((a : ℝ) / q) := by
  unfold a2 q2
  have g0 : 0 < Nat.gcd (2 * a) q := Nat.gcd_pos_of_pos_right _ (by omega)
  rw [Nat.cast_div (Nat.gcd_dvd_left _ _) (by exact_mod_cast g0.ne'),
    Nat.cast_div (Nat.gcd_dvd_right _ _) (by exact_mod_cast g0.ne')]
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have : (Nat.gcd (2 * a) q : ℝ) ≠ 0 := by exact_mod_cast g0.ne'
  push_cast; field_simp

/-- The coefficient of `F(2α)` at `α = a/q`. -/
def kappa2 (a q : ℕ) : ℂ := kappa (a2 a q) (q2 a q)

/-- The singular series term. -/
def A (q : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    kappa a q * kappa2 a q *
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * e (2 * ((a : ℝ) / q))

end

end Young.Linear
