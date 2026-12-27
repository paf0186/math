/- Source: claude-review-four, Young/Review/CMSupport.lean. -/
import WithBV.Four.CMDefs

/-!
# Where the kernel is nonzero, `v` is in range (four-density.tex Sec 5)

If `φ(Q log(qL/s)) != 0` for some `s ∈ [p, p+1]` with `X <= p <= 1.01X` and
`7Y <= L <= 7.01Y`, then `2v = p + 1 - (q-1)L` lies in `[10Y, 10.4Y]`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem exp_neg_upper {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp (-x) ≤ 1 - x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  rw [abs_le] at this
  nlinarith [this.2]

theorem v_range {X Y : ℝ} (hY : 10 ≤ Y) (hQ : 1000 ≤ X / Y) (hX : 500 ≤ X)
    {L q : ℕ} {p s : ℝ} (hL1 : 7 * Y ≤ L) (hL2 : (L:ℝ) ≤ 7.01 * Y) (hq : 0 < q)
    (hp1 : X ≤ p) (hp2 : p ≤ 1.01 * X) (hs1 : p ≤ s) (hs2 : s ≤ p + 1)
    (hk : (pB : ℝ → ℝ) (X / Y * log (L * q / s)) ≠ 0) :
    10 * Y ≤ p + 1 + L - L * q ∧ p + 1 + L - L * q ≤ 10.4 * Y := by
  set Q := X / Y with hQdef
  have Y0 : 0 < Y := by linarith
  have X0 : 0 < X := by linarith
  have Q0 : 0 < Q := by linarith
  have s0 : 0 < s := by linarith
  have L0 : (0:ℝ) < L := by linarith
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have pos : 0 < (L:ℝ) * q / s := by positivity
  obtain ⟨w1, w2⟩ := pB_supp hk
  set w := log ((L:ℝ) * q / s)
  have e : (L:ℝ) * q = s * exp w := by
    rw [exp_log pos]; field_simp
  set x1 := 3.13 / Q
  set x2 := 3.23 / Q
  have x10 : 0 ≤ x1 := by positivity
  have x11 : x1 ≤ 1 := by rw [div_le_one Q0]; linarith
  have wlo : -x2 < w := by
    simp only [x2]; rw [show -(3.23 / Q) = (-3.23) / Q by ring, div_lt_iff₀ Q0]; linarith
  have whi : w < -x1 := by
    simp only [x1]; rw [show -(3.13 / Q) = (-3.13) / Q by ring, lt_div_iff₀ Q0]; linarith
  have elo : 1 - x2 ≤ exp w := by
    have := add_one_le_exp (-x2)
    have := exp_le_exp.mpr wlo.le
    linarith
  have ehi : exp w ≤ 1 - x1 + x1 ^ 2 := (exp_le_exp.mpr whi.le).trans (exp_neg_upper x10 x11)
  -- `s/Q` is between `Y` and `1.0124 Y`
  have sQ1 : Y ≤ s / Q := by
    simp only [Q]; rw [le_div_iff₀ Q0]; simp only [Q]; field_simp; nlinarith
  have sQ2 : s / Q ≤ 1.0124 * Y := by
    simp only [Q]; rw [div_le_iff₀ Q0]; simp only [Q]; field_simp; nlinarith
  have hx1 : x1 ^ 2 ≤ 0.00313 * x1 := by
    have : x1 ≤ 0.00313 := by simp only [x1]; rw [div_le_iff₀ Q0]; linarith
    nlinarith
  -- `s - Lq` lies in `(3.12 Y, 3.27 Y)`
  have up : s - (L:ℝ) * q ≤ 3.23 * (s / Q) := by
    rw [e]
    have : s * x2 = 3.23 * (s / Q) := by simp only [x2]; ring
    nlinarith
  have lo : 3.13 * (1 - 0.00313) * (s / Q) ≤ s - (L:ℝ) * q := by
    rw [e]
    have : s * x1 = 3.13 * (s / Q) := by simp only [x1]; ring
    have : s * exp w ≤ s * (1 - x1 + x1 ^ 2) := mul_le_mul_of_nonneg_left ehi s0.le
    nlinarith
  constructor <;> nlinarith

end Young.Review
