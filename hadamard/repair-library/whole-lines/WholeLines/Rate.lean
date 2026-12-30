import WholeLines.Closed

open Finset Filter Topology
noncomputable section
namespace WholeLines.Draw

def mean (n r q : ℕ) : ℝ := q * (r.descFactorial 4 : ℝ) / (n.descFactorial 4 : ℝ)
def err (n r : ℕ) : ℝ := drawError n r + 12 * (r:ℝ)^4 / (n:ℝ)^2

theorem factorial_four (n : ℕ) (hn : 3 ≤ n) :
    (n.descFactorial 4 : ℝ) = (n:ℝ)^4 - 6*n^3 + 11*n^2 - 6*n := by
  norm_num [Nat.descFactorial_succ]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub hn]
  ring

theorem approx_eq (n r q : ℕ) :
    approxMean n r q = (q:ℝ) * r.descFactorial 4 / (n:ℝ)^4 := by
  rw [approxMean,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  ring

theorem mean_error (n r q : ℕ) (hn : 12 ≤ n) (hq : q ≤ n^3) :
    0 ≤ mean n r q - approxMean n r q ∧
    mean n r q - approxMean n r q ≤ 12 * (r:ℝ)^4 / (n:ℝ)^2 := by
  have hn' : 12 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd := factorial_four n (by omega)
  have hn3 : 0 ≤ (n:ℝ)^3 := by positivity
  have hl : (n:ℝ)^4 ≤ 2 * n.descFactorial 4 := by
    nlinarith only [hd, mul_nonneg (sub_nonneg.mpr hn') hn3,
      mul_nonneg hn0.le (show 0 ≤ 11 * (n:ℝ) - 6 by linarith)]
  have hd0 : 0 < (n.descFactorial 4 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 4 ≤ n)
  have hu : (n:ℝ)^4 - n.descFactorial 4 ≤ 6*(n:ℝ)^3 := by
    nlinarith only [hd,mul_nonneg hn0.le (show 0 ≤ 11 * (n:ℝ) - 6 by linarith)]
  have hD : (n.descFactorial 4 : ℝ) ≤ (n:ℝ)^4 := by
    exact_mod_cast Nat.descFactorial_le_pow n 4
  rw [mean,approx_eq,div_sub_div _ _ hd0.ne' (by positivity : (n:ℝ)^4 ≠ 0), mul_comm (n.descFactorial 4 : ℝ) ((q:ℝ) * r.descFactorial 4), ← mul_sub]
  refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hD)) (by positivity), ?_⟩
  have hq' : (q:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast hq
  have hr' : (r.descFactorial 4 : ℝ) ≤ (r:ℝ)^4 := by exact_mod_cast Nat.descFactorial_le_pow r 4
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (n:ℝ)^3 * r^4 * (6*n^3) * n^2 := by gcongr
    _ = 12 * (r:ℝ)^4 * ((n^4/2) * n^4) := by ring
    _ ≤ _ := by gcongr; linarith

theorem exp_compare {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ b-a := by
  have h0 := Real.exp_le_exp.mpr (neg_le_neg hab)
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, show -a + (a-b) = -b by ring] at h2
  rw [abs_of_nonneg (sub_nonneg.mpr h0)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)]

theorem exact_avoidance {I : Type*} [Fintype I] [DecidableEq I]
    {F : Finset (Finset I)} (hf : Packing F) (hn : 12 ≤ Fintype.card I)
    (r : ℕ) (hr : r ≤ Fintype.card I) :
    |uniform r (free F) - Real.exp (-mean (Fintype.card I) r F.card)| ≤
      err (Fintype.card I) r := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hq := (packing_count F hf).trans (Nat.choose_le_pow _ 3)
  obtain ⟨h1,h2⟩ := mean_error (Fintype.card I) r F.card hn (by omega)
  exact (abs_sub_le _ _ _).trans (add_le_add (uniform_avoidance hf r hr)
    ((exp_compare (by unfold approxMean; positivity) (sub_nonneg.mp h1)).trans h2))

def rateConst (C : ℝ) := C^2 + 4*C^7 + 13*C^4

theorem err_le {n r : ℕ} {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C)
    (hn : (n : ℝ) = x^4) (hr : (r:ℝ) ≤ C*x) : err n r ≤ rateConst C / x := by
  have hx0 : 0 < x := by linarith
  have hc : (r.choose 4 : ℝ) ≤ (C*x)^4 :=
    le_trans (by exact_mod_cast Nat.choose_le_pow r 4 : (r.choose 4 : ℝ) ≤ (r:ℝ)^4)
      (by gcongr)
  rw [err,drawError,hn]
  calc
    _ ≤ (C*x)^2 * (x^4)⁻¹ + (C*x)^4 * (4*(C*x)^3 + 1) * ((x^4)⁻¹)^2 +
        12*(C*x)^4/(x^4)^2 := by gcongr
    _ = C^2 / x^2 + 4*C^7/x + 13*C^4/x^4 := by field_simp; ring
    _ ≤ C^2/x + 4*C^7/x + 13*C^4/x := by
      have h2 : x ≤ x^2 := by nlinarith
      have h4 : x ≤ x^4 := h2.trans (by nlinarith [sq_nonneg (x^2-1)])
      gcongr
    _ = _ := by unfold rateConst; ring

theorem err_tendsto {n r : ℕ → ℕ} {x : ℕ → ℝ} {C : ℝ}
    (hx : Tendsto x atTop atTop) (hC : 0 ≤ C)
    (hn : ∀ᶠ k in atTop, (n k : ℝ) = (x k)^4)
    (hr : ∀ᶠ k in atTop, (r k : ℝ) ≤ C*x k) :
    Tendsto (fun k => err (n k) (r k)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop hx (a := rateConst C))
  · exact Eventually.of_forall fun k => by unfold err drawError; positivity
  · filter_upwards [hx.eventually (eventually_ge_atTop 1),hn,hr] with k h1 h2 h3
    exact err_le h1 hC h2 h3

end WholeLines.Draw
