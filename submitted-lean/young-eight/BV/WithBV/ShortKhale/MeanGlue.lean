/- Source: claude-short-khale, WithBV/ShortKhale/MeanGlue.lean. -/
import WithBV.ShortKhale.MeanPhys
import WithBV.ShortKhale.MeanMV
import WithBV.ShortKhale.Interface

/-!
# Connecting `Skern`, `Mkern`, `Bsum`, `B0` with the Fourier model

For the parameters of (short): `T = Q X`, the `q`-range and `L`-range of
`Review.Almost.Skern`, `c_q = λ(q) b(q/T)/q`, `a'_L = a_L/L`, `κ = φ(d)⁻¹`.
-/

open Real Complex Finset MeasureTheory FourierTransform

noncomputable section

namespace ShortKhale

open Review.Almost

open Classical in
/-- The `q`-range of `Skern`. -/
def Rq (X d r : ℕ) : Finset ℕ := (range (⌊Q X / 3⌋₊ + 1)).filter (fun q => q % d = r % d)

/-- The `L`-range of `Skern`. -/
def RL (X : ℕ) : Finset ℕ := range (⌊7.1 * Y X⌋₊ + 1)

def cq (b : ℝ → ℝ) (X : ℕ) (q : ℕ) : ℂ := ((lam q * b (q / Q X) / q : ℝ) : ℂ)

def aL (a : ℕ → ℝ) (L : ℕ) : ℂ := ((a L / L : ℝ) : ℂ)

def κd (d : ℕ) : ℂ := ((d.totient : ℂ))⁻¹

/-- The model `FF` at the parameters of (short). -/
def FFs (b φ : ℝ → ℝ) (X d r : ℕ) (a : ℕ → ℝ) : ℝ → ℂ :=
  FF (Q X) φ b (Rq X d r) (cq b X) (κd d) (RL X) (aL a)

lemma lam_zero : lam 0 = 0 := by simp [lam]

lemma lam_pos_of_ne {q : ℕ} (h : lam q ≠ 0) : 0 < q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact absurd lam_zero h
  · exact hq

/-! ### `Bsum` and `B0` from the Fourier side -/

lemma ph_eq_cpow {n : ℕ} (hn : 0 < n) (ξ : ℝ) :
    ph (Real.log n) ξ = (n : ℂ) ^ (-((2 * π * ξ : ℝ) * I)) := by
  rw [ph, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (by positivity)]
  congr 1; push_cast; ring

lemma sum_cq_ph (b : ℝ → ℝ) (X d r : ℕ) (ξ : ℝ) :
    ∑ q ∈ Rq X d r, cq b X q * ph (Real.log q) ξ = Bsum b X d r (2 * π * ξ) := by
  unfold Bsum
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : lam q = 0
  · simp [cq, hq]
  have hq0 := lam_pos_of_ne hq
  have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  rw [ph_eq_cpow hq0, cq, show (-(1 + ((2 * π * ξ : ℝ) : ℂ) * I)) =
    -1 + -(((2 * π * ξ : ℝ) : ℂ) * I) by ring, Complex.cpow_add _ _ hq0', Complex.cpow_neg_one]
  push_cast
  field_simp

lemma B0_eq (b : ℝ → ℝ) (X d : ℕ) (hT : 0 < Q X) (hbs : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3))
    (ξ : ℝ) : κd d * 𝓕 (βc (Q X) b) ξ = B0 b X d (2 * π * ξ) := by
  set T := Q X
  unfold B0 κd
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul]
  set a0 := Real.log (T / 10) - 1
  -- the integrand vanishes below `a0`
  have hβ : ∀ v, v ∉ Set.Ioi a0 → βc T b v = 0 := by
    intro v hv
    apply βc_eq_zero hT hbs
    intro h; exact hv (by simp only [Set.mem_Ioi, a0]; linarith [h.1])
  have h1 : ∫ v, Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * I) • βc T b v =
      ∫ v in Set.Ioi a0, Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * I) • βc T b v := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext v
    by_cases hv : v ∈ Set.Ioi a0
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv, hβ v hv, smul_zero]
  set g : ℝ → ℂ := fun y => ((b (y / T) : ℝ) : ℂ) * (y : ℂ) ^ (-(1 + ((2 * π * ξ : ℝ) : ℂ) * I))
  have h2 : ∫ v in Set.Ioi a0, Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * I) • βc T b v =
      ∫ v in Set.Ioi a0, Real.exp v • g (Real.exp v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [g, βc, smul_eq_mul, Complex.real_smul]
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    rw [mul_left_comm, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast; ring
  rw [h1, h2, integral_comp_exp_Ioi g a0]
  -- `g` vanishes on `(0, exp a0]`
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1; ext y
  by_cases hy : y ∈ Set.Ioi (Real.exp a0)
  · have hy0 : y ∈ Set.Ioi (0 : ℝ) := lt_trans (Real.exp_pos _) hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy0]
  · rw [Set.indicator_of_notMem hy]
    by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy0]
      have : b (y / T) = 0 := by
        by_contra hb
        have := hbs hb
        simp only [Set.mem_Ioi, not_lt] at hy
        have h3 : Real.exp a0 < T / 10 := by
          rw [Real.exp_sub, Real.exp_log (by positivity)]
          have := Real.exp_one_gt_d9
          rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith
        have := this.1
        rw [lt_div_iff₀ hT] at this
        linarith
      simp [this]
    · rw [Set.indicator_of_notMem hy0]

/-! ### `Skern / t` and `Mkern / t` as `FFs (log t)` -/

lemma term_eq (b φ : ℝ → ℝ) (X : ℕ) (a : ℕ → ℝ) (L q : ℕ) (t : ℝ) (ht : 0 < t)
    (haL : a L ≠ 0 → 0 < L) :
    (((a L * lam q * b (q / Q X) * φ (Q X * Real.log (L * q / t))) / t : ℝ) : ℂ) =
      aL a L * (cq b X q * gt (Q X) φ (Real.log t - Real.log L - Real.log q)) := by
  by_cases ha : a L = 0
  · simp [ha, aL]
  by_cases hq : lam q = 0
  · simp [hq, cq]
  have hL := haL ha
  have hq0 := lam_pos_of_ne hq
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  simp only [aL, cq, gt]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have e1 : -(Q X * (Real.log t - Real.log L - Real.log q)) = Q X * Real.log (L * q / t) := by
    rw [Real.log_div (by positivity) ht.ne', Real.log_mul hL'.ne' hq'.ne']; ring
  have e2 : Real.exp (-(Real.log t - Real.log L - Real.log q)) = L * q / t := by
    rw [show -(Real.log t - Real.log L - Real.log q) = Real.log L + Real.log q - Real.log t by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log hL', Real.exp_log hq', Real.exp_log ht]
  rw [e1, e2]
  field_simp

lemma skern_eq (b φ : ℝ → ℝ) (X d r : ℕ) (a : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (haL : ∀ L, a L ≠ 0 → 0 < L) :
    ((Skern b φ X d r a t / t : ℝ) : ℂ) =
      ∑ L ∈ RL X, aL a L * Dq (Q X) φ (Rq X d r) (cq b X) (Real.log t - Real.log L) := by
  unfold Skern Dq
  rw [sum_div, Complex.ofReal_sum]
  refine sum_congr rfl fun L _ => ?_
  rw [sum_div, Complex.ofReal_sum, mul_sum]
  refine sum_congr (by rfl) fun q _ => ?_
  rw [term_eq b φ X a L q t ht (haL L)]

lemma Hc_const {T : ℝ} {φ b : ℝ → ℝ} (h : Std T φ b) {R : ℝ} (hR : ∀ s, R < |s| → φ s = 0) (u : ℝ)
    (hu : ∀ v, |u - v| ≤ R / T → b (Real.exp v / T) = 1) :
    Hc T φ b u = (((∫ s, φ s * Real.exp (s / T)) / T : ℝ) : ℂ) := by
  have hT := h.hT
  rw [Hc_apply]
  have h1 : ∀ v, βc T b v * gt T φ (u - v) = gt T φ (u - v) := by
    intro v
    by_cases hv : |u - v| ≤ R / T
    · simp [βc, hu v hv]
    · push Not at hv; simp [gt_eq_zero hT hR hv]
  simp_rw [h1]
  rw [integral_sub_left_eq_self (gt T φ) volume u]
  simp only [gt]
  rw [integral_complex_ofReal]
  congr 1
  have := integral_comp_negmul (T := T) (fun s => φ s * Real.exp (s / T)) hT
  rw [← this]
  congr 1; ext w
  congr 2
  field_simp

/-- The main term: `Mkern / t` is the convolution part of `FFs (log t)`. -/
lemma mkern_eq (b φ : ℝ → ℝ) (X d : ℕ) (a : ℕ → ℝ) (h : Std (Q X) φ b) {R : ℝ}
    (hR : ∀ s, R < |s| → φ s = 0) (t : ℝ) (ht : 0 < t) (hL0 : ∀ L, a L ≠ 0 → 0 < L)
    (hu : ∀ L, a L ≠ 0 → ∀ v, |Real.log t - Real.log L - v| ≤ R / Q X →
      b (Real.exp v / Q X) = 1) :
    ((Mkern φ X d a t / t : ℝ) : ℂ) =
      ∑ L ∈ RL X, aL a L * (κd d * Hc (Q X) φ b (Real.log t - Real.log L)) := by
  have hT := h.hT
  unfold Mkern
  have e : ∀ L ∈ RL X, aL a L * (κd d * Hc (Q X) φ b (Real.log t - Real.log L)) =
      ((a L / L * ((d.totient : ℝ)⁻¹ * ((∫ s, φ s * Real.exp (s / Q X)) / Q X)) : ℝ) : ℂ) := by
    intro L _
    by_cases ha : a L = 0
    · simp [aL, ha]
    rw [Hc_const h hR _ (hu L ha), aL, κd]
    push_cast; ring
  rw [sum_congr rfl e, ← Complex.ofReal_sum]
  congr 1
  rw [← sum_mul]
  field_simp
  simp only [RL]; ring

/-- The model identity on `[X, 2X]`. -/
lemma kern_eq_FFs (b φ : ℝ → ℝ) (X d r : ℕ) (a : ℕ → ℝ) (h : Std (Q X) φ b) {R : ℝ}
    (hR : ∀ s, R < |s| → φ s = 0) (t : ℝ) (ht : 0 < t) (hL0 : ∀ L, a L ≠ 0 → 0 < L)
    (hu : ∀ L, a L ≠ 0 → ∀ v, |Real.log t - Real.log L - v| ≤ R / Q X →
      b (Real.exp v / Q X) = 1) :
    (((Skern b φ X d r a t - Mkern φ X d a t) / t : ℝ) : ℂ) = FFs b φ X d r a (Real.log t) := by
  rw [sub_div, Complex.ofReal_sub, skern_eq b φ X d r a t ht hL0,
    mkern_eq b φ X d a h hR t ht hL0 hu, ← sum_sub_distrib]
  unfold FFs FF Fq
  refine sum_congr rfl fun L _ => ?_
  ring

/-! ### Change of variables `t = e^u` -/

lemma cov_bound (f : ℝ → ℝ) (F : ℝ → ℂ) (X : ℝ) (hX : 0 < X)
    (hint : Integrable (fun u => ‖F u‖ ^ 2))
    (hf : ∀ t ∈ Set.Icc X (2 * X), f t = t * ‖F (Real.log t)‖ ^ 2) :
    ∫ t in Set.Icc X (2 * X), f t ≤ 4 * X ^ 2 * ∫ u, ‖F u‖ ^ 2 := by
  set a0 := Real.log X - 1
  have ha0 : Real.exp a0 < X := by
    rw [Real.exp_sub, Real.exp_log hX, div_lt_iff₀ (Real.exp_pos 1)]
    have := Real.exp_one_gt_d9; nlinarith
  set g : ℝ → ℝ := Set.indicator (Set.Icc X (2 * X)) f
  have h1 : ∫ t in Set.Icc X (2 * X), f t = ∫ y in Set.Ioi (Real.exp a0), g y := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
    congr 1; ext y
    by_cases hy : y ∈ Set.Icc X (2 * X)
    · have : y ∈ Set.Ioi (Real.exp a0) := lt_of_lt_of_le ha0 hy.1
      rw [Set.indicator_of_mem this]
    · rw [Set.indicator_of_notMem hy]
      by_cases hy' : y ∈ Set.Ioi (Real.exp a0)
      · rw [Set.indicator_of_mem hy']; simp [g, hy]
      · rw [Set.indicator_of_notMem hy']
  rw [h1, ← integral_comp_exp_Ioi g a0, ← integral_indicator measurableSet_Ioi,
    ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hint.const_mul _) (Filter.Eventually.of_forall fun u => ?_)
  · refine Filter.Eventually.of_forall fun u => ?_
    simp only [Set.indicator, g, smul_eq_mul]
    split_ifs with h1 h2
    · rw [hf _ h2]; positivity
    · simp
    · simp
  · simp only [Set.indicator, g, smul_eq_mul]
    split_ifs with h1 h2
    · rw [hf _ h2, Real.log_exp]
      have : Real.exp u ≤ 2 * X := h2.2
      have h0 : 0 ≤ Real.exp u := (Real.exp_pos u).le
      have : Real.exp u * Real.exp u ≤ (2 * X) * (2 * X) := mul_le_mul this this h0 (by linarith)
      nlinarith [sq_nonneg ‖F u‖]
    · rw [mul_zero]; positivity
    · positivity

end ShortKhale
