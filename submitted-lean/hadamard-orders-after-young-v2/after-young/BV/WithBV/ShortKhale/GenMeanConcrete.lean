/- Source: claude-short-khale, WithBV/ShortKhale/GenMeanConcrete.lean. -/
import WithBV.ShortKhale.GenMeanFinal

/-!
# The concrete inputs of `J_bound` at the parameters of (short)
-/

open Real Complex Finset MeasureTheory FourierTransform Filter

noncomputable section

namespace ShortKhale.Gen

open Review.Almost (lam)

lemma Y_pos (X : ℝ) : 0 < Y X := Real.exp_pos _

/-- `|P| ≤ (log X)^2`. -/
lemma Pd_bound (X : ℝ) (a : ℕ → ℝ) (α β : ℝ) (hα : 7 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 7.1) (hY : 1 ≤ Y X)
    (ha0 : ∀ L, 0 ≤ a L) (haX : ∀ L, a L ≤ Real.log X ^ 2)
    (hsupp : ∀ L, a L ≠ 0 → α * Y X ≤ L ∧ (L : ℝ) ≤ β * Y X) (ξ : ℝ) :
    ‖Pd X a ξ‖ ≤ Real.log X ^ 2 := by
  have hY0 := Y_pos X
  set s := (RL X).filter fun L : ℕ => α * Y X ≤ (L : ℝ) ∧ (L : ℝ) ≤ β * Y X
  have h1 : ‖Pd X a ξ‖ ≤ ∑ L ∈ RL X, a L / L := by
    refine (norm_dpoly_le _ _ _ ξ).trans (le_of_eq (sum_congr rfl fun L _ => ?_))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ha0 L) (by positivity))]
  have h2 : ∑ L ∈ RL X, a L / L ≤ ∑ L ∈ s, Real.log X ^ 2 / (α * Y X) := by
    rw [← sum_filter_of_ne (p := fun L : ℕ => α * Y X ≤ (L : ℝ) ∧ (L : ℝ) ≤ β * Y X)
      (fun L _ hL => hsupp L (by intro h; simp [h] at hL))]
    refine sum_le_sum fun L hL => ?_
    obtain ⟨-, h1, -⟩ := mem_filter.mp hL
    have hL0 : 0 < (L : ℝ) := lt_of_lt_of_le (by positivity) h1
    calc a L / L ≤ Real.log X ^ 2 / L := div_le_div_of_nonneg_right (haX L) hL0.le
      _ ≤ Real.log X ^ 2 / (α * Y X) := div_le_div_of_nonneg_left (by positivity) (by positivity) h1
  have h3 : (s.card : ℝ) ≤ β * Y X - α * Y X + 1 :=
    card_filter_Icc_le _ _ _ (by positivity) (by nlinarith)
  rw [sum_const, nsmul_eq_mul] at h2
  have h4 : (s.card : ℝ) * (Real.log X ^ 2 / (α * Y X)) ≤ Real.log X ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : (s.card : ℝ) ≤ α * Y X := by nlinarith
    nlinarith [sq_nonneg (Real.log X)]
  linarith

/-- The coefficients `c_q`: support and size. -/
lemma cq_support (b : ℝ → ℝ) (X : ℝ) (hT : 0 < Q X) (hbs : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3))
    (q : ℕ) (h : cq b X q ≠ 0) : Q X / 10 < (q : ℝ) ∧ (q : ℝ) < Q X / 3 := by
  have hb : b (q / Q X) ≠ 0 := by
    intro hb; apply h; simp [cq, hb]
  have := hbs hb
  rw [Set.mem_Ioo, lt_div_iff₀ hT, div_lt_iff₀ hT] at this
  constructor <;> linarith [this.1, this.2]

lemma cq_bound (b : ℝ → ℝ) (X : ℝ) (hT : 1 < Q X) (hbs : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3))
    {Bb : ℝ} (hBb : ∀ y, |b y| ≤ Bb) (q : ℕ) :
    ‖cq b X q‖ ≤ 10 * Bb * Real.log (Q X) / Q X := by
  have hT0 : 0 < Q X := by linarith
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb 0)
  have hlT : 0 ≤ Real.log (Q X) := Real.log_nonneg hT.le
  by_cases hc : cq b X q = 0
  · rw [hc, norm_zero]; positivity
  obtain ⟨h1, h2⟩ := cq_support b X hT0 hbs q hc
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) h1
  simp only [cq, Complex.norm_real, Real.norm_eq_abs]
  have hlam : 0 ≤ lam q ∧ lam q ≤ Real.log (Q X) := by
    unfold lam
    split_ifs with hp
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.one_lt.le
      exact ⟨Real.log_nonneg hq1, Real.log_le_log hq0 (by linarith)⟩
    · exact ⟨le_refl 0, hlT⟩
  rw [abs_div, abs_mul, abs_of_nonneg hlam.1, abs_of_pos hq0]
  have hb' := hBb (q / Q X)
  calc lam q * |b (q / Q X)| / q ≤ Real.log (Q X) * Bb / (Q X / 10) := by
        apply div_le_div₀ (by positivity) (mul_le_mul hlam.2 hb' (abs_nonneg _) hlT)
          (by positivity) h1.le
    _ = 10 * Bb * Real.log (Q X) / Q X := by field_simp

lemma κd_norm (d : ℕ) (hd : 1 ≤ d) : ‖κd d‖ ≤ 1 := by
  have : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [κd, norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ this

lemma βc_l1 {T : ℝ} {b : ℝ → ℝ} (hT : 0 < T) (hbs : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3))
    {Bb : ℝ} (hBb : ∀ y, |b y| ≤ Bb) : ∫ v, ‖βc T b v‖ ≤ 2 * Bb := by
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb 0)
  set I := Set.Icc (Real.log (T / 10)) (Real.log (T / 3))
  have hle : ∀ v, ‖βc T b v‖ ≤ Set.indicator I (fun _ => Bb) v := by
    intro v
    by_cases hv : v ∈ I
    · rw [Set.indicator_of_mem hv]; simp only [βc, Complex.norm_real, Real.norm_eq_abs]; exact hBb _
    · rw [Set.indicator_of_notMem hv, βc_eq_zero hT hbs hv, norm_zero]
  have hint : Integrable (Set.indicator I (fun _ : ℝ => Bb)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp) (by simp))
  calc ∫ v, ‖βc T b v‖ ≤ ∫ v, Set.indicator I (fun _ => Bb) v :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
          (Filter.Eventually.of_forall hle)
    _ = volume.real I * Bb := by rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ 2 * Bb := by
        rw [Real.volume_real_Icc]
        have hlog : Real.log (T / 3) - Real.log (T / 10) = Real.log (10 / 3) := by
          rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
        have hl : Real.log (10 / 3) ≤ 2 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num); linarith
        have : max (Real.log (T / 3) - Real.log (T / 10)) 0 ≤ 2 := max_le (by linarith) (by norm_num)
        nlinarith

/-- A bound for `B - B_0` at every frequency. -/
lemma Bdiff_bound (b : ℝ → ℝ) (X : ℝ) (d r : ℕ) (hd : 1 ≤ d) (hT : 3 ≤ Q X)
    (hbs : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3)) {Bb : ℝ} (hBb : ∀ y, |b y| ≤ Bb)
    (ξ : ℝ) :
    ‖Bsum b X d r (2 * π * ξ) - B0 b X d (2 * π * ξ)‖ ≤ 10 * Bb * Real.log (Q X) + 2 * Bb := by
  have hT0 : 0 < Q X := by linarith
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb 0)
  rw [← sum_cq_ph, ← B0_eq b X d hT0 hbs]
  have h1 : ‖∑ q ∈ Rq X d r, cq b X q * ph (Real.log q) ξ‖ ≤
      ((Rq X d r).card : ℝ) * (10 * Bb * Real.log (Q X) / Q X) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun q _ => ?_
    rw [norm_mul, show ‖ph (Real.log q) ξ‖ = 1 by rw [ph, Complex.norm_exp_ofReal_mul_I], mul_one]
    exact cq_bound b X (by linarith) hbs hBb q
  have hcard : ((Rq X d r).card : ℝ) ≤ Q X / 3 + 1 := by
    have : (Rq X d r).card ≤ ⌊Q X / 3⌋₊ + 1 := by
      unfold Rq; exact (card_filter_le _ _).trans (by simp)
    have h2 : (⌊Q X / 3⌋₊ : ℝ) ≤ Q X / 3 := Nat.floor_le (by positivity)
    calc ((Rq X d r).card : ℝ) ≤ ((⌊Q X / 3⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ Q X / 3 + 1 := by push_cast; linarith
  have h2 : ‖κd d * 𝓕 (βc (Q X) b) ξ‖ ≤ 2 * Bb := by
    rw [norm_mul]
    calc ‖κd d‖ * ‖𝓕 (βc (Q X) b) ξ‖ ≤ 1 * (2 * Bb) :=
          mul_le_mul (κd_norm d hd) ((norm_fourier_le _ ξ).trans (βc_l1 hT0 hbs hBb))
            (norm_nonneg _) (by norm_num)
      _ = 2 * Bb := one_mul _
  have hlT : 0 ≤ Real.log (Q X) := Real.log_nonneg (by linarith)
  have h3 : ((Rq X d r).card : ℝ) * (10 * Bb * Real.log (Q X) / Q X) ≤ 10 * Bb * Real.log (Q X) := by
    have hc0 : 0 ≤ 10 * Bb * Real.log (Q X) / Q X := by positivity
    calc ((Rq X d r).card : ℝ) * (10 * Bb * Real.log (Q X) / Q X)
        ≤ (Q X / 3 + 1) * (10 * Bb * Real.log (Q X) / Q X) := mul_le_mul_of_nonneg_right hcard hc0
      _ ≤ Q X * (10 * Bb * Real.log (Q X) / Q X) := mul_le_mul_of_nonneg_right (by linarith) hc0
      _ = 10 * Bb * Real.log (Q X) := by field_simp
  calc _ ≤ ‖∑ q ∈ Rq X d r, cq b X q * ph (Real.log q) ξ‖ + ‖κd d * 𝓕 (βc (Q X) b) ξ‖ :=
        norm_sub_le _ _
    _ ≤ _ := by linarith

/-- The cutoff `b` equals one where the main term needs it. -/
lemma b_one (b : ℝ → ℝ) (hb1 : ∀ y ∈ Set.Icc (0.13 : ℝ) 0.30, b y = 1) (X : ℝ) (α β R : ℝ)
    (hα : 7 ≤ α) (hβ : β ≤ 7.1) (hX : 0 < X) (hR0 : 0 < R) (h25 : 25 * R ≤ Q X)
    (t : ℝ) (ht : t ∈ Set.Icc (X : ℝ) (2 * X)) (L : ℕ) (hL : α * Y X ≤ L ∧ (L : ℝ) ≤ β * Y X)
    (v : ℝ) (hv : |Real.log t - Real.log L - v| ≤ R / Q X) : b (Real.exp v / Q X) = 1 := by
  have hY := Y_pos X
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hT : 0 < Q X := by unfold Q; positivity
  have ht0 : 0 < t := lt_of_lt_of_le hX' ht.1
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL.1
  set w := Real.log t - Real.log L - v
  have hw : |w| ≤ 0.04 := hv.trans (by rw [div_le_iff₀ hT]; linarith)
  have hev : Real.exp v = t / L * Real.exp (-w) := by
    rw [show v = Real.log t - Real.log L + -w by simp only [w]; ring, Real.exp_add, Real.exp_sub,
      Real.exp_log ht0, Real.exp_log hL0]
  have hQ : Q X = X / Y X := rfl
  have hval : Real.exp v / Q X = (t / X) * (Y X / L) * Real.exp (-w) := by
    rw [hev, hQ]; field_simp
  have hw' := abs_le.mp hw
  have he1 : 0.96 ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
  have he2 : Real.exp (-w) ≤ 1.0416 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -w) (by rw [abs_neg]; linarith)
    rw [abs_le] at this
    nlinarith
  have ht1 : 1 ≤ t / X := by rw [le_div_iff₀ hX']; linarith [ht.1]
  have ht2 : t / X ≤ 2 := by rw [div_le_iff₀ hX']; linarith [ht.2]
  have hL1 : 1 / 7.1 ≤ Y X / L := by
    rw [div_le_div_iff₀ (by norm_num) hL0]; nlinarith [hL.2]
  have hL2 : Y X / L ≤ 1 / 7 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith [hL.1]
  apply hb1
  rw [hval]
  constructor
  · have : (1 : ℝ) * (1 / 7.1) * 0.96 ≤ t / X * (Y X / L) * Real.exp (-w) := by
      apply mul_le_mul (mul_le_mul ht1 hL1 (by norm_num) (by linarith)) he1 (by norm_num)
        (by positivity)
    norm_num at this ⊢; linarith
  · have : t / X * (Y X / L) * Real.exp (-w) ≤ 2 * (1 / 7) * 1.0416 := by
      apply mul_le_mul (mul_le_mul ht2 hL2 (by positivity) (by norm_num)) he2 (by positivity)
        (by norm_num)
    norm_num at this ⊢; linarith

end ShortKhale.Gen
