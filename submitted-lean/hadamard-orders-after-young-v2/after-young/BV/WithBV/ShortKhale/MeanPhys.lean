/- Source: claude-short-khale, WithBV/ShortKhale/MeanPhys.lean. -/
import WithBV.ShortKhale.MeanBounds

/-!
# The mean square of `Fq` in physical space

`Fq(u) = Σ_q c_q gt(u - log q) - κ (βc ⋆ gt)(u)` vanishes outside an interval
of length at most `2`, and is bounded there because only `O(R)` of the `q`
are within `R/T` of `u` in log scale. This replaces the mean value theorem
for the large prime polynomial `B`.
-/

open Real Complex Finset MeasureTheory

noncomputable section

namespace ShortKhale

variable {T : ℝ} {φ b : ℝ → ℝ}

/-- Integers in `[A, B]`, `0 ≤ A ≤ B`: at most `B - A + 1`. -/
lemma card_filter_Icc_le (s : Finset ℕ) (A B : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) :
    ((s.filter fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B).card : ℝ) ≤ B - A + 1 := by
  have hsub : s.filter (fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B) ⊆ Icc ⌈A⌉₊ ⌊B⌋₊ := by
    intro q hq
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : ((s.filter fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B).card : ℝ) ≤
      ((⌊B⌋₊ + 1 - ⌈A⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
  refine hc'.trans ?_
  have hf : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (hA.trans hAB)
  have hcA : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  rcases le_or_gt ⌈A⌉₊ (⌊B⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h.le]; simp; linarith

section
variable (h : Std T φ b)
include h

variable {Rq : Finset ℕ} {cq : ℕ → ℂ} {κ : ℂ}

omit h in
lemma Hc_apply (u : ℝ) : Hc T φ b u = ∫ t, βc T b t * gt T φ (u - t) := by
  simp [Hc, MeasureTheory.convolution_def]

lemma Hc_bound {Bb R : ℝ} (hBb : ∀ y, |b y| ≤ Bb) (hR : ∀ s, R < |s| → φ s = 0) (hRT : R ≤ T)
    (u : ℝ) : ‖Hc T φ b u‖ ≤ Bb * (3 * (∫ s, |φ s|) / T) := by
  rw [Hc_apply]
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb 0)
  have hgi : Integrable (fun t => ‖gt T φ (u - t)‖) :=
    ((integrable_of_cd (gt_contDiff (T := T) h.hφ) (gt_hcs h.hT h.hφc)).comp_sub_left u).norm
  calc ‖∫ t, βc T b t * gt T φ (u - t)‖ ≤ ∫ t, ‖βc T b t * gt T φ (u - t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, Bb * ‖gt T φ (u - t)‖ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hgi.const_mul Bb) (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul]
        have : ‖βc T b t‖ ≤ Bb := by
          simp only [βc, Complex.norm_real, Real.norm_eq_abs]; exact hBb _
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = Bb * ∫ t, ‖gt T φ t‖ := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun t => ‖gt T φ t‖)]
    _ ≤ Bb * (3 * (∫ s, |φ s|) / T) := mul_le_mul_of_nonneg_left (gt_l1 h hR hRT) hBb0

lemma Hc_eq_zero {R : ℝ} (hR : ∀ s, R < |s| → φ s = 0) (u : ℝ)
    (hu : u ∉ Set.Icc (Real.log (T / 10) - R / T) (Real.log (T / 3) + R / T)) :
    Hc T φ b u = 0 := by
  rw [Hc_apply]
  have hT := h.hT
  have hz : ∀ t, βc T b t * gt T φ (u - t) = 0 := by
    intro t
    by_cases ht : t ∈ Set.Icc (Real.log (T / 10)) (Real.log (T / 3))
    · have : R / T < |u - t| := by
        by_contra hc; push Not at hc
        apply hu
        rw [abs_le] at hc
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [gt_eq_zero hT hR this, mul_zero]
    · rw [βc_eq_zero hT h.hbs ht, zero_mul]
  simp [hz]

lemma gt_bound {Φ R : ℝ} (hΦ : ∀ s, |φ s| ≤ Φ) (hR : ∀ s, R < |s| → φ s = 0) (hRT : R ≤ T)
    (w : ℝ) : ‖gt T φ w‖ ≤ 3 * Φ := by
  rw [gt, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  by_cases hz : φ (-(T * w)) = 0
  · simp [hz]; linarith [(abs_nonneg _).trans (hΦ 0)]
  · have : |T * w| ≤ R := by
      by_contra hc; push Not at hc; exact hz (hR _ (by rwa [abs_neg]))
    have := exp_neg_le hRT h.hT this
    have := hΦ (-(T * w))
    nlinarith [abs_nonneg (φ (-(T * w))), Real.exp_pos (-w)]

/-- Pointwise bound for `Dq` when the coefficients live on `(T/10, T/3)`. -/
lemma Dq_bound {Φ R Cc : ℝ} (hΦ : ∀ s, |φ s| ≤ Φ) (hR : ∀ s, R < |s| → φ s = 0)
    (hR0 : 0 < R) (h4R : 4 * R ≤ T) (hCc : 0 ≤ Cc)
    (hcq : ∀ q ∈ Rq, ‖cq q‖ ≤ Cc) (hcs : ∀ q ∈ Rq, cq q ≠ 0 → T / 10 < (q : ℝ) ∧ (q : ℝ) < T / 3) (u : ℝ) :
    ‖Dq T φ Rq cq u‖ ≤ Cc * (3 * Φ) * (2 * R + 1) := by
  have hT := h.hT
  have hRT : R ≤ T := by linarith
  have hΦ0 : 0 ≤ Φ := (abs_nonneg _).trans (hΦ 0)
  have hCc0 : ∀ q ∈ Rq, 0 ≤ Cc := fun q hq => (norm_nonneg _).trans (hcq q hq)
  set A := Real.exp (u - R / T)
  set B := Real.exp (u + R / T)
  set S := Rq.filter fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B ∧ cq q ≠ 0
  -- terms outside `S` vanish
  have hterm : ∀ q ∈ Rq, ‖cq q * gt T φ (u - Real.log q)‖ ≤ if q ∈ S then Cc * (3 * Φ) else 0 := by
    intro q hq
    rw [norm_mul]
    split_ifs with hS
    · exact mul_le_mul (hcq q hq) (gt_bound h hΦ hR hRT _) (norm_nonneg _) (hCc0 q hq)
    · by_cases hc : cq q = 0
      · simp [hc]
      have hq0 : (0 : ℝ) < q := by linarith [(hcs q hq hc).1, div_pos hT (by norm_num : (0:ℝ) < 10)]
      have : R / T < |u - Real.log q| := by
        by_contra hc'; push Not at hc'
        apply hS
        rw [abs_le] at hc'
        refine mem_filter.mpr ⟨hq, ?_, ?_, hc⟩
        · rw [show (A : ℝ) = Real.exp (u - R / T) from rfl, ← Real.exp_log hq0]
          exact Real.exp_le_exp.mpr (by linarith)
        · rw [show (B : ℝ) = Real.exp (u + R / T) from rfl, ← Real.exp_log hq0]
          exact Real.exp_le_exp.mpr (by linarith)
      rw [gt_eq_zero hT hR this, norm_zero, mul_zero]
  have hsum : ‖Dq T φ Rq cq u‖ ≤ (S.card : ℝ) * (Cc * (3 * Φ)) := by
    unfold Dq
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter,
      inter_eq_right.mpr (filter_subset _ _)]
  have hcard : (S.card : ℝ) ≤ 2 * R + 1 := by
    rcases S.eq_empty_or_nonempty with hS | ⟨q, hqS⟩
    · rw [hS, card_empty]; push_cast; linarith
    obtain ⟨hq, hAq, -, hcq0⟩ := mem_filter.mp hqS
    have hAT : A < T / 3 := lt_of_le_of_lt hAq (hcs q hq hcq0).2
    have hA0 : 0 ≤ A := (Real.exp_pos _).le
    have hAB : A ≤ B := Real.exp_le_exp.mpr (by linarith [div_pos hR0 hT])
    have h1 : (S.card : ℝ) ≤ ((Rq.filter fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B).card : ℝ) := by
      exact_mod_cast card_le_card fun x hx => by
        obtain ⟨a, b', c', -⟩ := mem_filter.mp hx; exact mem_filter.mpr ⟨a, b', c'⟩
    refine h1.trans ((card_filter_Icc_le Rq A B hA0 hAB).trans ?_)
    -- B - A = A (e^{2R/T} - 1) ≤ (T/3) (4R/T)
    set x := 2 * R / T
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by rw [div_le_one hT]; linarith
    have hBA : B = A * Real.exp x := by
      rw [show B = Real.exp (u + R / T) from rfl, show A = Real.exp (u - R / T) from rfl,
        ← Real.exp_add]; congr 1; simp only [x]; ring
    have hex : Real.exp x ≤ 1 + 2 * x := by
      have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
      rw [abs_le] at this; nlinarith
    have : B - A ≤ (T / 3) * (2 * x) := by
      rw [hBA]; nlinarith
    have : (T / 3) * (2 * x) = 4 * R / 3 := by simp only [x]; field_simp; ring
    linarith
  calc ‖Dq T φ Rq cq u‖ ≤ (S.card : ℝ) * (Cc * (3 * Φ)) := hsum
    _ ≤ (2 * R + 1) * (Cc * (3 * Φ)) := by
        rcases Rq.eq_empty_or_nonempty with he | ⟨q0, hq0⟩
        · have : S = ∅ := by simp [S, he]
          rw [this, card_empty]; simp; positivity
        · exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hCc (by positivity))
    _ = Cc * (3 * Φ) * (2 * R + 1) := by ring

lemma Fq_eq_zero {R : ℝ} (hR : ∀ s, R < |s| → φ s = 0)
    (hcs : ∀ q ∈ Rq, cq q ≠ 0 → T / 10 < (q : ℝ) ∧ (q : ℝ) < T / 3) (u : ℝ)
    (hu : u ∉ Set.Icc (Real.log (T / 10) - R / T) (Real.log (T / 3) + R / T)) :
    Fq T φ b Rq cq κ u = 0 := by
  have hT := h.hT
  unfold Fq Dq
  rw [Hc_eq_zero h hR u hu, mul_zero, sub_zero]
  refine sum_eq_zero fun q hq => ?_
  by_cases hc : cq q = 0
  · simp [hc]
  obtain ⟨h1, h2⟩ := hcs q hq hc
  have hq0 : (0 : ℝ) < q := by linarith [div_pos hT (by norm_num : (0:ℝ) < 10)]
  have l1 : Real.log (T / 10) < Real.log q := Real.log_lt_log (by positivity) h1
  have l2 : Real.log q < Real.log (T / 3) := Real.log_lt_log hq0 h2
  have : R / T < |u - Real.log q| := by
    by_contra hc'; push Not at hc'
    apply hu; rw [abs_le] at hc'
    exact ⟨by linarith, by linarith⟩
  rw [gt_eq_zero hT hR this, mul_zero]

/-- The physical-space mean square of `Fq`. -/
lemma Fq_sq_le {Φ R Cc Bb : ℝ} (hΦ : ∀ s, |φ s| ≤ Φ) (hR : ∀ s, R < |s| → φ s = 0)
    (hR0 : 0 < R) (h4R : 4 * R ≤ T) (hCc : 0 ≤ Cc) (hBb : ∀ y, |b y| ≤ Bb) (hκ : ‖κ‖ ≤ 1)
    (hcq : ∀ q ∈ Rq, ‖cq q‖ ≤ Cc)
    (hcs : ∀ q ∈ Rq, cq q ≠ 0 → T / 10 < (q : ℝ) ∧ (q : ℝ) < T / 3) :
    ∫ u, ‖Fq T φ b Rq cq κ u‖ ^ 2 ≤
      2 * (Cc * (3 * Φ) * (2 * R + 1) + Bb * (3 * (∫ s, |φ s|) / T)) ^ 2 := by
  have hT := h.hT
  have hRT : R ≤ T := by linarith
  set M := Cc * (3 * Φ) * (2 * R + 1) + Bb * (3 * (∫ s, |φ s|) / T)
  set a := Real.log (T / 10) - R / T
  set c := Real.log (T / 3) + R / T
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb 0)
  have hpt : ∀ u, ‖Fq T φ b Rq cq κ u‖ ≤ M := by
    intro u
    unfold Fq
    calc ‖Dq T φ Rq cq u - κ * Hc T φ b u‖ ≤ ‖Dq T φ Rq cq u‖ + ‖κ‖ * ‖Hc T φ b u‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ Cc * (3 * Φ) * (2 * R + 1) + 1 * (Bb * (3 * (∫ s, |φ s|) / T)) := by
          gcongr
          · exact Dq_bound h hΦ hR hR0 h4R hCc hcq hcs u
          · exact Hc_bound h hBb hR hRT u
      _ = M := by ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hpt 0)
  have hac : c - a ≤ 2 := by
    have hlog : Real.log (T / 3) - Real.log (T / 10) = Real.log (10 / 3) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
    have hl : Real.log (10 / 3) ≤ 3 / 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (x := 3 / 2) (by norm_num)
      linarith
    have : R / T ≤ 1 / 4 := by rw [div_le_iff₀ hT]; linarith
    simp only [a, c]; linarith
  have hle : ∀ u, ‖Fq T φ b Rq cq κ u‖ ^ 2 ≤ Set.indicator (Set.Icc a c) (fun _ => M ^ 2) u := by
    intro u
    by_cases hu : u ∈ Set.Icc a c
    · rw [Set.indicator_of_mem hu]; exact pow_le_pow_left₀ (norm_nonneg _) (hpt u) 2
    · rw [Set.indicator_of_notMem hu, Fq_eq_zero h hR hcs u hu, norm_zero]; norm_num
  have hint : Integrable (Set.indicator (Set.Icc a c) (fun _ : ℝ => M ^ 2)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp) (by simp))
  calc ∫ u, ‖Fq T φ b Rq cq κ u‖ ^ 2 ≤ ∫ u, Set.indicator (Set.Icc a c) (fun _ => M ^ 2) u :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hint
          (Filter.Eventually.of_forall hle)
    _ = volume.real (Set.Icc a c) * M ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ 2 * M ^ 2 := by
        rw [Real.volume_real_Icc]
        have : max (c - a) 0 ≤ 2 := max_le hac (by norm_num)
        nlinarith [sq_nonneg M]

end

end ShortKhale
