/- Source: claude-lean-analytic, Young/Explicit3/Assembly.lean. -/
/-
Appendix A assembled with abstract conditions on the parameters: the number of pairs in
`RM.pairSet Y` times `(log M)³` is at least `(9/16)·#box` minus the major-arc, model-tail and
minor-arc errors.
-/
import WithBV.Explicit3.Minor

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov Young.Linear Young.Explicit3.RM

namespace Young.Explicit3

noncomputable section

/-- The intervals of Appendix A: `p₁ ∈ (lo₁, hi₁]` is `2u - 1` with `u ∈ [Y, 2Y]`, and
`p₂ ∈ (lo₂, hi₂]` is `2v - 1` with `v ∈ [2Y, 3Y]`. -/
def lo1 (Y : ℝ) : ℕ := 2 * ⌈Y⌉₊ - 2
def hi1 (Y : ℝ) : ℕ := 2 * ⌊2 * Y⌋₊ - 1
def lo2 (Y : ℝ) : ℕ := 2 * ⌈2 * Y⌉₊ - 2
def hi2 (Y : ℝ) : ℕ := 2 * ⌊3 * Y⌋₊ - 1

theorem box_facts {Y : ℝ} (hY : 7 ≤ Y) :
    2 * Y - 2 ≤ (lo1 Y : ℝ) ∧ (lo1 Y : ℝ) ≤ 2 * Y ∧ 4 * Y - 3 ≤ (hi1 Y : ℝ) ∧ (hi1 Y : ℝ) ≤ 4 * Y - 1 ∧
      4 * Y - 2 ≤ (lo2 Y : ℝ) ∧ (lo2 Y : ℝ) ≤ 4 * Y ∧ 6 * Y - 3 ≤ (hi2 Y : ℝ) ∧
      (hi2 Y : ℝ) ≤ 6 * Y - 1 ∧ lo1 Y ≤ hi1 Y ∧ lo2 Y ≤ hi2 Y ∧ 2 ≤ lo1 Y ∧ 2 ≤ lo2 Y := by
  have c1 := Nat.le_ceil Y
  have c1' := Nat.ceil_lt_add_one (show 0 ≤ Y by linarith)
  have c2 := Nat.le_ceil (2 * Y)
  have c2' := Nat.ceil_lt_add_one (show 0 ≤ 2 * Y by linarith)
  have f2 := Nat.floor_le (show 0 ≤ 2 * Y by linarith)
  have f2' := Nat.lt_floor_add_one (2 * Y)
  have f3 := Nat.floor_le (show 0 ≤ 3 * Y by linarith)
  have f3' := Nat.lt_floor_add_one (3 * Y)
  have a1 : 7 ≤ ⌈Y⌉₊ := by exact_mod_cast (show (7 : ℝ) ≤ ⌈Y⌉₊ by linarith)
  have a2 : 14 ≤ ⌈2 * Y⌉₊ := by exact_mod_cast (show (14 : ℝ) ≤ ⌈2 * Y⌉₊ by linarith)
  have a3 : 13 ≤ ⌊2 * Y⌋₊ := by
    have h : 13 < ⌊2 * Y⌋₊ + 1 := by exact_mod_cast (show (13 : ℝ) < ⌊2 * Y⌋₊ + 1 by linarith)
    omega
  have a4 : 20 ≤ ⌊3 * Y⌋₊ := by
    have h : 20 < ⌊3 * Y⌋₊ + 1 := by exact_mod_cast (show (20 : ℝ) < ⌊3 * Y⌋₊ + 1 by linarith)
    omega
  have ceil_le : ⌈Y⌉₊ ≤ ⌊2 * Y⌋₊ := by
    have : (⌈Y⌉₊ : ℝ) < ⌊2 * Y⌋₊ + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have ceil_le2 : ⌈2 * Y⌉₊ ≤ ⌊3 * Y⌋₊ := by
    have : (⌈2 * Y⌉₊ : ℝ) < ⌊3 * Y⌋₊ + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  unfold lo1 hi1 lo2 hi2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega⟩ <;>
    push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * ⌈Y⌉₊), Nat.cast_sub (by omega : 1 ≤ 2 * ⌊2 * Y⌋₊),
      Nat.cast_sub (by omega : 2 ≤ 2 * ⌈2 * Y⌉₊), Nat.cast_sub (by omega : 1 ≤ 2 * ⌊3 * Y⌋₊)] <;>
    linarith

theorem integral_split_w (lo1 hi1 lo2 hi2 N : ℕ) (Y Q : ℝ) :
    (∫ α in (0 : ℝ)..1, Gw lo1 hi1 lo2 hi2 Y α) =
      (∫ α in majorArcs N Q, Gw lo1 hi1 lo2 hi2 Y α) +
      (∫ α in minorArcs N Q, Gw lo1 hi1 lo2 hi2 Y α) := by
  have hIcc : IntegrableOn (Gw lo1 hi1 lo2 hi2 Y) (Set.Icc (0 : ℝ) 1) :=
    (Gw_continuous _ _ _ _ _).integrableOn_Icc
  have hsub_maj : majorArcs N Q ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left
  have hsub_min : minorArcs N Q ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset
  have hunion : majorArcs N Q ∪ minorArcs N Q = Set.Icc (0 : ℝ) 1 :=
    Set.union_sdiff_cancel hsub_maj
  have hdisj : Disjoint (majorArcs N Q) (minorArcs N Q) := disjoint_sdiff_self_right
  calc (∫ α in (0 : ℝ)..1, Gw lo1 hi1 lo2 hi2 Y α)
      = ∫ α in Set.Icc (0 : ℝ) 1, Gw lo1 hi1 lo2 hi2 Y α := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = ∫ α in majorArcs N Q ∪ minorArcs N Q, Gw lo1 hi1 lo2 hi2 Y α := by rw [hunion]
    _ = _ := MeasureTheory.setIntegral_union hdisj (measurableSet_minorArcs N Q)
          (hIcc.mono_set hsub_maj) (hIcc.mono_set hsub_min)

/-- The squared mass `∑ log² p` of a prime sum over `(lo, hi]`. -/
def mass (lo hi : ℕ) : ℝ := ∑ p ∈ P1 lo hi, Real.log p ^ 2

/-- Appendix A with abstract conditions on the parameters. -/
theorem assembly (hB : BMOR12) (H : HelfgottWeak) {Y X0 E : ℝ} {N TR TP X : ℕ}
    (hY : 1.4e19 ≤ Y) (hNY : (N : ℝ) ≤ Y) (hYN : Y ≤ 2 * N)
    (hR : 4001 ≤ Real.log TR) (hRY : 2 * Real.log TR ≤ Real.log Y)
    (hRN : 2 * (TR : ℝ) ^ 3 < N) (hR6 : 6 ≤ TR)
    (hP : 4001 ≤ Real.log TP) (hPY : 2 * Real.log TP ≤ Real.log Y)
    (hX : 1 ≤ X) (hXY : 2 * ((2 * TP : ℕ) : ℝ) ^ 3 * (X : ℝ) ^ 2 < Y) (hXlo : (X : ℝ) ≤ Y)
    (hX0 : ∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ 4 * TR → x0 q' ≤ X0) (hX4 : x0 4 ≤ X0)
    (hE : ∀ L : ℕ, Y ≤ L → (L : ℝ) ≤ 32 * Y → EB L X0 ≤ E) :
    9 / 16 * (((hi1 Y - lo1 Y) * (hi2 Y - lo2 Y) : ℕ) : ℝ) -
        4 * (1 + Real.log TR) * (22 * ((((hi2 Y - lo2 Y : ℕ) : ℝ) + 32 * Y + 1) / (2 * (TR / N)))) -
        22 * ((TR : ℝ) ^ 2 * (2 * (TR / N) *
          (3 * (2 * (10 * (128 * (TR : ℝ)) ^ 2 * (2 + 2 * E))) * (45 * Y) ^ 2))) -
        (100000 * Y * (TR : ℝ) ^ (-(1 / 5) : ℝ) / 2 *
            (Real.exp 1 * (1 + Real.log TP) ^ 3 / Real.log (X + 1) * mass (lo1 Y) (hi1 Y) +
              Real.exp 1 * (1 + Real.log (2 * TP : ℕ)) ^ 3 / Real.log (X + 1) *
                mass (lo2 Y) (hi2 Y)) +
          100000 * Y * (TP : ℝ) ^ (-(1 / 5) : ℝ) / 2 * (mass (lo1 Y) (hi1 Y) + mass (lo2 Y) (hi2 Y))) ≤
      Real.log (hi1 Y + 2 * hi2 Y + 2 : ℕ) ^ 3 * ((pairSet Y).card : ℝ) := by
  have hY7 : 7 ≤ Y := by linarith
  have Y0 : 0 < Y := by linarith
  obtain ⟨l1a, l1b, h1a, h1b, l2a, l2b, h2a, h2b, le1, le2, two1, two2⟩ := box_facts hY7
  set Q : ℝ := (TR : ℝ) with hQdef
  have Q1 : 1 ≤ Q := by unfold Q; exact_mod_cast (by omega : 1 ≤ TR)
  have Q6 : 6 ≤ Q := by unfold Q; exact_mod_cast hR6
  have Npos : (0 : ℝ) < N := by have : (0 : ℝ) < 2 * (TR : ℝ) ^ 3 := by positivity
                                linarith
  set δ := Q / N
  have δ0 : 0 < δ := by positivity
  have δh : δ ≤ 1 / 2 := by
    unfold δ; rw [div_le_iff₀ Npos]
    have : Q * 1 ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ Q1) (by linarith)
    have : Q ^ 3 = Q * Q ^ 2 := by ring
    linarith
  set M := hi1 Y + 2 * hi2 Y + 2
  -- the box values and the bound on p₁ + 2p₂ + 2
  have hk : ∀ p1 ∈ P1 (lo1 Y) (hi1 Y), ∀ p2 ∈ P1 (lo2 Y) (hi2 Y),
      p1 + 2 * p2 + 2 ≤ ⌊32 * Y⌋₊ := by
    intro p1 hp1 p2 hp2
    have a := (mem_Ioc.mp (mem_filter.mp hp1).1).2
    have b := (mem_Ioc.mp (mem_filter.mp hp2).1).2
    apply Nat.le_floor
    have : (p1 : ℝ) ≤ hi1 Y := by exact_mod_cast a
    have : (p2 : ℝ) ≤ hi2 Y := by exact_mod_cast b
    push_cast; linarith
  have hbox : ∀ n1 ∈ Ioc (lo1 Y) (hi1 Y), ∀ n2 ∈ Ioc (lo2 Y) (hi2 Y),
      8 * Y ≤ ((n1 + 2 * n2 + 2 : ℕ) : ℝ) ∧ ((n1 + 2 * n2 + 2 : ℕ) : ℝ) ≤ 16 * Y := by
    intro n1 h1 n2 h2
    obtain ⟨a1, a2⟩ := mem_Ioc.mp h1
    obtain ⟨b1, b2⟩ := mem_Ioc.mp h2
    have : (lo1 Y : ℝ) + 1 ≤ n1 := by exact_mod_cast a1
    have : (n1 : ℝ) ≤ hi1 Y := by exact_mod_cast a2
    have : (lo2 Y : ℝ) + 1 ≤ n2 := by exact_mod_cast b1
    have : (n2 : ℝ) ≤ hi2 Y := by exact_mod_cast b2
    push_cast; constructor <;> linarith
  -- major arcs
  have approx : ∀ m : ℕ, 4 * Y - 1 < m → (m : ℝ) < 32 * Y →
      ArcHyp (lo1 Y) (hi1 Y) (lo2 Y) (hi2 Y) m N Q
        (2 * (10 * (128 * Q) ^ 2 * (2 + 2 * E))) (45 * Y) := by
    intro m hm1 hm2
    have m2 : 2 ≤ m := by
      have : (2 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    refine arcHyp_bmor hB hY7 hYN Q1 hX0 hX4 two1 le1 (by linarith) two2 le2 (by linarith) m2
      hm2.le ⟨hE _ (by linarith) (by linarith), hE _ (by linarith) (by linarith),
        hE _ (by linarith) (by linarith), hE _ (by linarith) (by linarith),
        hE _ (by linarith) (by linarith)⟩
  have E0 : 0 ≤ E := le_trans (EB_nonneg (le_trans (x0_pos 4).le hX4))
    (hE ⌈Y⌉₊ (Nat.le_ceil Y) (by have := Nat.ceil_lt_add_one Y0.le; linarith))
  have maj := major_weighted hY7 Q1 (by unfold Q; linarith) (by positivity) approx
  obtain ⟨s, hs, s1, s2⟩ := sing_series Q6
  rw [hs] at maj
  have full := model_full Y0 hbox
  have tail := model_tail (δ := δ) hY7 le1 le2 δ0 δh
  simp_rw [mul_sub] at tail
  rw [sum_sub_distrib, full] at tail
  -- minor arcs
  have mino := minor_bound H (lo1 := lo1 Y) (hi1 := hi1 Y) (lo2 := lo2 Y) (hi2 := hi2 Y)
    (N := N) (Q := Q) hY hR hRY hP hPY le_rfl
    (by unfold Q; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) Npos hNY)
    (by
      have : (TR : ℝ) ^ 2 ≤ (TR : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ TR := by exact_mod_cast (by omega : 1 ≤ TR)
        nlinarith
      linarith)
    hX hXY (by have : (X : ℝ) ≤ lo1 Y := by linarith
               exact_mod_cast this)
      (by have : (X : ℝ) ≤ lo2 Y := by linarith
          exact_mod_cast this)
  -- the count
  have cnt := re_integral_Gw_le (M := M) Y0 hk le_rfl
  have pr := pairs_le_pairSet (Y := Y) (by linarith) M
  rw [integral_split_w _ _ _ _ N Y Q] at cnt
  -- combine real parts
  set Imaj := ∫ α in majorArcs N Q, Gw (lo1 Y) (hi1 Y) (lo2 Y) (hi2 Y) Y α
  set Imin := ∫ α in minorArcs N Q, Gw (lo1 Y) (hi1 Y) (lo2 Y) (hi2 Y) Y α
  set Sδ := ∑ m ∈ range (⌊32 * Y⌋₊ + 1), (cw Y m : ℂ) *
    ∫ β in (-δ)..δ, Young.Linear.J (lo1 Y) (hi1 Y) (lo2 Y) (hi2 Y) m β
  set box : ℝ := (((hi1 Y - lo1 Y) * (hi2 Y - lo2 Y) : ℕ) : ℝ)
  have r1 : (Imaj - (s : ℂ) * Sδ).re ≥ -‖Imaj - (s : ℂ) * Sδ‖ := by
    have := Complex.abs_re_le_norm (Imaj - (s : ℂ) * Sδ)
    have := neg_abs_le (Imaj - (s : ℂ) * Sδ).re
    linarith
  have r2 : (Sδ - (box : ℂ)).re ≥ -‖Sδ - (box : ℂ)‖ := by
    have := Complex.abs_re_le_norm (Sδ - (box : ℂ))
    have := neg_abs_le (Sδ - (box : ℂ)).re
    linarith
  have r3 : Imin.re ≥ -‖Imin‖ := by
    have := Complex.abs_re_le_norm Imin
    have := neg_abs_le Imin.re
    linarith
  have hboxc : (((hi1 Y - lo1 Y) * (hi2 Y - lo2 Y) : ℕ) : ℂ) = (box : ℂ) := by
    unfold box; push_cast; rfl
  rw [hboxc] at tail
  have reIm : Imaj.re = (Imaj - (s : ℂ) * Sδ).re + s * (Sδ - (box : ℂ)).re + s * box := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    ring
  have tailn : ‖Sδ - (box : ℂ)‖ ≤ 22 * ((((hi2 Y - lo2 Y : ℕ) : ℝ) + 32 * Y + 1) / (2 * δ)) := tail
  have s0 : 0 ≤ s := by linarith
  have b0 : 0 ≤ box := by unfold box; positivity
  have e2 : s * (Sδ - (box : ℂ)).re ≥ -(4 * (1 + Real.log Q)) *
      (22 * ((((hi2 Y - lo2 Y : ℕ) : ℝ) + 32 * Y + 1) / (2 * δ))) := by
    have : -(22 * ((((hi2 Y - lo2 Y : ℕ) : ℝ) + 32 * Y + 1) / (2 * δ))) ≤ (Sδ - (box : ℂ)).re := by
      linarith
    set t := 22 * ((((hi2 Y - lo2 Y : ℕ) : ℝ) + 32 * Y + 1) / (2 * δ))
    have t0 : 0 ≤ t := by positivity
    have h1 : s * (-t) ≤ s * (Sδ - (box : ℂ)).re := mul_le_mul_of_nonneg_left this s0
    have h2 : s * t ≤ 4 * (1 + Real.log Q) * t := mul_le_mul_of_nonneg_right s2 t0
    linarith
  have e1 : (Imaj - (s : ℂ) * Sδ).re ≥ -(22 * (Q ^ 2 * (2 * (Q / N) *
      (3 * (2 * (10 * (128 * Q) ^ 2 * (2 + 2 * E))) * (45 * Y) ^ 2)))) := by
    linarith [maj]
  have e3 := mino
  have tot : (Imaj + Imin).re ≤ Real.log M ^ 3 * ((pairSet Y).card : ℝ) := by
    refine cnt.trans ?_
    have : 0 ≤ Real.log M ^ 3 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      have := Real.log_nonneg this; positivity
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast pr) this
  rw [Complex.add_re, reIm] at tot
  have sb : 9 / 16 * box ≤ s * box := mul_le_mul_of_nonneg_right s1 b0
  unfold mass
  linarith

end

end Young.Explicit3
