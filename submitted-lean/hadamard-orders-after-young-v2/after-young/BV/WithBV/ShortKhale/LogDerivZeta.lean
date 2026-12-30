/- Source: claude-short-khale, WithBV/ShortKhale/LogDerivZeta.lean. -/
import WithBV.ShortKhale.LogDerivNP
import PrimeNumberTheoremAnd.StrongPNT

/-!
# `zeta'/zeta` in the zero-free strip

For `|t| >= 2` we apply PNT+'s `FinalBound` (Borel-Caratheodory with a Blaschke product)
to `f(z) = zeta(z + 3/2 + it) / zeta(3/2 + it)`, with `GlobalBound` and
`ZetaFixedLowerBound`; this is the argument PNT+ sketches as `LogDerivZetaFinalBound`.
Below height 2 a compactness argument and the pole at `1` suffice.
-/

open Complex Real Filter

namespace ShortKhale

/-- An analytic function on a connected open set, not identically zero, has finitely many
zeros in a compact subset. -/
lemma finite_zeros_of_compact {f : ℂ → ℂ} {U K : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hU : IsConnected U) {x : ℂ} (hx : x ∈ U) (hfx : f x ≠ 0) (hK : IsCompact K)
    (hKU : K ⊆ U) : {z | z ∈ K ∧ f z = 0}.Finite := by
  have hcod := hf.preimage_zero_mem_codiscreteWithin hfx hx hU
  rw [codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
  choose! t ht hfin using hcod
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun z hz => t z) (fun z hz => ht z (hKU hz))
  apply Set.Finite.subset (Set.Finite.biUnion s.finite_toSet
    (fun (z : K) _ => hfin z (hKU z.2)))
  intro z ⟨hzK, hz0⟩
  have := hs hzK
  simp only [Set.mem_iUnion] at this
  obtain ⟨y, hy, hzy⟩ := this
  simp only [Set.mem_iUnion]
  exact ⟨y, hy, hzy, hKU hzK, by simp [hz0]⟩


/-- `zeta'/zeta` at height `|t| >= 2`, near the line `Re = 1`, in terms of the distance to the
zeros within `3/4` of `3/2 + it`. -/
theorem zeta_logDeriv_high :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 2 ≤ |t| → ∀ w : ℂ, w.im = t → 5 / 6 ≤ w.re → w.re ≤ 2 →
      riemannZeta w ≠ 0 → ∀ η : ℝ, 0 < η →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ‖ρ - (3 / 2 + I * t)‖ ≤ 3 / 4 → η ≤ w.re - ρ.re) →
      ‖logDeriv riemannZeta w‖ ≤ K * Real.log (|t| + 2) * (1 + 1 / η) := by
  set m : ℝ := ‖riemannZeta 3 / riemannZeta (3 / 2)‖ with hm
  have hm0 : 0 < m := by
    rw [hm, norm_pos_iff]
    exact div_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
      (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  set r' : ℝ := 2 / 3
  set r : ℝ := 3 / 4
  set R' : ℝ := 5 / 6
  set R : ℝ := 8 / 9
  set K0 : ℝ := 16 * r ^ 2 / (r - r') ^ 3 + 1 / ((R ^ 2 / R' - R') * Real.log (R / R'))
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [R, r])
  have hlogRR' : 0 < Real.log (R / R') := Real.log_pos (by norm_num [R, R'])
  have hK0 : 0 < K0 := by
    have : 0 < (R ^ 2 / R' - R') := by norm_num [R, R']
    positivity
  set Cb : ℝ := Real.log (7 / m + 2) / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCb : 0 < Cb := by
    have : 0 ≤ Real.log (7 / m + 2) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) < 7 / m by positivity])
    positivity
  refine ⟨(K0 + 1 / Real.log (R / r)) * Cb, by positivity, ?_⟩
  intro t ht w hwt hw1 hw2 hζw η hη hsep
  set c : ℂ := 3 / 2 + I * t with hc
  have hc_re : c.re = 3 / 2 := by simp [hc]
  have hc_im : c.im = t := by simp [hc]
  have hζc : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hc_re]; norm_num)
  have hlow : m ≤ ‖riemannZeta c‖ := by
    have := ZetaFixedLowerBound t
    rw [hc]
    exact_mod_cast this
  set f : ℂ → ℂ := fun z => riemannZeta (z + c) / riemannZeta c with hf
  -- analyticity on the ball of radius 3/2
  have hne1 : ∀ z : ℂ, ‖z‖ < 3 / 2 → z + c ≠ 1 := by
    intro z hz h
    have him : (z + c).im = z.im + t := by simp [hc_im]
    have : (z + c).im = 0 := by rw [h]; simp
    have hzi : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have : |t| ≤ |z.im| := by
      have : t = -z.im := by linarith
      rw [this, abs_neg]
    linarith
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 (3 / 2)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.div_const
    exact (differentiableAt_riemannZeta (hne1 z hz)).comp z (differentiableAt_id.add_const c)
  have hanU : AnalyticOnNhd ℂ f (Metric.ball 0 (3 / 2)) := hdiff.analyticOnNhd Metric.isOpen_ball
  have hball : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 (3 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have han : AnalyticOnNhd ℂ f (Metric.closedBall 0 1) := fun z hz => hanU z (hball hz)
  have hf0 : f 0 = 1 := by simp [hf, hζc]
  have hfin : (SetOfZeros 1 f).Finite := by
    have := finite_zeros_of_compact hanU ((convex_ball (0 : ℂ) (3 / 2)).isConnected
      (by simp)) (Metric.mem_ball_self (by norm_num)) (by rw [hf0]; exact one_ne_zero)
      (isCompact_closedBall 0 1) hball
    apply this.subset
    intro z ⟨hz1, hz2⟩
    exact ⟨by rwa [mem_closedBall_zero_iff], hz2⟩
  set B : ℝ := (7 + 2 * |t|) / m + 2 with hB
  have hB1 : 1 < B := by linarith [show (0 : ℝ) ≤ (7 + 2 * |t|) / m by positivity]
  have hfb : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num [R])
    have hg := GlobalBound hz1 ht
    have heq : z + 3 / 2 + I * t = z + c := by rw [hc]; ring
    rw [heq] at hg
    simp only [hf, norm_div]
    calc ‖riemannZeta (z + c)‖ / ‖riemannZeta c‖ ≤ (7 + 2 * |t|) / m :=
          div_le_div₀ (by positivity) hg hm0 hlow
      _ ≤ B := by linarith
  set z : ℂ := w - c with hz
  have hzc : z + c = w := by rw [hz]; ring
  have hznorm : ‖z‖ ≤ r' := by
    have hzim : z.im = 0 := by simp [hz, hwt, hc_im]
    have hzre : z.re = w.re - 3 / 2 := by simp [hz, hc_re]
    have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzim])
    rw [this, Complex.norm_real, Real.norm_eq_abs, hzre, abs_le]
    have hw1' : (5 / 6 : ℝ) ≤ w.re := hw1
    constructor <;> simp only [r'] <;> linarith
  have hfz : f z ≠ 0 := by simp [hf, hzc, hζw, hζc]
  have hzmem : z ∈ Metric.closedBall (0 : ℂ) r' \ SetOfZeros R' f := by
    refine ⟨by rwa [mem_closedBall_zero_iff], fun h => hfz h.2⟩
  have hfinal := FinalBound (B := B) (r' := r') (r := r) (R' := R') (R := R) hB1
    (by norm_num [r']) (by norm_num [r', r]) (by norm_num [r]) (by norm_num [r, R'])
    (by norm_num [R', R]) (by norm_num [R]) han hf0 hfin hfb hzmem
  have hzeros := ZerosBound (B := B) (r := r) (R := R) (by norm_num [r]) (by norm_num [r])
    (by norm_num [r, R]) (by norm_num [R]) han hf0 hfin hfb
  -- the logarithmic derivative of f is that of zeta
  have hderiv : deriv f z = deriv riemannZeta w / riemannZeta c := by
    have h1 : deriv (fun z => riemannZeta (z + c)) z = deriv riemannZeta (z + c) :=
      deriv_comp_add_const _ _ _
    simp only [hf]
    rw [deriv_div_const, h1, hzc]
  have hlogf : deriv f z / f z = logDeriv riemannZeta w := by
    rw [hderiv, logDeriv_apply]
    simp only [hf, hzc]
    field_simp
  rw [hlogf] at hfinal
  -- the zero sum
  set Z := (finiteSetOfZeros_mono (by norm_num [r] : r < 1) hfin).toFinset
  have hterm : ∀ ρ ∈ Z, ‖(analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
      (analyticOrderNatAt f ρ : ℝ) * (1 / η) := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρr, hρ0⟩ := hρ
    have hζρ : riemannZeta (ρ + c) = 0 := by
      simp only [hf, div_eq_zero_iff] at hρ0
      exact hρ0.resolve_right hζc
    have hdist : ‖(ρ + c) - (3 / 2 + I * t)‖ ≤ 3 / 4 := by
      rw [← hc, add_sub_cancel_right]; exact hρr
    have hs := hsep (ρ + c) hζρ hdist
    have hzρ : z - ρ = w - (ρ + c) := by rw [hz]; ring
    have hn : η ≤ ‖z - ρ‖ := by
      rw [hzρ]
      calc η ≤ (w - (ρ + c)).re := by simp only [Complex.sub_re]; linarith
        _ ≤ ‖w - (ρ + c)‖ := Complex.re_le_norm _
    rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hη hn) (Nat.cast_nonneg _)
  have hsum : ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
      (1 / Real.log (R / r) * Real.log B) * (1 / η) := by
    calc _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (1 / η) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) * (1 / η) := by rw [Finset.sum_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hzeros
  -- log B against log(|t| + 2)
  have hT2 : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlogB : Real.log B ≤ Cb * Real.log (|t| + 2) := by
    have hBle : B ≤ (7 / m + 2) * (|t| + 2) := by
      rw [hB]
      have : (7 + 2 * |t|) / m ≤ (7 / m) * (|t| + 2) := by
        rw [div_le_iff₀ hm0]
        have : 7 / m * (|t| + 2) * m = 7 * (|t| + 2) := by field_simp
        rw [this]; linarith
      nlinarith
    have h7 : 0 < 7 / m + 2 := by positivity
    calc Real.log B ≤ Real.log ((7 / m + 2) * (|t| + 2)) := Real.log_le_log (by linarith) hBle
      _ = Real.log (7 / m + 2) + Real.log (|t| + 2) := Real.log_mul h7.ne' (by positivity)
      _ ≤ (Real.log (7 / m + 2) / Real.log 2) * Real.log (|t| + 2) + Real.log (|t| + 2) := by
          have hl7 : 0 ≤ Real.log (7 / m + 2) :=
            Real.log_nonneg (by linarith [show (0 : ℝ) < 7 / m by positivity])
          have : Real.log (7 / m + 2) ≤ (Real.log (7 / m + 2) / Real.log 2) * Real.log (|t| + 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            exact mul_le_mul_of_nonneg_left hT2 hl7
          linarith
      _ = Cb * Real.log (|t| + 2) := by ring
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB1.le
  calc ‖logDeriv riemannZeta w‖
      ≤ ‖logDeriv riemannZeta w - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ +
          ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ K0 * Real.log B + (1 / Real.log (R / r) * Real.log B) * (1 / η) := add_le_add hfinal hsum
    _ ≤ (K0 + 1 / Real.log (R / r)) * Real.log B * (1 + 1 / η) := by
        have h1 : 0 ≤ 1 / η := by positivity
        have h2 : 0 ≤ 1 / Real.log (R / r) := by positivity
        nlinarith [mul_nonneg (mul_nonneg hK0.le hlogB0) h1, mul_nonneg h2 hlogB0]
    _ ≤ (K0 + 1 / Real.log (R / r)) * (Cb * Real.log (|t| + 2)) * (1 + 1 / η) := by
        gcongr
    _ = (K0 + 1 / Real.log (R / r)) * Cb * Real.log (|t| + 2) * (1 + 1 / η) := by ring


/-- `zeta'/zeta` below height 2 near `Re = 1`: the pole plus a bounded part. -/
theorem zeta_logDeriv_low :
    ∃ σ₁ : ℝ, σ₁ < 1 ∧ ∃ M : ℝ, ∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ 2 → |w.im| ≤ 2 → w ≠ 1 →
      ‖logDeriv riemannZeta w‖ ≤ 1 / ‖w - 1‖ + M := by
  obtain ⟨σ₀, hσ₀, hbox⟩ := ZetaNoZerosInBox 3
  set σ₁ := max ((1 + σ₀) / 2) (1 / 2) with hσ₁
  have hσ₁1 : σ₁ < 1 := max_lt (by linarith) (by norm_num)
  have hσ₁0 : σ₀ ≤ σ₁ := (by linarith : σ₀ ≤ (1 + σ₀) / 2).trans (le_max_left _ _)
  refine ⟨σ₁, hσ₁1, ?_⟩
  obtain ⟨U, hU, hbdd⟩ := riemannZetaLogDerivResidue
  obtain ⟨M1, hM1⟩ := hbdd
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  let K : Set ℂ := (Complex.re ⁻¹' Set.Icc σ₁ 2 ∩ Complex.im ⁻¹' Set.Icc (-2) 2) ∩
    {s | ε ≤ ‖s - 1‖}
  have hK : IsCompact K := by
    apply IsCompact.inter_right
    · have : (Complex.re ⁻¹' Set.Icc σ₁ 2 ∩ Complex.im ⁻¹' Set.Icc (-2) 2) =
          (Set.Icc σ₁ 2) ×ℂ (Set.Icc (-2 : ℝ) 2) := rfl
      rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
    · exact isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hKU : K ⊆ {s | s ≠ 1} := fun s hs h => by
    have := hs.2; simp only [Set.mem_ofPred_eq, h, sub_self, norm_zero] at this; linarith
  obtain ⟨M2, hM2⟩ := logDeriv_bdd_compact isOpen_ne hKU hK
    (fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt)
    (fun s hs => by
      have h := hbox s.im (by have := hs.1.2; rw [abs_le]; constructor <;> linarith [this.1, this.2])
        s.re (by have := hs.1.1.1; linarith)
      rwa [Complex.re_add_im] at h)
  refine ⟨|M1| + |M2|, fun w hw1 hw2 hw3 hw1' => ?_⟩
  have hpos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1')
  by_cases hnear : ‖w - 1‖ < ε
  · have hwU : w ∈ U \ {1} := ⟨hεU (by rw [Metric.mem_ball, dist_eq_norm]; exact hnear), hw1'⟩
    have h := hM1 ⟨w, hwU, rfl⟩
    simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply] at h
    have heq : logDeriv riemannZeta w =
        -(-(deriv riemannZeta w / riemannZeta w) - (w - 1)⁻¹) - (w - 1)⁻¹ := by
      rw [logDeriv_apply]; ring
    rw [heq]
    calc _ ≤ ‖-(deriv riemannZeta w / riemannZeta w) - (w - 1)⁻¹‖ + ‖(w - 1)⁻¹‖ := by
          rw [← norm_neg (-(deriv riemannZeta w / riemannZeta w) - (w - 1)⁻¹)]
          exact norm_sub_le _ _
      _ ≤ M1 + 1 / ‖w - 1‖ := by
          rw [norm_inv]
          have : ‖w - 1‖⁻¹ = 1 / ‖w - 1‖ := (one_div _).symm
          linarith
      _ ≤ 1 / ‖w - 1‖ + (|M1| + |M2|) := by linarith [le_abs_self M1, abs_nonneg M2]
  · push Not at hnear
    have hwK : w ∈ K := ⟨⟨⟨hw1, hw2⟩, by rw [abs_le] at hw3; exact ⟨hw3.1, hw3.2⟩⟩, hnear⟩
    have := hM2 w hwK
    have : 0 < 1 / ‖w - 1‖ := by positivity
    linarith [le_abs_self M2, abs_nonneg M1]

end ShortKhale
