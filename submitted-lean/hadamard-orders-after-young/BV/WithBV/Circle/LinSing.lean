/- Source: claude-lean-analytic, LinSing.lean. -/
/-
The singular integral for p3 = p1 + 2 p2 + 2 on boxes: the exact count over a
full period and the tail outside `|β| ≤ δ`.
-/
import WithBV.Circle.LinKappa

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov

namespace Young.Linear

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

/-- `V lo hi β = ∑_{n ∈ (lo, hi]} e(n β)`. -/
def V (lo hi : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Ioc lo hi, ee ((n : ℝ) * β)

theorem v_sub_v {lo hi : ℕ} (h : lo ≤ hi) (β : ℝ) : v hi β - v lo β = V lo hi β := by
  unfold v V
  have u : range (hi + 1) = range (lo + 1) ∪ Ioc lo hi := by
    ext n; simp only [mem_range, mem_union, mem_Ioc]; omega
  have d : Disjoint (range (lo + 1)) (Ioc lo hi) := by
    rw [disjoint_left]; intro n h1 h2; simp only [mem_range, mem_Ioc] at h1 h2; omega
  rw [u, sum_union d, add_sub_cancel_left]

/-- The singular integrand. -/
def J (lo1 hi1 lo2 hi2 M : ℕ) (β : ℝ) : ℂ :=
  V lo1 hi1 β * V lo2 hi2 (2 * β) * star (v M β) * ee (2 * β)

theorem continuous_V (lo hi : ℕ) : Continuous (V lo hi) := by
  unfold V; have := continuous_e; fun_prop

theorem continuous_v (M : ℕ) : Continuous (v M) := by
  unfold v; have := continuous_e; fun_prop

theorem continuous_J (lo1 hi1 lo2 hi2 M : ℕ) : Continuous (J lo1 hi1 lo2 hi2 M) := by
  unfold J
  have := continuous_V lo1 hi1; have := continuous_V lo2 hi2; have := continuous_v M
  have := continuous_e
  have : Continuous fun β : ℝ => V lo2 hi2 (2 * β) := (continuous_V lo2 hi2).comp (by fun_prop)
  fun_prop

theorem periodic_e_int (k : ℤ) : Function.Periodic (fun β : ℝ => ee ((k : ℝ) * β)) 1 := by
  intro β
  simp only
  rw [show (k : ℝ) * (β + 1) = (k : ℝ) * β + (k : ℤ) by ring, e_int_mul_period]

theorem integral_e_half (k : ℤ) :
    ∫ β in (-(1/2 : ℝ))..(1/2), ee ((k : ℝ) * β) = if k = 0 then 1 else 0 := by
  have := (periodic_e_int k).intervalIntegral_add_eq (-(1/2 : ℝ)) 0
  rw [show -(1/2 : ℝ) + 1 = 1/2 by norm_num, zero_add] at this
  rw [this, integral_e_mul_intCast]

/-- Over a full period the singular integral counts the integer solutions. -/
theorem J_full {lo1 hi1 lo2 hi2 M : ℕ} (h : hi1 + 2 * hi2 + 2 ≤ M) :
    ∫ β in (-(1/2 : ℝ))..(1/2), J lo1 hi1 lo2 hi2 M β =
      (((hi1 - lo1) * (hi2 - lo2) : ℕ) : ℂ) := by
  have expand : ∀ β : ℝ, J lo1 hi1 lo2 hi2 M β =
      ∑ n1 ∈ Ioc lo1 hi1, ∑ n2 ∈ Ioc lo2 hi2, ∑ m ∈ range (M + 1),
        ee ((((n1 + 2 * n2 + 2 : ℕ) : ℤ) - (m : ℤ) : ℤ) * β) := by
    intro β
    unfold J V v
    rw [star_sum, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun n1 _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun n2 _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [e_star, ← e_add, ← e_add, ← e_add]
    congr 1; push_cast; ring
  simp_rw [expand]
  have ii : ∀ k : ℤ, IntervalIntegrable (fun β : ℝ => ee ((k : ℝ) * β)) volume (-(1/2 : ℝ)) (1/2) :=
    fun k => by apply Continuous.intervalIntegrable; have := continuous_e; fun_prop
  rw [integral_finsetSum (fun n1 _ => by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop)]
  have step : ∀ n1 ∈ Ioc lo1 hi1, (∫ β in (-(1/2 : ℝ))..(1/2), ∑ n2 ∈ Ioc lo2 hi2,
      ∑ m ∈ range (M + 1), ee ((((n1 + 2 * n2 + 2 : ℕ) : ℤ) - (m : ℤ) : ℤ) * β)) =
      ((hi2 - lo2 : ℕ) : ℂ) := by
    intro n1 h1
    rw [integral_finsetSum (fun n2 _ => by
      apply Continuous.intervalIntegrable; have := continuous_e; fun_prop)]
    have inner : ∀ n2 ∈ Ioc lo2 hi2, (∫ β in (-(1/2 : ℝ))..(1/2), ∑ m ∈ range (M + 1),
        ee ((((n1 + 2 * n2 + 2 : ℕ) : ℤ) - (m : ℤ) : ℤ) * β)) = 1 := by
      intro n2 h2
      rw [integral_finsetSum (fun m _ => ii _)]
      simp_rw [integral_e_half]
      rw [sum_eq_single (n1 + 2 * n2 + 2)]
      · simp
      · intro m _ hm; rw [if_neg]; omega
      · intro hm; exfalso; apply hm; rw [mem_range]
        have := (mem_Ioc.mp h1).2; have := (mem_Ioc.mp h2).2; omega
    rw [sum_congr rfl inner]; simp [Nat.card_Ioc]
  rw [sum_congr rfl step]; simp [Nat.card_Ioc]

theorem norm_V_le (lo hi : ℕ) {β : ℝ} (h0 : β ≠ 0) (h : |β| ≤ 1 / 2) (hlh : lo ≤ hi) :
    ‖V lo hi β‖ ≤ 1 / |β| := by
  rw [← v_sub_v hlh]
  have a := norm_v_le_inv_two_abs hi h0 h
  have b := norm_v_le_inv_two_abs lo h0 h
  have : 1 / (2 * |β|) + 1 / (2 * |β|) = 1 / |β| := by
    have : |β| ≠ 0 := abs_ne_zero.mpr h0
    field_simp; ring
  linarith [norm_sub_le (v hi β) (v lo β)]

theorem norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast

/-- Parseval over a period for `∑_{n ∈ T} e(n k β)`. -/
theorem parseval_set (T : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) :
    ∫ β in (-(1/2 : ℝ))..(1/2), ‖∑ n ∈ T, ee ((n : ℝ) * ((k : ℝ) * β))‖ ^ 2 = (T.card : ℝ) := by
  have per : Function.Periodic
      (fun β : ℝ => ‖∑ n ∈ T, ee ((n : ℝ) * ((k : ℝ) * β))‖ ^ 2) 1 := by
    intro β; simp only
    congr 2; refine sum_congr rfl fun n _ => ?_
    rw [show (n : ℝ) * ((k : ℝ) * (β + 1)) = (n : ℝ) * ((k : ℝ) * β) + ((n * k : ℕ) : ℤ) by
      push_cast; ring, e_int_mul_period]
  have := per.intervalIntegral_add_eq (-(1/2 : ℝ)) 0
  rw [show -(1/2 : ℝ) + 1 = 1/2 by norm_num, zero_add] at this
  rw [this]
  have p := parseval_gen T (fun _ => 1) hk
  have eqf : (fun β : ℝ => ‖∑ n ∈ T, ee ((n : ℝ) * ((k : ℝ) * β))‖ ^ 2) = fun β =>
      Complex.reCLM ((∑ n ∈ T, ((1 : ℝ) : ℂ) * ee ((k : ℝ) * n * β)) *
        star (∑ n ∈ T, ((1 : ℝ) : ℂ) * ee ((k : ℝ) * n * β))) := by
    funext β
    have : ∑ n ∈ T, ((1 : ℝ) : ℂ) * ee ((k : ℝ) * n * β) =
        ∑ n ∈ T, ee ((n : ℝ) * ((k : ℝ) * β)) := by
      refine sum_congr rfl fun n _ => ?_; rw [Complex.ofReal_one, one_mul]; congr 1; ring
    rw [this, norm_sq_eq_re]; rfl
  rw [eqf, ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop), p]
  simp

theorem parseval_V (lo hi k : ℕ) (hk : 1 ≤ k) :
    ∫ β in (-(1/2 : ℝ))..(1/2), ‖V lo hi ((k : ℝ) * β)‖ ^ 2 = ((hi - lo : ℕ) : ℝ) := by
  unfold V
  rw [parseval_set _ k hk, Nat.card_Ioc]

theorem parseval_v (M : ℕ) :
    ∫ β in (-(1/2 : ℝ))..(1/2), ‖v M β‖ ^ 2 = ((M + 1 : ℕ) : ℝ) := by
  have := parseval_set (range (M + 1)) 1 le_rfl
  simp only [Nat.cast_one, one_mul, card_range] at this
  unfold v; exact this

/-- The part of the singular integral outside `|β| ≤ δ`. -/
theorem J_tail {lo1 hi1 lo2 hi2 M : ℕ} (h1 : lo1 ≤ hi1) (h2 : lo2 ≤ hi2) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ‖(∫ β in (-δ)..δ, J lo1 hi1 lo2 hi2 M β) - ∫ β in (-(1/2 : ℝ))..(1/2), J lo1 hi1 lo2 hi2 M β‖ ≤
      (((hi2 - lo2 : ℕ) : ℝ) + ((M + 1 : ℕ) : ℝ)) / (2 * δ) := by
  set f := J lo1 hi1 lo2 hi2 M
  set g : ℝ → ℝ := fun t => (1 / (2 * δ)) * (‖V lo2 hi2 ((2 : ℕ) * t)‖ ^ 2 + ‖v M t‖ ^ 2)
  have fc : Continuous f := continuous_J _ _ _ _ _
  have gc : Continuous g := by
    have := continuous_V lo2 hi2; have := continuous_v M
    have : Continuous fun t : ℝ => V lo2 hi2 ((2 : ℕ) * t) := (continuous_V lo2 hi2).comp (by fun_prop)
    fun_prop
  have fi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => fc.intervalIntegrable a b
  have gi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => gc.intervalIntegrable a b
  have g0 : ∀ t, 0 ≤ g t := fun t => by positivity
  have pt : ∀ t : ℝ, δ ≤ |t| → |t| ≤ 1 / 2 → ‖f t‖ ≤ g t := by
    intro t ht1 ht2
    have t0 : t ≠ 0 := by intro h; rw [h, abs_zero] at ht1; linarith
    have tpos : 0 < |t| := abs_pos.mpr t0
    have a := norm_V_le lo1 hi1 t0 ht2 h1
    have b : ‖V lo1 hi1 t‖ ≤ 1 / δ := a.trans (one_div_le_one_div_of_le hδ0 ht1)
    simp only [f, J, g, norm_mul, norm_star, norm_e, mul_one]
    have c : ‖V lo2 hi2 (2 * t)‖ * ‖v M t‖ ≤ (‖V lo2 hi2 ((2 : ℕ) * t)‖ ^ 2 + ‖v M t‖ ^ 2) / 2 := by
      push_cast; nlinarith [sq_nonneg (‖V lo2 hi2 (2 * t)‖ - ‖v M t‖)]
    calc ‖V lo1 hi1 t‖ * ‖V lo2 hi2 (2 * t)‖ * ‖v M t‖
        = ‖V lo1 hi1 t‖ * (‖V lo2 hi2 (2 * t)‖ * ‖v M t‖) := by ring
      _ ≤ (1 / δ) * ((‖V lo2 hi2 ((2 : ℕ) * t)‖ ^ 2 + ‖v M t‖ ^ 2) / 2) :=
          mul_le_mul b c (by positivity) (by positivity)
      _ = _ := by field_simp
  have hδ' : -(1/2 : ℝ) ≤ -δ := by linarith
  have split : (∫ β in (-(1/2 : ℝ))..(1/2), f β) =
      (∫ β in (-(1/2 : ℝ))..(-δ), f β) + (∫ β in (-δ)..δ, f β) + ∫ β in δ..(1/2), f β := by
    rw [integral_add_adjacent_intervals (fi _ _) (fi _ _),
      integral_add_adjacent_intervals (fi _ _) (fi _ _)]
  have splitg : (∫ β in (-(1/2 : ℝ))..(1/2), g β) =
      (∫ β in (-(1/2 : ℝ))..(-δ), g β) + (∫ β in (-δ)..δ, g β) + ∫ β in δ..(1/2), g β := by
    rw [integral_add_adjacent_intervals (gi _ _) (gi _ _),
      integral_add_adjacent_intervals (gi _ _) (gi _ _)]
  have left : ‖∫ β in (-(1/2 : ℝ))..(-δ), f β‖ ≤ ∫ β in (-(1/2 : ℝ))..(-δ), g β := by
    refine norm_integral_le_of_norm_le hδ' (Filter.Eventually.of_forall fun t ht => ?_) (gi _ _)
    obtain ⟨a, b⟩ := ht
    exact pt t (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have right : ‖∫ β in δ..(1/2 : ℝ), f β‖ ≤ ∫ β in δ..(1/2 : ℝ), g β := by
    refine norm_integral_le_of_norm_le hδ (Filter.Eventually.of_forall fun t ht => ?_) (gi _ _)
    obtain ⟨a, b⟩ := ht
    exact pt t (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have mid : 0 ≤ ∫ β in (-δ)..δ, g β := integral_nonneg (by linarith) fun t _ => g0 t
  have total : (∫ β in (-(1/2 : ℝ))..(1/2), g β) =
      (((hi2 - lo2 : ℕ) : ℝ) + ((M + 1 : ℕ) : ℝ)) / (2 * δ) := by
    simp only [g]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable
          have : Continuous fun t : ℝ => V lo2 hi2 ((2 : ℕ) * t) :=
            (continuous_V lo2 hi2).comp (by fun_prop)
          fun_prop)
      (by apply Continuous.intervalIntegrable; have := continuous_v M; fun_prop),
      parseval_V lo2 hi2 2 (by norm_num), parseval_v M]
    ring
  rw [split]
  have e : (∫ β in (-δ)..δ, f β) - ((∫ β in (-(1/2 : ℝ))..(-δ), f β) + (∫ β in (-δ)..δ, f β) +
      ∫ β in δ..(1/2), f β) = -((∫ β in (-(1/2 : ℝ))..(-δ), f β) + ∫ β in δ..(1/2), f β) := by ring
  rw [e, norm_neg]
  calc _ ≤ ‖∫ β in (-(1/2 : ℝ))..(-δ), f β‖ + ‖∫ β in δ..(1/2), f β‖ := norm_add_le _ _
    _ ≤ (∫ β in (-(1/2 : ℝ))..(-δ), g β) + ∫ β in δ..(1/2), g β := add_le_add left right
    _ ≤ ∫ β in (-(1/2 : ℝ))..(1/2), g β := by rw [splitg]; linarith
    _ = _ := total

end

end Young.Linear
