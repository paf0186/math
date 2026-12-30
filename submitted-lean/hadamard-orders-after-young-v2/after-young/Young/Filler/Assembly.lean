/- Source: claude-six-products, Young/Six/Assembly.lean. -/
import Young.Filler.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Assembly of smaller-full.tex Section 2 (six products)

From the displayed estimates of Section 2 (`ArcDecay`, `OffArc`, `Energy`,
`SmallDenominators`, `IDecay`, `MainTerm`) we derive `CirclePos`.  The
singular series is truncated at `d <= T = 2^330`, so every sum is finite.
-/

open Real Finset MeasureTheory Set

namespace Young.Filler

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, show 2 * (π : ℂ) * Complex.I * x = (2 * π * x : ℝ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]; congr 1; push_cast; ring

theorem e_int (n : ℤ) : e n = 1 := by
  rw [e, show 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  rw [e, e, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

/-! ### Tail integrals -/

theorem integral_one_add_rpow_le {x0 x1 p : ℝ} (h0 : 0 ≤ x0) (h01 : x0 ≤ x1) (hp : 1 < p) :
    ∫ u in x0..x1, (1 + u) ^ (-p) ≤ (1 + x0) ^ (1 - p) / (p - 1) := by
  have key : ∫ u in x0..x1, (1 + u) ^ (-p) = ∫ v in (1 + x0)..(1 + x1), v ^ (-p) := by
    simpa [add_comm] using intervalIntegral.integral_comp_add_left (fun v => v ^ (-p)) (1 : ℝ)
      (a := x0) (b := x1)
  rw [key, integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro hm; linarith [hm.1]⟩)]
  have h1 : 0 < 1 + x0 := by linarith
  have h2 : 0 ≤ (1 + x1) ^ (-p + 1) := rpow_nonneg (by linarith) _
  rw [show -p + 1 = 1 - p by ring, show (1 + x0) ^ (1 - p) / (p - 1) =
    (0 - (1 + x0) ^ (1 - p)) / (1 - p) by
      rw [zero_sub, neg_div, ← div_neg, neg_sub]]
  apply div_le_div_of_nonpos_of_le (by linarith)
  have : 0 ≤ (1 + x1) ^ (1 - p) := rpow_nonneg (by linarith) _
  linarith


theorem half_tail {g : ℝ → ℂ} {ℓ L K p : ℝ} (h0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L) (hp : 1 < p)
    (hbound : ∀ u, ℓ ≤ u → u ≤ L → ‖g u‖ ≤ K * (1 + u) ^ (-p)) :
    ‖∫ u in ℓ..L, g u‖ ≤ K * ((1 + ℓ) ^ (1 - p) / (p - 1)) := by
  have hc : ContinuousOn (fun u : ℝ => K * (1 + u) ^ (-p)) (Icc ℓ L) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun x hx => ?_)
    left; linarith [hx.1]
  calc ‖∫ u in ℓ..L, g u‖ ≤ ∫ u in ℓ..L, K * (1 + u) ^ (-p) :=
        intervalIntegral.norm_integral_le_of_norm_le hℓL
          (Filter.Eventually.of_forall fun u hu => hbound u hu.1.le hu.2)
          (hc.intervalIntegrable_of_Icc hℓL)
    _ = K * ∫ u in ℓ..L, (1 + u) ^ (-p) := intervalIntegral.integral_const_mul _ _
    _ ≤ K * ((1 + ℓ) ^ (1 - p) / (p - 1)) := by
        have hK : 0 ≤ K := by
          have := (norm_nonneg (g ℓ)).trans (hbound ℓ le_rfl hℓL)
          exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos (by linarith) _)
        exact mul_le_mul_of_nonneg_left (integral_one_add_rpow_le h0 hℓL hp) hK

theorem tail_bound {g : ℝ → ℂ} (hg : Continuous g) {ℓ L K p : ℝ} (h0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L)
    (hp : 1 < p)
    (hbound : ∀ u, ℓ ≤ |u| → |u| ≤ L → ‖g u‖ ≤ K * (1 + |u|) ^ (-p)) :
    ‖(∫ u in -L..L, g u) - ∫ u in -ℓ..ℓ, g u‖ ≤ 2 * K * ((1 + ℓ) ^ (1 - p) / (p - 1)) := by
  have ii : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have split : (∫ u in -L..L, g u) - ∫ u in -ℓ..ℓ, g u =
      (∫ u in -L..-ℓ, g u) + ∫ u in ℓ..L, g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-L) (-ℓ)) (ii (-ℓ) L),
      ← intervalIntegral.integral_add_adjacent_intervals (ii (-ℓ) ℓ) (ii ℓ L)]
    ring
  have neg : ∫ u in -L..-ℓ, g u = ∫ u in ℓ..L, g (-u) := by
    rw [intervalIntegral.integral_comp_neg]
  rw [split, neg]
  have b1 := half_tail (g := fun u => g (-u)) h0 hℓL hp (K := K) fun u h1 h2 => by
    have := hbound (-u) (by rw [abs_neg, abs_of_nonneg (h0.trans h1)]; exact h1)
      (by rw [abs_neg, abs_of_nonneg (h0.trans h1)]; exact h2)
    rwa [abs_neg, abs_of_nonneg (h0.trans h1)] at this
  have b2 := half_tail (g := g) h0 hℓL hp (K := K) fun u h1 h2 => by
    have := hbound u (by rw [abs_of_nonneg (h0.trans h1)]; exact h1)
      (by rw [abs_of_nonneg (h0.trans h1)]; exact h2)
    rwa [abs_of_nonneg (h0.trans h1)] at this
  calc _ ≤ ‖∫ u in ℓ..L, g (-u)‖ + ‖∫ u in ℓ..L, g u‖ := norm_add_le _ _
    _ ≤ _ := by linarith


theorem sum_rpow_tail {T₀ Q₀ : ℕ} {p : ℝ} (hT : 1 ≤ T₀) (hp : 1 < p) :
    ∑ d ∈ Ioc T₀ Q₀, (d : ℝ) ^ (-p) ≤ (T₀ : ℝ) ^ (1 - p) / (p - 1) := by
  rcases le_or_gt T₀ Q₀ with hTQ | hTQ
  swap
  · rw [Finset.Ioc_eq_empty (by omega), sum_empty]
    exact div_nonneg (rpow_nonneg (by positivity) _) (by linarith)
  have hT' : (1 : ℝ) ≤ T₀ := by exact_mod_cast hT
  have anti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Icc (T₀ : ℝ) Q₀) := by
    intro x hx y hy hxy
    exact rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have := anti.sum_le_integral_Ico hTQ
  have shift : ∑ d ∈ Ioc T₀ Q₀, (d : ℝ) ^ (-p) = ∑ i ∈ Ico T₀ Q₀, ((i + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_add' (fun i : ℕ => ((i : ℕ) : ℝ) ^ (-p))]
  rw [shift]
  refine this.trans ?_
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by exact_mod_cast hTQ)]; intro hm; linarith [hm.1]⟩)]
  rw [show -p + 1 = 1 - p by ring, show (T₀ : ℝ) ^ (1 - p) / (p - 1) =
    (0 - (T₀ : ℝ) ^ (1 - p)) / (1 - p) by rw [zero_sub, neg_div, ← div_neg, neg_sub]]
  apply div_le_div_of_nonpos_of_le (by linarith)
  have : 0 ≤ (Q₀ : ℝ) ^ (1 - p) := rpow_nonneg (by positivity) _
  linarith


theorem norm_pow_sub_pow_le {x y : ℂ} {B : ℝ} (n : ℕ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖x ^ n - y ^ n‖ ≤ n * B ^ (n - 1) * ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  gcongr
  have hB : 0 ≤ B := (norm_nonneg _).trans hx
  calc ‖∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)‖ ≤ ∑ i ∈ range n, ‖x ^ i * y ^ (n - 1 - i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ range n, B ^ (n - 1) := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow, norm_pow]
        have hi' : i + (n - 1 - i) = n - 1 := by rw [Finset.mem_range] at hi; omega
        calc ‖x‖ ^ i * ‖y‖ ^ (n - 1 - i) ≤ B ^ i * B ^ (n - 1 - i) := by gcongr
          _ = B ^ (n - 1) := by rw [← pow_add, hi']
    _ = n * B ^ (n - 1) := by simp


namespace Setup
variable (σ : Setup)

theorem U_periodic : Function.Periodic σ.U 1 := by
  intro θ
  unfold U
  refine congrArg (fun z : Complex => z / (σ.Ω.card : Complex) ^ 2) ?_
  refine sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => ?_
  rw [add_mul, one_mul, e_add]
  rw [show (((σ.A ω * σ.A ω' : ℕ)) : ℝ) = ((σ.A ω * σ.A ω' : ℕ) : ℤ) by push_cast; rfl, e_int,
    mul_one]

theorem continuous_U : Continuous σ.U := by
  unfold U
  refine Continuous.div_const ?_ _
  refine continuous_finsetSum _ fun ω _ => continuous_finsetSum _ fun ω' _ => ?_
  exact continuous_e.comp (continuous_id.mul continuous_const)

theorem Ω_nonempty (hb : σ.Basic) : σ.Ω.Nonempty := by
  have hF : σ.F.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < σ.F.card := lt_of_lt_of_le (by
      have := hb.b_le_D0
      have : (0 : ℝ) < σ.b := by
        have := hb.P0_lt_b; unfold P0 at this
        exact_mod_cast (Nat.pos_of_ne_zero (by positivity)).trans this
      linarith) hb.F_card
    exact_mod_cast this
  obtain ⟨p, hp⟩ := hb.P_nonempty
  exact hF.product ⟨fun _ => p, Fintype.mem_piFinset.mpr fun _ => hp⟩

theorem norm_U_le (hb : σ.Basic) (θ : ℝ) : ‖σ.U θ‖ ≤ 1 := by
  unfold U
  have hc : (0 : ℝ) < σ.Ω.card := by exact_mod_cast (σ.Ω_nonempty hb).card_pos
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_one (by positivity)]
  calc _ ≤ ∑ ω ∈ σ.Ω, ∑ ω' ∈ σ.Ω, ‖e (θ * ((σ.A ω * σ.A ω' : ℕ) : ℝ))‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = _ := by simp [norm_e, sq]

theorem continuous_Imod : Continuous σ.Imod := by
  unfold Imod
  refine Continuous.div_const ?_ _
  refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun q' _ => ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  exact continuous_const.mul (continuous_e.comp (by fun_prop))


theorem X_ge (hb : σ.Basic) : (2 : ℝ) ^ (1900 : ℝ) ≤ X σ.h σ.m := by
  rw [hb.X_eq]; exact rpow_le_rpow_of_exponent_le (by norm_num) hb.t_gt.le

theorem X_pos (hb : σ.Basic) : 0 < X σ.h σ.m :=
  lt_of_lt_of_le (by positivity) (σ.X_ge hb)

theorem T_le_Q (hb : σ.Basic) : (2 : ℝ) ^ 330 ≤ Q σ.h σ.m := by
  unfold Q
  calc (2 : ℝ) ^ 330 = ((2 : ℝ) ^ (1900 : ℝ)) ^ (0.4 : ℝ) ^ 1 * 2 ^ (330 - 760 : ℝ) := by
        rw [← rpow_mul (by norm_num), ← rpow_natCast, ← rpow_add (by norm_num)]; norm_num
    _ ≤ X σ.h σ.m ^ (0.4 : ℝ) := by
        rw [pow_one]
        have h1 : ((2 : ℝ) ^ (1900 : ℝ)) ^ (0.4 : ℝ) ≤ X σ.h σ.m ^ (0.4 : ℝ) :=
          rpow_le_rpow (by positivity) (σ.X_ge hb) (by norm_num)
        have h2 : (2 : ℝ) ^ (330 - 760 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by norm_num)
        have h3 : 0 ≤ ((2 : ℝ) ^ (1900 : ℝ)) ^ (0.4 : ℝ) := by positivity
        exact (mul_le_of_le_one_right h3 h2).trans h1

theorem D0_ge (hb : σ.Basic) : (2 : ℝ) ^ 690 ≤ σ.D0 := by
  refine le_trans ?_ hb.b_le_D0
  have h := hb.P0_lt_b
  unfold P0 at h
  have : 2 ^ 690 ≤ 2 ^ σ.r' := Nat.pow_le_pow_right (by norm_num) hb.r_ge
  exact_mod_cast (this.trans h.le)


/-- Truncation length at denominator `d`: `d(1+|u|) ≤ T` iff `|u| ≤ ℓ d`. -/
noncomputable def ℓ (d : ℕ) : ℝ := 2 ^ 330 / d - 1

/-- The integrand on the arc about `a/d`, in the variable `u = N(θ - a/d)`. -/
noncomputable def G (a : ℤ) (d : ℕ) (u : ℝ) : ℂ :=
  σ.U (a / d + u / N σ.h σ.m) ^ 6 * e (-(3 * u))

/-- The truncated singular integral. -/
noncomputable def J (L : ℝ) : ℂ := ∫ u in -L..L, σ.Imod u ^ 6 * e (-(3 * u))

theorem continuous_G (a : ℤ) (d : ℕ) : Continuous (σ.G a d) := by
  unfold G
  exact ((σ.continuous_U.comp (by fun_prop)).pow 6).mul (continuous_e.comp (by fun_prop))

/-- Sixth power of (3). -/
theorem G_decay (hd3 : σ.ArcDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d) (hdQ : (d : ℝ) ≤ Q σ.h σ.m)
    (hg : Int.gcd a d = 1) (u : ℝ) (hu : |u| ≤ 2 * Q σ.h σ.m) :
    ‖σ.G a d u‖ ≤ 2 ^ 72 * (d : ℝ) ^ (-2.34 : ℝ) * (1 + |u|) ^ (-2.34 : ℝ) := by
  have h := hd3 a d u hd hdQ hg hu
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hu0 : (0 : ℝ) < 1 + |u| := by positivity
  unfold G
  rw [norm_mul, norm_e, mul_one, norm_pow]
  calc ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 6 ≤ (2 ^ 12 * (d * (1 + |u|)) ^ (-0.39 : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (norm_nonneg _) h 6
    _ = 2 ^ 72 * (d : ℝ) ^ (-2.34 : ℝ) * (1 + |u|) ^ (-2.34 : ℝ) := by
        rw [mul_pow, ← rpow_natCast ((d * (1 + |u|)) ^ (-0.39 : ℝ)), ← rpow_mul (by positivity),
          mul_rpow hd0.le hu0.le]
        norm_num
        ring

theorem arc_tail (hb : σ.Basic) (hd3 : σ.ArcDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hdQ : (d : ℝ) ≤ Q σ.h σ.m) (hg : Int.gcd a d = 1) :
    ‖∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G a d u‖ ≤
      2 * (2 ^ 72 * (d : ℝ) ^ (-2.34 : ℝ)) * (1 / 1.34) := by
  have hQ : 0 ≤ 2 * Q σ.h σ.m := by
    exact mul_nonneg (by norm_num) ((show (0 : Real) ≤ 2 ^ 330 by positivity).trans (σ.T_le_Q hb))
  have := tail_bound (σ.continuous_G a d) le_rfl hQ (p := 2.34) (by norm_num)
    (K := 2 ^ 72 * (d : ℝ) ^ (-2.34 : ℝ)) fun u _ hu => σ.G_decay hd3 a d hd hdQ hg u hu
  simp only [neg_zero, intervalIntegral.integral_same, sub_zero, add_zero, one_rpow] at this
  convert this using 2; norm_num


/-- Replacement error on `|u| ≤ ℓ d`, from (4) and the decay of the model. -/
theorem replace_bound (hb : σ.Basic) (hsd : σ.SmallDenominators) (hi : σ.IDecay)
    (a : ℤ) (d : ℕ) (hd : 1 ≤ d) (hg : Int.gcd a d = 1) (u : ℝ)
    (hu : (d : ℝ) * (1 + |u|) ≤ 2 ^ 330) :
    ‖σ.G a d u - (σ.Imod u / d) ^ 6 * e (-(3 * u))‖ ≤
      6 * 5 ^ 5 * 2 ^ 10 / (σ.D0 * d ^ 4) * (1 + |u|) ^ (-4 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hu0 : (0 : ℝ) < 1 + |u| := by positivity
  set R := (d : ℝ) * (1 + |u|) with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact one_le_mul_of_one_le_of_one_le this (le_add_of_nonneg_right (abs_nonneg u))
  have hD := σ.D0_ge hb
  have hD0 : 0 < σ.D0 := lt_of_lt_of_le (by positivity) hD
  set x := σ.U (a / d + u / N σ.h σ.m)
  set y := σ.Imod u / (d : ℂ)
  have hxy : ‖x - y‖ ≤ 2 ^ 10 * R / σ.D0 := hsd a d u hd hg hu
  have hy : ‖y‖ ≤ 4 / R := by
    rw [norm_div, Complex.norm_natCast, hR, div_le_div_iff₀ hd0 (by positivity)]
    have := hi u
    rw [le_div_iff₀ hu0] at this
    rw [mul_comm (d : ℝ) (1 + |u|), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right this hd0.le
  have small : 2 ^ 10 * R / σ.D0 ≤ 1 / R := by
    rw [div_le_div_iff₀ hD0 (by linarith)]
    calc 2 ^ 10 * R * R ≤ 2 ^ 10 * 2 ^ 330 * 2 ^ 330 := by gcongr
      _ = 2 ^ 670 := by rw [← pow_add, ← pow_add]
      _ ≤ 1 * σ.D0 := by
          rw [one_mul]
          exact le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hD
  have hx : ‖x‖ ≤ 5 / R := by
    calc ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
          have := norm_add_le y (x - y); rwa [add_sub_cancel] at this
      _ ≤ 4 / R + 1 / R := by linarith
      _ = 5 / R := by ring
  have hy' : ‖y‖ ≤ 5 / R := hy.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))
  unfold G
  rw [← sub_mul, norm_mul, norm_e, mul_one]
  calc ‖x ^ 6 - y ^ 6‖ ≤ (6 : ℕ) * (5 / R) ^ (6 - 1) * ‖x - y‖ := norm_pow_sub_pow_le 6 hx hy'
    _ ≤ 6 * (5 / R) ^ 5 * (2 ^ 10 * R / σ.D0) := by
        push_cast; gcongr
    _ = 6 * 5 ^ 5 * 2 ^ 10 / (σ.D0 * d ^ 4) * (1 + |u|) ^ (-4 : ℝ) := by
        rw [rpow_neg hu0.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, hR]
        field_simp

set_option maxHeartbeats 600000 in
theorem arc_main (hb : σ.Basic) (hd3 : σ.ArcDecay) (hsd : σ.SmallDenominators)
    (hi : σ.IDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d) (hdT : (d : ℝ) ≤ 2 ^ 330)
    (hg : Int.gcd a d = 1) :
    ‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G a d u) - σ.J (ℓ d) / (d : ℂ) ^ 6‖ ≤
      2 * (2 ^ 72 * (d : ℝ) ^ (-2.34 : ℝ)) * ((1 + ℓ d) ^ (1 - 2.34 : ℝ) / (2.34 - 1)) +
      2 * (6 * 5 ^ 5 * 2 ^ 10 / (σ.D0 * d ^ 4)) * (1 / 3) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hTQ := σ.T_le_Q hb
  have hdQ : (d : ℝ) ≤ Q σ.h σ.m := hdT.trans hTQ
  have hℓ0 : 0 ≤ ℓ d := by
    unfold ℓ; rw [sub_nonneg, le_div_iff₀ hd0, one_mul]; exact hdT
  have hℓT : ℓ d ≤ 2 ^ 330 := by
    unfold ℓ
    have : (2 : ℝ) ^ 330 / d ≤ 2 ^ 330 :=
      div_le_self (by positivity) (by exact_mod_cast hd)
    linarith
  have hℓL : ℓ d ≤ 2 * Q σ.h σ.m := by
    have := (show (0 : Real) ≤ 2 ^ 330 by positivity).trans hTQ
    exact (hℓT.trans hTQ).trans (le_mul_of_one_le_left this (by norm_num))
  have inR : ∀ u, |u| ≤ ℓ d → (d : ℝ) * (1 + |u|) ≤ 2 ^ 330 := by
    intro u hu
    have : 1 + |u| ≤ 2 ^ 330 / d := by unfold ℓ at hu; linarith
    rwa [le_div_iff₀ hd0, mul_comm] at this
  -- tail
  have tail := tail_bound (σ.continuous_G a d) hℓ0 hℓL (p := 2.34) (by norm_num)
    (K := 2 ^ 72 * (d : ℝ) ^ (-2.34 : ℝ)) fun u _ hu => σ.G_decay hd3 a d hd hdQ hg u hu
  -- replacement
  set M : ℝ → ℂ := fun u => (σ.Imod u / d) ^ 6 * e (-(3 * u))
  have cM : Continuous M :=
    ((σ.continuous_Imod.div_const _).pow 6).mul (continuous_e.comp (by fun_prop))
  have rep := tail_bound ((σ.continuous_G a d).sub cM) le_rfl hℓ0 (p := 4) (by norm_num)
    (K := 6 * 5 ^ 5 * 2 ^ 10 / (σ.D0 * d ^ 4)) fun u _ hu =>
      σ.replace_bound hb hsd hi a d hd hg u (inR u hu)
  simp only [neg_zero, intervalIntegral.integral_same, sub_zero, add_zero, one_rpow] at rep
  have model : ∫ u in -ℓ d..ℓ d, M u = σ.J (ℓ d) / (d : ℂ) ^ 6 := by
    unfold J
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [M]; rw [div_pow]; ring
  have ii : ∀ f : ℝ → ℂ, Continuous f → ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun f hf a b => hf.intervalIntegrable a b
  simp only [Pi.sub_apply] at rep
  rw [intervalIntegral.integral_sub (ii _ (σ.continuous_G a d) _ _) (ii _ cM _ _)] at rep
  have eq : (∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G a d u) -
      σ.J (ℓ d) / (d : ℂ) ^ 6 =
      ((∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G a d u) -
        ∫ u in -ℓ d..ℓ d, σ.G a d u) +
      ((∫ u in -ℓ d..ℓ d, σ.G a d u) - ∫ u in -ℓ d..ℓ d, M u) := by
    rw [model]; ring
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add tail (rep.trans (le_of_eq ?_)))
  norm_num

end Setup
end Young.Filler
