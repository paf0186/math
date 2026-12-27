/- Source: claude-review-four, Young/Review/FourAssembly.lean. -/
import WithBV.Four.FourMoments
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import ButsonTowers.ShortIntervalLogGrowth

/-!
# From the two moments to `FourTuples`

The final section of four-density.tex: auxiliary primes `P ≡ 1` modulo a
power of two in `(exp(4 (log x)^(9/10)), sqrt x]`, and for each the scale
`X = x/(4P)`. The only further analytic input is `RecipAP`, the reciprocal
sum of primes in a progression modulo a power of two, which is
Siegel-Walfisz with partial summation.
-/

open Finset Filter Real
namespace Young.Review
open Young.Results Young.Tuples
open ButsonTowers.ShortIntervalBound
open scoped Classical

/-- Reciprocal sums of primes `p = 1 mod 2^j` in `(y, z]`, for `2^j <= log y`:
at least `(log log z - log log y - 2)/(12 phi(2^j))`. Proved from
Siegel-Walfisz as `Young.Review.Recip.recip_lower`. -/
def RecipAP : Prop :=
  ∀ᶠ y : ℝ in atTop, ∀ z : ℝ, y ≤ z → ∀ j : ℕ, 1 ≤ j → (2:ℝ)^j ≤ log y →
    (log (log z) - log (log y) - 2) / (12 * 2^(j-1)) ≤
      recip ((Ioc ⌊y⌋₊ ⌊z⌋₊).filter fun p => p.Prime ∧ 2^j ∣ p-1)

theorem rpow_facts {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ t^(9/10:ℝ) ∧ t^(9/10:ℝ) ≤ t ∧ t ≤ (t^(9/10:ℝ))^2 := by
  refine ⟨one_le_rpow ht (by norm_num), ?_, ?_⟩
  · simpa using rpow_le_rpow_of_exponent_le ht (show (9/10:ℝ) ≤ 1 by norm_num)
  · rw [← rpow_natCast, ← rpow_mul (by linarith)]
    simpa using rpow_le_rpow_of_exponent_le ht (show (1:ℝ) ≤ 9/10*(2:ℕ) by norm_num)

/-- `t^(9/10) ≤ t/2` once `t ≥ 1024`. -/
theorem rpow_half {t : ℝ} (ht : 1024 ≤ t) : t^(9/10:ℝ) ≤ t/2 := by
  have t0 : 0 < t := by linarith
  have split : t = t^(9/10:ℝ) * t^(1/10:ℝ) := by
    rw [← rpow_add t0]; norm_num
  have two : 2 ≤ t^(1/10:ℝ) := by
    have e : (1024:ℝ)^(1/10:ℝ) = 2 := by
      rw [show (1024:ℝ) = 2^(10:ℕ) by norm_num, show (1/10:ℝ) = ((10:ℕ):ℝ)⁻¹ by norm_num,
        pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    rw [← e]
    exact rpow_le_rpow (by norm_num) ht (by norm_num)
  have pos : 0 ≤ t^(9/10:ℝ) := rpow_nonneg t0.le _
  nlinarith

theorem Yof_pos (X : ℝ) : 0 < Yof X := exp_pos _

theorem Yof_mono {X X' : ℝ} (h1 : 1 ≤ X) (h : X ≤ X') : Yof X ≤ Yof X' := by
  unfold Yof
  apply exp_le_exp.mpr
  apply rpow_le_rpow (log_nonneg h1) (log_le_log (by linarith) h) (by norm_num)

theorem Q_ge (X : ℝ) (hX : exp 1024 ≤ X) : 4*Yof X ≤ X := by
  have X0 : 0 < X := (exp_pos _).trans_le hX
  have t : 1024 ≤ log X := by simpa using log_le_log (exp_pos _) hX
  have hh := rpow_half t
  have : Yof X ≤ exp (log X / 2) := exp_le_exp.mpr hh
  have e2 : exp (log X / 2) * exp (log X / 2) = X := by
    rw [← exp_add, add_halves, exp_log X0]
  have big : 4 ≤ exp (log X / 2) := by
    have := add_one_le_exp (log X / 2)
    linarith
  nlinarith [exp_pos (log X / 2), Yof_pos X]

/-- The per-scale count: at least `c X` odd `n ≤ 4X` with a `FourTuple n d`
and `d ≤ 11 Y^2`. -/
theorem scale_count (m1 : FirstMoment) (m2 : SecondMoment) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ V : Finset ℕ, c*X ≤ V.card ∧
      ∀ n ∈ V, Odd n ∧ (n:ℝ) ≤ 4*X ∧ ∃ d, FourTuple n d ∧ (d:ℝ) ≤ 11*Yof X^2 := by
  obtain ⟨a,ha,e1⟩ := m1
  obtain ⟨b,hb,e2⟩ := m2
  obtain ⟨X₀,h⟩ := eventually_atTop.mp (e1.and (e2.and (eventually_ge_atTop (exp 1024))))
  refine ⟨a^2/b, by positivity, X₀, fun X hX => ?_⟩
  obtain ⟨s1,s2,big⟩ := h X hX
  have Y0 := Yof_pos X
  have X0 : 0 < X := (exp_pos _).trans_le big
  have Q4 : 4 ≤ X / Yof X := by
    rw [le_div_iff₀ Y0]; exact Q_ge X big
  refine ⟨support (Yof X) (X/Yof X), card_support X0 Y0 ha hb s1 s2, fun n hn => ?_⟩
  obtain ⟨o,le,d⟩ := tuple_of_support Y0 Q4 hn
  refine ⟨o, ?_, d⟩
  rwa [mul_assoc, div_mul_cancel₀ _ Y0.ne'] at le

theorem logb_le_two {w : ℝ} (hw : 0 ≤ log w) : logb 2 w ≤ 2*log w := by
  have := log_two_gt_d9
  unfold logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem log_le_logb {w : ℝ} (hw : 0 ≤ log w) : log w ≤ logb 2 w := by
  have := log_two_gt_d9
  have : log 2 < 1 := by
    have := log_two_lt_d9; linarith
  unfold logb
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The two logarithm bounds used to compare `2^(scale C x)` with `log x`. -/
theorem logb_bounds {x : ℝ} (x0 : 0 < x) (ht : 3 ≤ log x) :
    logb 2 (8*x) ≤ 4*log x ∧ logb 2 (logb 2 (8*x)) ≤ 2*(log 4 + log (log x)) := by
  have l8 : log (8*x) = log 8 + log x := log_mul (by norm_num) x0.ne'
  have l8le : log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    have := log_two_lt_d9; push_cast; linarith
  have l8pos : 0 ≤ log 8 := log_nonneg (by norm_num)
  have h1 : logb 2 (8*x) ≤ 4*log x := by
    have := logb_le_two (w := 8*x) (by linarith)
    linarith
  refine ⟨h1, ?_⟩
  have big : 1 ≤ logb 2 (8*x) := by
    have := log_le_logb (w := 8*x) (by linarith)
    linarith
  have h2 : log (logb 2 (8*x)) ≤ log 4 + log (log x) := by
    rw [← log_mul (by norm_num) (by linarith)]
    exact log_le_log (by linarith) h1
  have := logb_le_two (w := logb 2 (8*x)) (log_nonneg big)
  linarith

/-- `t^(9/10) ≤ t/2^k` once `t ≥ (2^k)^10`. -/
theorem rpow_div {t : ℝ} (k : ℕ) (ht : ((2:ℝ)^k)^10 ≤ t) : t^(9/10:ℝ) ≤ t/2^k := by
  have pk : (0:ℝ) < 2^k := by positivity
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have split : t = t^(9/10:ℝ) * t^(1/10:ℝ) := by
    rw [← rpow_add t0]; norm_num
  have two : 2^k ≤ t^(1/10:ℝ) := by
    have e : (((2:ℝ)^k)^10)^(1/10:ℝ) = 2^k := by
      rw [show (1/10:ℝ) = ((10:ℕ):ℝ)⁻¹ by norm_num,
        pow_rpow_inv_natCast (by positivity) (by norm_num)]
    rw [← e]
    exact rpow_le_rpow (by positivity) ht (by norm_num)
  have pos : 0 ≤ t^(9/10:ℝ) := rpow_nonneg t0.le _
  rw [le_div_iff₀ pk]
  nlinarith

theorem tendsto_y : Tendsto (fun x : ℕ => exp (4 * log (x:ℝ) ^ (9/10:ℝ))) atTop atTop :=
  tendsto_exp_atTop.comp (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num))

theorem tendsto_eight : Tendsto (fun x : ℕ => ((8*x:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun x => show x ≤ 8*x by omega) tendsto_id)

theorem two_pow_30 : (2:ℝ)^30 < exp 1000 := by
  rw [← log_lt_iff_lt_exp (by norm_num), log_pow]
  have := log_two_lt_d9
  push_cast
  linarith

/-- The numerical facts about the prime window at one large `x`, with
`w = 2^(scale C x)` and `u = (log x)^(9/10)`. -/
theorem window {x X₁ w : ℝ} (x1 : exp (exp 100000) ≤ x) (x2 : (4*X₁)^2 ≤ x) (X1 : 1 ≤ X₁)
    (w1 : 1 ≤ w) (g1 : w^2 ≤ logb 2 (8*x)) (g2 : w^2 ≤ logb 2 (logb 2 (8*x))) :
    10 ≤ log x ^ (9/10:ℝ) ∧ w ≤ 2*log x ^ (9/10:ℝ) ∧
      exp (4*log x ^ (9/10:ℝ)) ≤ Real.sqrt x ∧ 4*X₁ ≤ Real.sqrt x ∧ Real.sqrt x ≤ x ∧
      Real.sqrt x * Real.sqrt x = x ∧
      1 ≤ (log (log (Real.sqrt x)) - log (log (exp (4*log x ^ (9/10:ℝ)))) - 2) / (12*w) := by
  have x0 : 0 < x := (exp_pos _).trans_le x1
  have t1 : exp 100000 ≤ log x := by
    have := log_le_log (exp_pos _) x1; rwa [log_exp] at this
  have t30 : (2:ℝ)^30 ≤ log x :=
    two_pow_30.le.trans ((exp_le_exp.mpr (by norm_num : (1000:ℝ) ≤ 100000)).trans t1)
  have tpos : 0 < log x := lt_of_lt_of_le (by positivity) t30
  have L1 : 100000 ≤ log (log x) := by
    have := log_le_log (exp_pos _) t1; rwa [log_exp] at this
  obtain ⟨u1,ut,tu⟩ := rpow_facts (t := log x) (by linarith)
  obtain ⟨b1,b2⟩ := logb_bounds x0 (by linarith)
  have l4 : log 4 < 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; have := log_two_lt_d9; push_cast; linarith
  have wsq1 : w^2 ≤ 4*log x := g1.trans b1
  have wsq2 : w^2 ≤ 2*log (log x) + 3 := by linarith
  generalize hu : log x ^ (9/10:ℝ) = u at u1 ut tu ⊢
  generalize hL : log (log x) = L at L1 wsq2
  have u10 : 10 ≤ u := by nlinarith
  have w2u : w ≤ 2*u := by nlinarith
  have wL : 12*w ≤ L/10 - 4.1 := by nlinarith
  have logz : log (Real.sqrt x) = log x/2 := log_sqrt x0.le
  have zpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr x0
  have zsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt x0.le
  have z4 : 4*X₁ ≤ Real.sqrt x := Real.le_sqrt_of_sq_le x2
  refine ⟨u10, w2u, ?_, z4, by nlinarith, zsq, ?_⟩
  · rw [← exp_log zpos, logz]
    apply exp_le_exp.mpr
    have := rpow_div (t := log x) 3 (by norm_num at t30 ⊢; linarith)
    rw [hu] at this
    norm_num at this
    linarith
  · rw [log_exp, logz, log_div tpos.ne' (by norm_num), log_mul (by norm_num) (by positivity),
      ← hu, log_rpow tpos, hL, le_div_iff₀ (by linarith)]
    have := log_two_lt_d9
    have : log 2 + log 4 ≤ 2.1 := by linarith
    linarith

/-- One auxiliary prime: the conditions of `FourTuples` at `p`. -/
theorem per_prime {c X₀ X₁ : ℝ}
    (hX : ∀ X ≥ X₀, ∃ V : Finset ℕ, c*X ≤ V.card ∧
      ∀ n ∈ V, Odd n ∧ (n:ℝ) ≤ 4*X ∧ ∃ d, FourTuple n d ∧ (d:ℝ) ≤ 11*Yof X^2)
    (X01 : X₀ ≤ X₁) (X1 : 1 ≤ X₁) {x s p : ℕ} {u z : ℝ} (zpos : 0 < z) (zsq : z*z = x)
    (z4 : 4*X₁ ≤ z) (zx : z ≤ x) (u10 : 10 ≤ u) (w2u : (2:ℝ)^s ≤ 2*u) (Yx : Yof x = exp u)
    (hp : p ∈ (Ioc ⌊exp (4*u)⌋₊ ⌊z⌋₊).filter fun p => p.Prime ∧ 2^(s+1) ∣ p-1) :
    Auxiliary x s p ∧ ∃ V : Finset ℕ, c/4*x*(1/(p:ℝ)) ≤ V.card ∧
      ∀ n ∈ V, Odd n ∧ p*n ≤ x ∧ ∃ d, FourTuple n d ∧ d*2^s ≤ p := by
  obtain ⟨hI, pr, dv⟩ := mem_filter.mp hp
  obtain ⟨plo, phi⟩ := mem_Ioc.mp hI
  have yp : exp (4*u) < p := Nat.lt_of_floor_lt plo
  have pz : (p:ℝ) ≤ z := (Nat.cast_le.mpr phi).trans (Nat.floor_le zpos.le)
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast pr.one_lt.le
  have odd : Odd p := by
    have : 2 ∣ p - 1 := (dvd_pow_self 2 (by omega)).trans dv
    have := pr.two_le
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨⟨pr, odd, ?_, by rwa [← pow_succ']⟩, ?_⟩
  · exact_mod_cast (pz.trans zx)
  have p0 : (0:ℝ) < p := by linarith
  have x0 : (0:ℝ) < x := by nlinarith
  generalize hXdef : (x:ℝ)/(4*p) = X
  have Xz : z/4 ≤ X := by
    rw [← hXdef, le_div_iff₀ (by positivity)]
    nlinarith
  have XX : X₁ ≤ X := by linarith
  have Xx : X ≤ x := by
    rw [← hXdef, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨V, card, good⟩ := hX X (X01.trans XX)
  refine ⟨V, ?_, fun n hn => ?_⟩
  · calc c/4*x*(1/(p:ℝ)) = c*X := by rw [← hXdef]; field_simp
      _ ≤ _ := card
  obtain ⟨on, n4, d, tup, dle⟩ := good n hn
  refine ⟨on, ?_, d, tup, ?_⟩
  · have e : 4*X = x/p := by rw [← hXdef]; field_simp
    rw [e, le_div_iff₀ p0] at n4
    have : (p:ℝ)*n ≤ x := by linarith
    exact_mod_cast this
  · have Ym : Yof X ≤ Yof x := Yof_mono (X1.trans XX) Xx
    have Y0 := Yof_pos X
    have q2 : 22*u ≤ exp (2*u) := by
      have := quadratic_le_exp_of_nonneg (x := 2*u) (by linarith)
      nlinarith
    have eu : exp u ^ 2 * exp (2*u) = exp (4*u) := by
      rw [sq, ← exp_add, ← exp_add]; ring_nf
    have dY : (d:ℝ) ≤ 11*Yof x^2 := dle.trans (by gcongr)
    have : (d:ℝ)*2^s < p := by
      calc (d:ℝ)*2^s ≤ (11*Yof x^2)*(2*u) :=
            mul_le_mul dY w2u (by positivity) (by positivity)
        _ = exp u ^ 2 * (22*u) := by rw [Yx]; ring
        _ ≤ exp u ^ 2 * exp (2*u) := mul_le_mul_of_nonneg_left q2 (by positivity)
        _ = exp (4*u) := eu
        _ < p := yp
    exact_mod_cast this.le

/-- `FourTuples` from the two moments and Siegel-Walfisz. -/
theorem fourTuples (m1 : FirstMoment) (m2 : SecondMoment) (sw : RecipAP) : FourTuples := by
  intro C
  obtain ⟨c,hc,X₀,hX⟩ := scale_count m1 m2
  refine ⟨c/4, by positivity, ?_⟩
  have g1 := tendsto_eight.eventually (eventually_gap_pow_le_iterated_log C 2 1)
  have g2 := tendsto_eight.eventually (eventually_gap_pow_le_iterated_log C 2 2)
  have hs := tendsto_y.eventually sw
  have big := tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (max (exp (exp 100000)) ((4*max X₀ 1)^2))
  filter_upwards [g1, g2, hs, big] with x g1 g2 hs big
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id] at g1 g2
  have sc : scale C x = C*3^logStar ((8*x:ℕ):ℝ) := rfl
  rw [sc]
  generalize C*3^logStar ((8*x:ℕ):ℝ) = s at g1 g2 ⊢
  have e8 : ((8*x:ℕ):ℝ) = 8*(x:ℝ) := by push_cast; ring
  rw [e8] at g1 g2
  obtain ⟨u10, w2u, yz, z4, zx, zsq, ratio⟩ := window (le_of_max_le_left big)
    (le_of_max_le_right big) (le_max_right _ _) (one_le_pow₀ (by norm_num)) g1 g2
  have recipP := hs _ yz (s+1) (by omega) (by
    rw [log_exp, pow_succ]; linarith)
  rw [Nat.add_sub_cancel] at recipP
  exact ⟨_, ratio.trans recipP, fun p hp => per_prime hX (le_max_left _ _) (le_max_right _ _)
    (Real.sqrt_pos.mpr (by linarith [exp_pos (exp 100000), le_of_max_le_left big]))
    zsq z4 zx u10 w2u rfl hp⟩

/-- H(16m) for a positive proportion of odd m, from the matrix input of the
library, the two moments of four-density.tex and Siegel-Walfisz. -/
theorem four_doublings {κ n₀ : ℕ} (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (m1 : FirstMoment) (m2 : SecondMoment) (sw : RecipAP) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (oddOrders16 x).card :=
  Young.Headlines.four_doublings smooth (fourTuples m1 m2 sw)

end Young.Review
