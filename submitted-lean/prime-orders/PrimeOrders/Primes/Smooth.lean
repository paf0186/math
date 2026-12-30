import PrimeOrders.Primes.Smoothing
import PrimeOrders.Theta
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/- Smooth counts in reduced classes and the size of a sample with
   prescribed valuation. See the primes paper, (12) and
   the paragraph after its proof. -/
open Filter Finset MeasureTheory
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
namespace Smooth

theorem weight_bound {w : Real -> Real} (hw : Weight w) :
    Exists fun M : Real => 0 < M /\ forall t : Real, w t <= M := by
  refine ((hw.1 0).continuous.bounded_above_of_compact_support hw.2.1).elim fun B hB => ?_
  refine Exists.intro (max 1 B) (And.intro (by positivity) fun t => ?_)
  exact (le_abs_self _).trans ((hB t).trans (le_max_right _ _))

/-- The displacement of the line costs the constant exp 1. -/
theorem power {x : Real} (hx : 0 < x) (hl : 0 < Real.log x) :
    x^(abscissa x) = Real.sqrt x * Real.exp 1 := by
  have he : x^(1 / Real.log x) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx, mul_one_div, div_self hl.ne']
  rw [abscissa, Real.rpow_add hx, <- Real.sqrt_eq_rpow, he]

/-- Use one decay constant for the transforms on all shifted lines. -/
theorem character_bound (shift : MellinShift) (poles : PoleIntegral)
    {w : Real -> Real} (hw : Weight w) :
    Exists fun D : Real => 0 < D /\ forall x : Real, Real.exp 4 <= x ->
      forall (q : Nat) [NeZero q], Dyadic q -> (q : Real) <= x ->
      forall chi : DirichletCharacter Complex q,
        Norm.norm (psiSmooth chi x w - (if chi = 1 then (x : Complex) else 0)) <=
          D * Real.sqrt x * Real.log x := by
  refine poles.elim fun C hC => ?_
  refine (shift w hw).1.elim fun A hA => ?_
  have cp := hC.1
  have ap := hA.1
  refine Exists.intro (Real.exp 1 / (2 * Real.pi) * (C*A))
    (And.intro (by positivity) ?_)
  intro x hx q inst hq hqx chi
  have xp := (Real.exp_pos _).trans_le hx
  have hl : 4 <= Real.log x := (Real.le_log_iff_exp_le xp).mpr hx
  have lp : 0 < Real.log x := by linarith
  have lo : 1/2 <= abscissa x := le_add_of_nonneg_right (by positivity)
  have hi : abscissa x <= 2 := by
    unfold abscissa
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : Real) < 4) hl]
  have eq := (shift w hw).2 x hx q hq hqx chi
  have b := hC.2 x hx q hq hqx chi A _ ap (hA.2 _ lo hi) eq.1
  rw [eq.2, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), power xp lp]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
  ring

/-- Include all the prime powers when applying character orthogonality. -/
def classSum (x : Real) (q a : Nat) (w : Real -> Real) : Real :=
  (Icc 1 (Nat.floor x)).sum fun n =>
    if (a : ZMod q) = n then vonMangoldt n * w (n/x) else 0

variable {q a : Nat} [NeZero q]

theorem orthogonality (ha : Nat.Coprime a q) (x : Real) (w : Real -> Real) :
    univ.sum (fun chi : DirichletCharacter Complex q =>
      chi (Inv.inv (a : ZMod q)) *
        (psiSmooth chi x w - (if chi = 1 then (x : Complex) else 0))) =
    (q.totient : Complex) * ((classSum x q a w - x / q.totient : Real) : Complex) := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hi : IsUnit (Inv.inv (a : ZMod q)) :=
    IsUnit.of_mul_eq_one (a : ZMod q) (by rw [mul_comm, ZMod.mul_inv_of_unit _ hu])
  have hp : Ne (q.totient : Complex) 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have cancel : (q.totient : Complex) * ((x : Complex) / q.totient) = x := by field_simp
  have principal : univ.sum (fun chi : DirichletCharacter Complex q =>
      chi (Inv.inv (a : ZMod q)) * (if chi = 1 then (x : Complex) else 0)) = x := by
    rw [sum_eq_single_of_mem 1 (mem_univ _) (fun chi _ hc => by simp [hc])]
    simp [MulChar.one_apply hi]
  let f := fun n : Nat => ((vonMangoldt n * w (n/x) : Real) : Complex)
  have weighted (chi : DirichletCharacter Complex q) :
      psiSmooth chi x w = (Icc 1 (Nat.floor x)).sum (fun n => f n * chi n) := by
    apply sum_congr rfl
    intro n _
    rw [show f n = (vonMangoldt n : Complex) * (w (n/x) : Complex) from Complex.ofReal_mul _ _,
      mul_right_comm]
  have orth := BombieriVinogradov.DirichletCharacter.sum_characters_weighted_eq_totient_mul_residue
    (ZMod.unitOfCoprime a ha) (Icc 1 (Nat.floor x)) f
  rw [ZMod.coe_unitOfCoprime] at orth
  simp_rw [weighted, mul_sub]
  rw [sum_sub_distrib, orth, principal, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, mul_sub, cancel]
  simp only [classSum, Complex.ofReal_sum, apply_ite, Complex.ofReal_zero, f]

/-- The totient in the main term also normalizes the sum of the errors. -/
theorem class_bound (ha : Nat.Coprime a q) {x B : Real} {w : Real -> Real}
    (bound : forall chi : DirichletCharacter Complex q,
      Norm.norm (psiSmooth chi x w - (if chi = 1 then (x : Complex) else 0)) <= B) :
    |classSum x q a w - x / q.totient| <= B := by
  have hp : (0 : Real) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have card : (univ : Finset (DirichletCharacter Complex q)).card = q.totient := by
    rw [card_univ, <- Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  let D := classSum x q a w - x / q.totient
  change |D| <= B
  apply le_of_mul_le_mul_left _ hp
  rw [<- Real.norm_eq_abs, <- Complex.norm_real, <- Complex.norm_natCast q.totient,
    <- norm_mul, <- orthogonality ha x w]
  refine (norm_sum_le _ _).trans (le_trans (b := univ.sum
    (fun _ : DirichletCharacter Complex q => B)) ?_ ?_)
  . apply sum_le_sum
    intro chi _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (DirichletCharacter.norm_le_one _ _)).trans (bound chi)
  . rw [sum_const, card, nsmul_eq_mul, Complex.norm_natCast]

/-- A single Chebyshev bound covers all the proper powers in every class. -/
theorem remove_powers {w : Real -> Real} (hw : Weight w) {M : Real} (hM : 0 < M)
    (upper : forall t : Real, w t <= M) {x : Real} (hx : 1 <= x) (q a : Nat) :
    |thetaSmooth x q a w - classSum x q a w| <= 2*M * Real.sqrt x * Real.log x := by
  calc
    _ <= (Chebyshev.psi x - Chebyshev.theta x) * M := by
      have interval : Icc 1 (Nat.floor x) = Ioc 0 (Nat.floor x) :=
        Icc_succ_left_eq_Ioc 0 _
      rw [classSum, thetaSmooth, sum_filter, <- sum_sub_distrib,
        interval, Chebyshev.psi_sub_theta_eq_sum_not_prime,
        sum_filter, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
      have he : Nat.ModEq q n a <-> (a : ZMod q) = n :=
        (ZMod.natCast_eq_natCast_iff n a q).symm.trans eq_comm
      by_cases hp : n.Prime
      . simp [hp, he, ArithmeticFunction.vonMangoldt_apply_prime hp]
      . have hn : 0 <= vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        have hw' := hw.2.2.2.1 (n/x)
        simp only [hp, false_and, ite_false, not_false_eq_true, ite_true, zero_sub, abs_neg]
        split
        . rw [abs_of_nonneg (mul_nonneg hn hw')]
          exact mul_le_mul_of_nonneg_left (upper _) hn
        . rw [abs_zero]
          exact mul_nonneg hn hM.le
    _ <= (2 * Real.sqrt x * Real.log x) * M :=
      mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le hx) hM.le
    _ = _ := by ring

end Smooth

open Smooth in
/-- Equation (12) with a constant uniform in the modulus and residue. -/
theorem smooth_count : MellinShift -> PoleIntegral -> SmoothCount := by
  intro shift poles w hw
  refine (character_bound shift poles hw).elim fun D hD => ?_
  refine (weight_bound hw).elim fun M hM => ?_
  have dp := hD.1
  have mp := hM.1
  refine Exists.intro (2*M + D) (And.intro (by positivity) ?_)
  filter_upwards [eventually_ge_atTop (Real.exp 4), eventually_ge_atTop 1]
    with x hx hx1 q a hq hqx ha
  have : NeZero q := hq.elim fun k hk => by rw [hk]; exact NeZero.of_pos (by positivity)
  refine (abs_sub_le _ (classSum x q a w) _).trans ?_
  refine (add_le_add (remove_powers hw mp hM.2 hx1 q a)
    (class_bound ha (hD.2 x hx q hq hqx))).trans_eq ?_
  ring

namespace Smooth

/-- Center the support at 3/4 with radius 1/8, leaving both endpoints out. -/
theorem exists_weight : Exists fun w => Weight w := by
  let b : ContDiffBump (3/4 : Real) :=
    { rIn := 1/16, rOut := 1/8, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  refine Exists.intro (b.normed volume) (And.intro (fun n => b.contDiff_normed (n := n))
    (And.intro b.hasCompactSupport_normed (And.intro ?_
      (And.intro b.nonneg_normed b.integral_normed))))
  intro y hy
  rw [b.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
  change -(1/8 : Real) <= y - 3/4 /\ y - 3/4 <= 1/8 at hy
  constructor <;> linarith [hy.1, hy.2]

theorem reduced_class {j : Nat} (hj : 1 <= j) : Nat.Coprime (2^j+1) (2^(j+1)) := by
  have he : Even (2^j : Nat) := even_two.pow_of_ne_zero (by omega)
  exact (Nat.coprime_two_right.mpr he.add_one).pow_right _

/-- In this class the cofactor of 2^j is exactly 2*k+1. -/
theorem valuation {p j : Nat} (hp : p.Prime) (hj : 1 <= j)
    (h : Nat.ModEq (2^(j+1)) p (2^j+1)) : Odd p /\ Exact j p := by
  have ht : 2 <= (2 : Nat)^j := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have lo : 2^j+1 <= p := h.symm.le_of_lt_add (by rw [pow_succ]; omega)
  refine And.intro (hp.odd_iff.mpr (by omega)) ?_
  refine ((Nat.modEq_iff_exists_eq_add lo).mp h.symm).elim fun k hk => ?_
  refine Exists.intro (2*k+1) (And.intro (odd_two_mul_add_one k) ?_)
  rw [hk, pow_succ]
  ring

/-- Each prime counted by the weighted sum contributes at most M log x. -/
theorem sample_upper {w : Real -> Real} {M : Real} (hM : 0 < M)
    (upper : forall t : Real, w t <= M) {x : Real} (hx : 1 <= x)
    {j : Nat} (hj : 1 <= j) :
    thetaSmooth x (2^(j+1)) (2^j+1) w <= countAt (fun _ => True) x j * (M * Real.log x) := by
  let s := (Icc 1 (Nat.floor x)).filter fun p =>
    p.Prime /\ Nat.ModEq (2^(j+1)) p (2^j+1)
  have hl := Real.log_nonneg hx
  calc
    _ <= s.sum (fun _ => M * Real.log x) := by
      apply sum_le_sum
      intro p h
      have bounds := mem_Icc.mp (mem_filter.mp h).1
      have p1 : (1 : Real) <= p := by exact_mod_cast bounds.1
      have px : (p : Real) <= x := (Nat.cast_le.mpr bounds.2).trans
        (Nat.floor_le (by linarith : 0 <= x))
      rw [mul_comm]
      exact mul_le_mul (upper _) (Real.log_le_log (by linarith) px)
        (Real.log_nonneg p1) hM.le
    _ <= _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM.le hl)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro p h
      have mem := mem_filter.mp h
      have good := valuation mem.2.1 hj mem.2.2
      simp only [oddPrimes, Young.Results.primes, mem_filter]
      exact And.intro (And.intro (And.intro mem.1 mem.2.1) good.1)
        (And.intro good.2 trivial)

/-- The same cutoff puts the modulus below x and saves half the main term. -/
theorem small_modulus {C x a : Real} (hc : 0 < C) (hx : 1 <= x)
    (hl : 2 * (1/(2*C)) <= Real.log x) (ha : 0 < a)
    (cap : a <= 1/(2*C) * Real.sqrt x / Real.log x) :
    a*2 <= x /\ C * Real.sqrt x * Real.log x <= x/a/2 := by
  have lp : 0 < Real.log x := lt_of_lt_of_le (by positivity) hl
  have xp : 0 < x := by linarith
  constructor
  . calc
      _ <= 1/(2*C) * Real.sqrt x / Real.log x * 2 :=
        mul_le_mul_of_nonneg_right cap (by norm_num)
      _ <= Real.sqrt x := by
        apply le_of_mul_le_mul_right _ lp
        calc
          _ = Real.sqrt x * (2 * (1/(2*C))) := by field_simp
          _ <= _ := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
      _ <= x := Real.sqrt_le_iff.mpr (And.intro xp.le (by nlinarith))
  . apply le_of_mul_le_mul_right _ ha
    calc
      _ <= C * Real.sqrt x * Real.log x * (1/(2*C) * Real.sqrt x / Real.log x) :=
        mul_le_mul_of_nonneg_left cap (by positivity)
      _ = (Real.sqrt x)^2 / 2 := by field_simp
      _ = _ := by rw [Real.sq_sqrt xp.le]; field_simp

end Smooth

open Smooth in
/-- A lower bound uniform up to a constant times sqrt x / log x. -/
theorem sample_lower : SmoothCount -> SampleLower := by
  intro count
  refine exists_weight.elim fun w hw => ?_
  refine (weight_bound hw).elim fun M hM => ?_
  refine (count w hw).elim fun C hC => ?_
  have mp := hM.1
  have cp := hC.1
  refine Exists.intro (1/(2*M)) (Exists.intro (1/(2*C))
    (And.intro (by positivity) (And.intro (by positivity) ?_)))
  filter_upwards [hC.2, eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * (1/(2*C))))]
    with x estimate hx hl j hj cap
  have lp : 0 < Real.log x := lt_of_lt_of_le (by positivity) hl
  have small := small_modulus cp hx hl (by positivity) cap
  have qx : ((2^(j+1) : Nat) : Real) <= x := by
    rw [pow_succ]
    exact_mod_cast small.1
  have err := estimate (2^(j+1)) (2^j+1) (Exists.intro (j+1) rfl) qx (reduced_class hj)
  have tot : ((2^(j+1) : Nat).totient : Real) = 2^j := by
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  rw [tot] at err
  have low : x / (2 : Real)^j / 2 <= thetaSmooth x (2^(j+1)) (2^j+1) w := by
    linarith only [(abs_le.mp err).1, small.2]
  apply le_of_mul_le_mul_right _ (mul_pos mp lp)
  refine le_trans ?_ (low.trans (sample_upper mp hM.2 hx hj))
  exact le_of_eq (by field_simp)

end Young.PrimeOrders.Primes
