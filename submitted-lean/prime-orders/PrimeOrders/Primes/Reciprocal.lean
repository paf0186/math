import PrimeOrders.Primes.Counting
import WithBV.PNTAP
import Mathlib.NumberTheory.AbelSummation

/- Reciprocal sums for the primes paper, equation (7) and the bands
   used in (10). In Abel summation one needs the count at every real
   endpoint, so we use the general endpoint form of the estimate from
   WithBV.DyadicPNT, proved in WithBV.PNTAP. -/
open Filter Finset MeasureTheory
open Real (log)
open scoped Classical
noncomputable section

namespace Young.PrimeOrders.Primes
namespace Reciprocal

private def density (t : Real) := 1 / log t

private def li (x : Real) := intervalIntegral density 2 x volume

private theorem density_int {a b : Real} (ha : 2 <= a) (hab : a <= b) :
    IntervalIntegrable density volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith : Ne t 0))
    (Real.log_pos ht1).ne').continuousWithinAt

private theorem li_deriv {t : Real} (ht : 2 <= t) :
    HasDerivAt li (1 / log t) t := by
  have hm : Measurable density := by unfold density; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (density_int le_rfl ht)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_const.div (Real.continuousAt_log (by linarith : Ne t 0))
      (Real.log_pos (by linarith : 1 < t)).ne')

private theorem li_floor {x : Real} (hx : 2 <= (Nat.floor x : Real))
    (hl : 1 <= log (Nat.floor x)) :
    |li (Nat.floor x) - li x| <= 1 := by
  have xf := Nat.lt_floor_add_one x
  have xp : 0 < x := Nat.pos_of_floor_pos
    (by exact_mod_cast (show (0 : Real) < Nat.floor x by linarith))
  have fx := Nat.floor_le xp.le
  have bd (t : Real) (ht : Membership.mem (Set.uIoc (Nat.floor x : Real) x) t) :
      Norm.norm (density t) <= 1 := by
    rw [Set.uIoc_of_le fx] at ht
    have h := hl.trans (Real.log_le_log (by linarith) ht.1.le)
    rw [density, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const bd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr fx)] at h
  unfold li
  rw [abs_sub_comm, <- intervalIntegral.integral_add_adjacent_intervals
    (density_int le_rfl hx) (density_int hx fx), add_sub_cancel_left]
  linarith

private def coeff (q p : Nat) : Real :=
  if p.Prime /\ Dvd.dvd q (p-1) then 1 else 0

private def count (q : Nat) (t : Real) : Real :=
  (Icc 0 (Nat.floor t)).sum (coeff q)

private theorem count_eq (q : Nat) (t : Real) :
    count q t = Young.Analytic.classCount q (Nat.floor t) 1 := by
  have same (p : Nat) : (p.Prime /\ Dvd.dvd q (p-1)) <->
      (p.Prime /\ (p : ZMod q) = 1) := by
    by_cases hp : p.Prime
    case neg => simp [hp]
    rw [and_iff_right hp, and_iff_right hp, eq_comm, <- Nat.cast_one (R := ZMod q),
      ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hp.one_le]
  unfold count coeff Young.Analytic.classCount
  simp only [same, range_eq_Ico, Ico_add_one_right_eq_Icc, sum_boole]

private def expected (q : Nat) (t : Real) := li t / q.totient

private def err (q : Nat) (t : Real) := count q t - expected q t

/-- Extend the progression estimate from floor x to x. The uniform
    range q <= log x is contained in q^4 <= floor x for large x. -/
private theorem count_bound :
    Exists fun C : Real => 0 < C /\ Filter.Eventually (fun x : Real =>
      forall q : Nat, 1 <= q -> (q : Real) <= log x ->
        |err q x| <= C * x / log x ^ 2) atTop := by
  refine (Young.Analytic.pntAP 2).elim fun K hK => ?_
  refine hK.elim fun N pnt => ?_
  refine Exists.intro (4 * |K| + 1) (And.intro (by positivity) ?_)
  have small := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (by norm_num : (0 : Real) < 1)
  filter_upwards [small, eventually_ge_atTop (N : Real), eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with x sm nx hx lx
  intro q hq qx
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  have fx := Nat.floor_le xp.le
  have xf := Nat.lt_floor_add_one x
  have hf : 2 <= (Nat.floor x : Real) := by linarith
  have half : log x / 2 <= log (Nat.floor x) := by
    have h := Real.log_le_log xp (show x <= (Nat.floor x : Real)^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have lf : 1 <= log (Nat.floor x) := by linarith
  have s4 : log x ^ 4 <= x := by
    simpa only [id, Real.norm_eq_abs, abs_of_pos xp, abs_of_pos (pow_pos lp 4),
      one_mul] using sm
  have q4 : q^4 <= Nat.floor x := by
    apply Nat.le_floor
    push_cast
    exact le_trans (by gcongr) s4
  have one : 1 <= x / log x ^ 2 := by
    apply (one_le_div (by positivity : 0 < log x ^ 2)).mpr
    exact le_trans (by gcongr <;> linarith) s4
  have p := pnt (Nat.floor x) (Nat.le_floor nx) q hq q4 1
  rw [Units.val_one] at p
  have main : |count q x - expected q (Nat.floor x)| <=
      4 * |K| * x / log x ^ 2 := by
    rw [count_eq]
    refine p.trans ?_
    calc
      _ <= |K| * (Nat.floor x) / log (Nat.floor x) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (sq_nonneg _)
      _ <= |K| * x / (log x / 2) ^ 2 := by gcongr
      _ = _ := by ring
  have phi : (1 : Real) <= q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have rest : |expected q (Nat.floor x) - expected q x| <= x / log x ^ 2 := by
    rw [expected, expected, <- sub_div, abs_div, abs_of_pos (by linarith : (0 : Real) < q.totient)]
    exact (div_le_self (abs_nonneg _) phi).trans ((li_floor hf lf).trans one)
  exact (abs_sub_le (count q x) (expected q (Nat.floor x)) (expected q x)).trans
    ((add_le_add main rest).trans_eq (by ring))

private def weight (t : Real) := Inv.inv t

private theorem weight_cont {y z : Real} (hy : 2 <= y) :
    ContinuousOn (deriv weight) (Set.Icc y z) := by
  unfold weight
  rw [deriv_inv']
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private theorem abel {y z : Real} (hy : 2 <= y) (yz : y <= z) (q : Nat) :
    recip (fills q y z) = weight z * count q z - weight y * count q y -
      intervalIntegral (fun t => deriv weight t * count q t) y z volume := by
  have diff (t : Real) (ht : Membership.mem (Set.Icc y z) t) :
      DifferentiableAt Real weight t :=
    (hasDerivAt_inv (by linarith [ht.1] : Ne t 0)).differentiableAt
  have h := sum_mul_eq_sub_sub_integral_mul (coeff q) (by linarith : 0 <= y) yz
    diff (weight_cont hy).integrableOn_Icc
  rw [intervalIntegral.integral_of_le yz]
  refine Eq.trans ?_ h
  unfold recip fills
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  simp [coeff, weight, one_div]

/-- The boundary term from li minus the desired main term has derivative
    equal to the continuous part of the Abel integrand. -/
private theorem main_deriv (q : Nat) {t : Real} (ht : 2 <= t) :
    HasDerivAt (fun x => weight x * expected q x - log (log x) / q.totient)
      (deriv weight t * expected q t) t := by
  have tp : 0 < t := by linarith
  have lp := Real.log_pos (by linarith : 1 < t)
  have dw : HasDerivAt weight (deriv weight t) t :=
    (hasDerivAt_inv tp.ne').differentiableAt.hasDerivAt
  have d := (dw.mul ((li_deriv ht).div_const (q.totient : Real))).sub
    (((Real.hasDerivAt_log tp.ne').log lp.ne').div_const (q.totient : Real))
  convert d using 1 <;> try rfl
  unfold weight expected
  ring

private theorem abel_err {y z : Real} (hy : 2 <= y) (yz : y <= z) (q : Nat) :
    recip (fills q y z) - (log (log z) - log (log y)) / q.totient =
      weight z * err q z - weight y * err q y -
        intervalIntegral (fun t => deriv weight t * err q t) y z volume := by
  have ic : IntervalIntegrable (fun t => deriv weight t * count q t) volume y z := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le yz]
    exact integrableOn_mul_sum_Icc (coeff q) (by linarith : 0 <= y)
      (weight_cont hy).integrableOn_Icc
  have ie : IntervalIntegrable (fun t => deriv weight t * expected q t) volume y z := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le yz]
    refine (weight_cont hy).mul ?_
    intro t ht
    exact ((li_deriv (hy.trans ht.1)).div_const (q.totient : Real)).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => main_deriv q (by rw [Set.uIcc_of_le yz] at ht; exact hy.trans ht.1)) ie
  simp only [err, mul_sub]
  rw [intervalIntegral.integral_sub ic ie, h, abel hy yz]
  ring

/-- The integral of the error is bounded independently of z. -/
private theorem integral_bound {y z C : Real} (hy : 2 <= y) (yz : y <= z)
    (hc : 0 < C) (q : Nat)
    (h : forall t : Real, y <= t -> |err q t| <= C * t / log t ^ 2) :
    |intervalIntegral (fun t => deriv weight t * err q t) y z volume| <= C / log y := by
  let g := fun t : Real => C / (t * log t ^ 2)
  have gi : IntervalIntegrable g volume y z := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le yz]
    intro t ht
    have tp : 0 < t := by linarith [ht.1]
    have lp := Real.log_pos (by linarith [ht.1] : 1 < t)
    apply ContinuousAt.continuousWithinAt
    unfold g
    fun_prop (disch := positivity)
  have dg (t : Real) (ht : Membership.mem (Set.uIcc y z) t) :
      HasDerivAt (fun u => -(C / log u)) (g t) t := by
    rw [Set.uIcc_of_le yz] at ht
    have tp : 0 < t := by linarith [ht.1]
    have lp := Real.log_pos (by linarith [ht.1] : 1 < t)
    have d := ((hasDerivAt_const t C).div (Real.hasDerivAt_log tp.ne') lp.ne').neg
    convert d using 1
    unfold g
    ring
  rw [<- Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le yz
    (Eventually.of_forall fun t ht => ?majorant) gi).trans ?integral
  case majorant =>
    have tp : 0 < t := by linarith [ht.1]
    unfold weight
    rw [Real.norm_eq_abs, deriv_inv, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < Inv.inv (t^2))]
    calc
      _ <= Inv.inv (t^2) * (C * t / log t ^ 2) :=
        mul_le_mul_of_nonneg_left (h t ht.1.le) (by positivity)
      _ = g t := by unfold g; field_simp
  case integral =>
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dg gi]
    have zp := Real.log_pos (by linarith : 1 < z)
    linarith [show 0 <= C / log z by positivity]

private theorem recip_bound {y z C : Real} (hy : 2 <= y) (ly : 1 <= log y) (yz : y <= z)
    (hc : 0 < C) (q : Nat)
    (h : forall t : Real, y <= t -> |err q t| <= C * t / log t ^ 2) :
    |recip (fills q y z) - (log (log z) - log (log y)) / q.totient| <=
      3 * C / log y := by
  have endpoint (t : Real) (ht : y <= t) : |weight t * err q t| <= C / log y := by
    have tp : 0 < t := by linarith
    have le := Real.log_le_log (by linarith : 0 < y) ht
    have lg : log y <= log t ^ 2 := by nlinarith
    rw [weight, abs_mul, abs_of_pos (by positivity : 0 < Inv.inv t)]
    calc
      _ <= Inv.inv t * (C * t / log t ^ 2) :=
        mul_le_mul_of_nonneg_left (h t ht) (by positivity)
      _ = C / log t ^ 2 := by field_simp
      _ <= _ := div_le_div_of_nonneg_left hc.le (by linarith) lg
  rw [abel_err hy yz]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (endpoint z yz) (endpoint y le_rfl)))
    (integral_bound hy yz hc q h)).trans_eq ?_
  ring

private theorem telescope {m n : Nat} (mn : m <= n) :
    (Ioc m n).sum (fun r => 1 / ((r : Real)-1) - 1 / (r : Real)) =
      1 / (m : Real) - 1 / (n : Real) := by
  refine Nat.le_induction ?base ?step n mn
  case base => simp
  case step =>
    intro n hn ih
    rw [sum_Ioc_succ_top hn, ih]
    push_cast
    rw [add_sub_cancel_right]
    ring

/-- Over all integers the change of weight telescopes. The restriction
    to primes in one class only decreases this nonnegative sum. -/
private theorem correction {y z : Real} (hy : 2 <= y) (yz : y <= z) (q : Nat) :
    |massT (fills q y z) - recip (fills q y z)| <= 1 / log y := by
  have yp : 0 < y := by linarith
  have nonneg (r : Nat) (hr : Membership.mem (Ioc (Nat.floor y) (Nat.floor z)) r) :
      0 <= 1 / ((r : Real)-1) - 1 / (r : Real) := by
    have yr := (Nat.floor_lt yp.le).mp (mem_Ioc.mp hr).1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  rw [massT, recip, fills, <- sum_sub_distrib]
  rw [abs_of_nonneg (sum_nonneg fun r hr => nonneg r (mem_filter.mp hr).1)]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun r hr _ => nonneg r hr)).trans ?_
  rw [telescope (Nat.floor_mono yz)]
  refine (sub_le_self _ (by positivity)).trans ?_
  apply one_div_le_one_div_of_le (Real.log_pos (by linarith))
  linarith [Real.log_le_sub_one_of_pos yp, Nat.lt_floor_add_one y]

end Reciprocal

open Reciprocal in
/-- For all large y the mass in (y,z] has an error at most C / log y,
    with the same C for every z >= y and every dyadic q <= log y. -/
theorem reciprocal_estimate : ReciprocalEstimate := by
  refine count_bound.elim fun C data => ?_
  have hc := data.1
  refine Exists.intro (1 + 3 * C) (And.intro (by positivity) ?_)
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_forall_ge_atTop.mpr data.2] with y hy ly large
  intro z yz q dy qy
  have hq : 1 <= q := dy.elim fun k hk => by rw [hk]; exact Nat.one_le_two_pow
  have bound (t : Real) (ht : y <= t) : |err q t| <= C * t / log t ^ 2 :=
    large t ht q hq (qy.trans (Real.log_le_log (by linarith) ht))
  exact (abs_sub_le _ (recip (fills q y z)) _).trans
    ((add_le_add (correction hy yz q) (recip_bound hy ly yz hc q bound)).trans_eq
      (by ring))

end Young.PrimeOrders.Primes
