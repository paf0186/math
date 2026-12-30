import PrimeOrders.Primes.Smoothing
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/- Integrate the exponential by parts on each unit interval. The distance
   of the line from a pole is at least 1 / log x, so the factor 1 / log x
   pays for both endpoints and for differentiating the reciprocal. -/

open Filter MeasureTheory
noncomputable section
namespace Young.PrimeOrders.Primes
namespace Poles

def osc (L t : Real) : Complex :=
  Complex.exp (Complex.I * (t : Complex) * (L : Complex))

theorem osc_norm (L t : Real) : Norm.norm (osc L t) = 1 := by
  simp [osc, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem osc_deriv (L t : Real) :
    HasDerivAt (osc L) (osc L t * (Complex.I * (L : Complex))) t := by
  unfold osc
  simpa only [Complex.ofReal_one, mul_one] using!
    ((((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).mul_const (L : Complex)).cexp)

theorem osc_continuous (L : Real) : Continuous (osc L) :=
  continuous_iff_continuousAt.mpr fun t => (osc_deriv L t).continuousAt

/-- Integration by parts on a unit interval, with the two endpoint terms. -/
theorem oscillatory_bound {L a : Real} (hL : 0 < L) {u v : Real -> Complex}
    (hu : forall t, HasDerivAt u (v t) t) (hv : Continuous v) :
    Norm.norm (intervalIntegral (fun t => u t * osc L t) a (a+1) volume) * L <=
      Norm.norm (u (a+1)) + Norm.norm (u a) +
        Norm.norm (intervalIntegral (fun t => v t * osc L t) a (a+1) volume) := by
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hu t) (fun t _ => osc_deriv L t)
    (hv.intervalIntegrable a (a+1))
    (((osc_continuous L).mul continuous_const).intervalIntegrable _ _)
  simp_rw [<- mul_assoc _ _ (Complex.I * (L : Complex))] at e
  rw [intervalIntegral.integral_mul_const] at e
  have hn : Norm.norm (Complex.I * (L : Complex)) = L := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  conv_lhs => rhs; rw [<- hn]
  rw [<- norm_mul, e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  simpa only [norm_mul, osc_norm, mul_one] using
    norm_sub_le (u (a+1) * osc L (a+1)) (u a * osc L a)

def kernel (d y t : Real) : Real := 1 / (d^2 + (t-y)^2)

theorem kernel_continuous {d : Real} (hd : 0 < d) (y : Real) :
    Continuous (kernel d y) := by
  have h : Continuous (fun t : Real => d^2 + (t-y)^2) := by fun_prop
  exact (continuous_const (y := (1 : Real))).div h
    (fun t => (by positivity : 0 < d^2 + (t-y)^2).ne')

/-- The derivative of the reciprocal has this norm. Its total cost is
    bounded independently of the height of the pole. -/
theorem kernel_integral {d : Real} (hd : 0 < d) (y a : Real) :
    intervalIntegral (kernel d y) a (a+1) volume <= Real.pi / d := by
  have hdv (t : Real) : HasDerivAt (fun r => Real.arctan ((r-y)/d) / d)
      (kernel d y t) t := by
    convert (((hasDerivAt_id' t).sub_const y).div_const d).arctan.div_const d using 1
    unfold kernel
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdv t)
    ((kernel_continuous hd y).intervalIntegrable _ _), <- sub_div]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith [Real.arctan_lt_pi_div_two ((a+1-y)/d),
    Real.neg_pi_div_two_lt_arctan ((a-y)/d)]

def recip (b : Real) (z : Complex) (t : Real) : Complex :=
  1 / (verticalPoint b t - z)

def recipDeriv (b : Real) (z : Complex) (t : Real) : Complex :=
  -Complex.I / (verticalPoint b t - z)^2

variable {b L B a : Real} {z : Complex} {f : Real -> Complex}

theorem distance_le (b : Real) (z : Complex) (t : Real) :
    b - z.re <= Norm.norm (verticalPoint b t - z) := by
  apply le_trans _ (Complex.re_le_norm _)
  simp [verticalPoint]

theorem denom_ne (hd : 0 < b - z.re) (t : Real) :
    Ne (verticalPoint b t - z) 0 :=
  norm_pos_iff.mp (hd.trans_le (distance_le b z t))

theorem recip_norm (hL : 0 < L) (hd : 1 / L <= b - z.re) (t : Real) :
    Norm.norm (recip b z t) <= L := by
  rw [recip, norm_div, norm_one]
  exact (one_div_le_one_div_of_le (one_div_pos.mpr hL)
    (hd.trans (distance_le b z t))).trans_eq (one_div_one_div L)

theorem recip_deriv (hd : 0 < b - z.re) (t : Real) :
    HasDerivAt (recip b z) (recipDeriv b z t) t := by
  have hv : HasDerivAt (fun r => verticalPoint b r - z) Complex.I t := by
    simpa [verticalPoint] using
      ((((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_add
        (b : Complex)).sub_const z)
  unfold recip recipDeriv
  simp only [one_div]
  exact hv.fun_inv (denom_ne hd t)

theorem recip_continuous (hd : 0 < b - z.re) : Continuous (recip b z) :=
  continuous_iff_continuousAt.mpr fun t => (recip_deriv hd t).continuousAt

theorem recipDeriv_continuous (hd : 0 < b - z.re) : Continuous (recipDeriv b z) := by
  have h : Continuous (fun t : Real => (verticalPoint b t - z)^2) := by
    unfold verticalPoint
    fun_prop
  exact (continuous_const (y := -Complex.I)).div h
    (fun t => pow_ne_zero _ (denom_ne hd t))

theorem recipDeriv_norm (b : Real) (z : Complex) (t : Real) :
    Norm.norm (recipDeriv b z t) = kernel (b-z.re) z.im t := by
  rw [recipDeriv, norm_div, norm_neg, Complex.norm_I, norm_pow, Complex.sq_norm,
    Complex.normSq_apply]
  simp [verticalPoint, kernel, sq]

/-- A local bound for both factors that multiply a reciprocal or its derivative. -/
def Bounds (f : Real -> Complex) (a B : Real) : Prop :=
  forall t : Real, Membership.mem (Set.Icc a (a+1)) t ->
    Norm.norm (f t) <= B /\ Norm.norm (deriv f t) <= B

theorem derivative_integral (hL : 0 < L) (hd : 1/L <= b-z.re)
    (hB : 0 <= B) (hf : Bounds f a B) :
    Norm.norm (intervalIntegral (fun t =>
      (recipDeriv b z t * f t + recip b z t * deriv f t) * osc L t)
        a (a+1) volume) <= (Real.pi + 1) * L * B := by
  have hp := (one_div_pos.mpr hL).trans_le hd
  have hi : IntervalIntegrable (kernel (b-z.re) z.im) volume a (a+1) :=
    (kernel_continuous hp z.im).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ => L) volume a (a+1) := intervalIntegrable_const
  calc
    _ <= intervalIntegral (fun t => (kernel (b-z.re) z.im t + L) * B)
        a (a+1) volume := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall fun t ht => ?_) ((hi.add hc).mul_const B)
      have h := hf t (Set.Ioc_subset_Icc_self ht)
      rw [norm_mul, osc_norm, mul_one, add_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, recipDeriv_norm]
      exact add_le_add
        (mul_le_mul_of_nonneg_left h.1 (by unfold kernel; positivity))
        (mul_le_mul (recip_norm hL hd t) h.2 (norm_nonneg _) hL.le)
    _ <= _ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hi hc,
        intervalIntegral.integral_const, smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hB
      have h := (kernel_integral hp z.im a).trans
        (div_le_div_of_nonneg_left Real.pi_pos.le (one_div_pos.mpr hL) hd)
      rw [div_div_eq_mul_div, div_one] at h
      linarith

/-- One pole, including poles whose ordinates are endpoints. -/
theorem one_pole (hL : 0 < L) (hd : 1/L <= b-z.re)
    (hB : 0 <= B) (hc : ContDiff Real 2 f) (hf : Bounds f a B) :
    Norm.norm (intervalIntegral (fun t => recip b z t * f t * osc L t)
      a (a+1) volume) <= (Real.pi + 3) * B := by
  have hp := (one_div_pos.mpr hL).trans_le hd
  have hu (t : Real) : HasDerivAt (fun r => recip b z r * f r)
      (recipDeriv b z t * f t + recip b z t * deriv f t) t :=
    (recip_deriv hp t).fun_mul ((hc.differentiable (by norm_num) t).hasDerivAt)
  have hv := ((recipDeriv_continuous hp).mul hc.continuous).add
    ((recip_continuous hp).mul (hc.continuous_deriv (by norm_num)))
  have hb (t : Real) (ht : Membership.mem (Set.Icc a (a+1)) t) :
      Norm.norm (recip b z t * f t) <= L * B := by
    rw [norm_mul]
    exact mul_le_mul (recip_norm hL hd t) (hf t ht).1 (norm_nonneg _) hL.le
  apply le_of_mul_le_mul_right _ hL
  refine (oscillatory_bound (a := a) hL hu hv).trans ?_
  refine (add_le_add (add_le_add (hb (a+1) (by simp)) (hb a (by simp)))
    (derivative_integral hL hd hB hf)).trans ?_
  exact le_of_eq (by ring)

def poleSum (b : Real) (Z : Multiset Complex) (f : Real -> Complex) (L t : Real) :
    Complex := (Z.map fun z => recip b z t).sum * f t * osc L t

/-- Use multiset induction so that repeated poles contribute with multiplicity. -/
theorem pole_sum (hL : 0 < L) (hB : 0 <= B) (hc : ContDiff Real 2 f)
    (hf : Bounds f a B) (Z : Multiset Complex)
    (hZ : forall z, Membership.mem Z z -> 1/L <= b-z.re) :
    IntervalIntegrable (poleSum b Z f L) volume a (a+1) /\
    Norm.norm (intervalIntegral (poleSum b Z f L) a (a+1) volume) <=
      (Z.card : Real) * ((Real.pi + 3) * B) := by
  induction Z using Multiset.induction_on with
  | empty =>
    unfold poleSum
    simp [intervalIntegrable_const]
  | cons z Z ih =>
    have hd := hZ z (Multiset.mem_cons_self _ _)
    have hp := (one_div_pos.mpr hL).trans_le hd
    have hrest := ih (fun w hw => hZ w (Multiset.mem_cons_of_mem hw))
    have hi : IntervalIntegrable (fun t => recip b z t * f t * osc L t)
        volume a (a+1) :=
      (((recip_continuous hp).mul hc.continuous).mul (osc_continuous L)).intervalIntegrable _ _
    have e : poleSum b (Multiset.cons z Z) f L = fun t =>
        recip b z t * f t * osc L t + poleSum b Z f L t := by
      funext t
      simp [poleSum, add_mul]
    rw [e]
    refine And.intro (hi.add hrest.1) ?_
    rw [intervalIntegral.integral_add hi hrest.1, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add (one_pole hL hd hB hc hf) hrest.2).trans
      (le_of_eq (by ring)))

variable {x A C : Real} {q : Nat} [NeZero q]

theorem local_bounds (hA : 0 < A) (hf : Decay A f) (a : Real) :
    Bounds f a (16*A/(3+|a|)^2) := by
  intro t ht
  have ha : |a| <= |t| + 1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, le_abs_self t, neg_le_abs t]
  have h : A/(1+|t|)^2 <= 16*A/(3+|a|)^2 := by
    calc
      _ = 16*A/(4*(1+|t|))^2 := by field_simp; norm_num
      _ <= _ := by
        gcongr
        linarith [abs_nonneg t]
  exact And.intro ((hf.2 t).1.trans h) ((hf.2 t).2.1.trans h)

/-- The expansion is used only on (k,k+1]. The remainder is bounded
    pointwise. Integrability of the twisted series suffices to subtract
    the integrable finite sum from the remainder. -/
theorem unit_bound (hL : 4 <= Real.log x) (chi : DirichletCharacter Complex q)
    (k : Int) (hB : 0 <= B) (hc : ContDiff Real 2 f) (hf : Bounds f k B)
    (hi : Integrable (twisted chi x f) volume)
    (Z : Multiset Complex) (hcard : (Z.card : Real) <= C)
    (hz : forall z : Complex, Membership.mem Z z -> z.re <= 1/2)
    (he : forall s : Complex, 1/2 < s.re -> s.re <= 3/4 -> |s.im-k| <= 1 ->
      Norm.norm (mangoldtSeries chi s + (Z.map fun z => 1/(s-z)).sum) <= C) :
    Norm.norm (intervalIntegral (twisted chi x f) k ((k : Real)+1) volume) <=
      (Real.pi + 4) * C * B := by
  have hLp : 0 < Real.log x := by linarith
  have hp := one_div_pos.mpr hLp
  have hd := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 4) hL
  have hC : 0 <= C := (Nat.cast_nonneg Z.card).trans hcard
  have hs : forall z, Membership.mem Z z -> 1/Real.log x <= abscissa x - z.re := by
    intro z hz'
    unfold abscissa
    linarith [hz z hz']
  have hzsum := pole_sum hLp hB hc hf Z hs
  let P := poleSum (abscissa x) Z f (Real.log x)
  have hk : (k : Real) <= (k : Real)+1 := by linarith
  have hr : Norm.norm (intervalIntegral (fun t => twisted chi x f t + P t)
      k ((k : Real)+1) volume) <= C * B := by
    have hbound (t : Real) (ht : Membership.mem (Set.uIoc (k : Real) ((k : Real)+1)) t) :
        Norm.norm (twisted chi x f t + P t) <= C * B := by
      rw [Set.uIoc_of_le hk] at ht
      have hre : (verticalPoint (abscissa x) t).re = 1/2 + 1/Real.log x := by
        simp [verticalPoint, abscissa]
      have him : (verticalPoint (abscissa x) t).im = t := by simp [verticalPoint]
      have ht' := he (verticalPoint (abscissa x) t) (by linarith) (by linarith)
        (by rw [him, abs_le]; constructor <;> linarith [ht.1, ht.2])
      change Norm.norm (mangoldtSeries chi (verticalPoint (abscissa x) t) * f t *
        osc (Real.log x) t + (Z.map fun z => 1/(verticalPoint (abscissa x) t-z)).sum *
          f t * osc (Real.log x) t) <= C * B
      rw [<- add_mul, <- add_mul, norm_mul, osc_norm, mul_one, norm_mul]
      exact mul_le_mul ht' (hf t (Set.Ioc_subset_Icc_self ht)).1 (norm_nonneg _) hC
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [intervalIntegral.integral_add hi.intervalIntegrable hzsum.1] at hr
  have hs' := hzsum.2.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hh := (norm_sub_le
    (intervalIntegral (twisted chi x f) k ((k : Real)+1) volume + intervalIntegral P k ((k : Real)+1) volume)
    (intervalIntegral P k ((k : Real)+1) volume)).trans (add_le_add hr hs')
  rw [add_sub_cancel_right] at hh
  exact hh.trans (le_of_eq (by ring))

def majorant (k : Int) : Real := 1 / (3+|(k : Real)|) ^ (3/2 : Real)

theorem majorant_summable : Summable majorant := by
  have h := (Real.summable_one_div_nat_add_rpow 3 (3/2)).mpr (by norm_num)
  have h' : Summable (fun n : Nat => 1 / (3+(n : Real)) ^ (3/2 : Real)) := by
    apply h.congr
    intro n
    rw [abs_of_nonneg (by positivity : 0 <= (n : Real) + 3), add_comm]
  apply Summable.of_nat_of_neg
  . simpa [majorant, abs_of_nonneg] using h'
  . simpa [majorant, abs_of_nonneg] using h'

theorem majorant_pos : 0 < tsum majorant :=
  majorant_summable.tsum_pos (fun k => by unfold majorant; positivity) 0
    (by unfold majorant; positivity)

theorem log_bound (hL : 4 <= Real.log x) (hqx : (q : Real) <= x)
    {r : Real} (hr : 1 <= r) :
    Real.log (q*r) <= 2 * Real.log x * r ^ (1/2 : Real) := by
  have hq : 0 < (q : Real) := by exact_mod_cast NeZero.pos q
  have hp := zero_lt_one.trans_le hr
  rw [Real.log_mul hq.ne' hp.ne']
  have h1 := Real.one_le_rpow hr (by norm_num : (0 : Real) <= 1/2)
  have h2 := Real.log_le_rpow_div hp.le (by norm_num : (0 : Real) < 1/2)
  nlinarith [Real.log_le_log hq hqx]

theorem majorize (hL : 4 <= Real.log x) (hqx : (q : Real) <= x)
    (hC : 0 < C) (hA : 0 < A) (k : Int) :
    (Real.pi + 4) * (C * Real.log (q * (3+|(k : Real)|))) *
        (16*A/(3+|(k : Real)|)^2) <=
      (32 * (Real.pi + 4) * C * A * Real.log x) * majorant k := by
  let r := 3+|(k : Real)|
  have hr : 1 <= r := by unfold r; linarith [abs_nonneg (k : Real)]
  have hp := zero_lt_one.trans_le hr
  have hr2 : r^2 = r^(1/2 : Real) * r^(3/2 : Real) := by
    rw [<- Real.rpow_add hp, <- Real.rpow_natCast r 2]
    norm_num
  change (Real.pi + 4) * (C * Real.log (q*r)) * (16*A/r^2) <=
    (32 * (Real.pi + 4) * C * A * Real.log x) * (1 / r^(3/2 : Real))
  calc
    _ <= (Real.pi + 4) * (C * (2 * Real.log x * r^(1/2 : Real))) * (16*A/r^2) := by
      gcongr
      exact log_bound hL hqx hr
    _ = _ := by
      rw [hr2]
      field_simp
      ring

theorem sum_intervals {g : Real -> Complex} (hi : Integrable g volume)
    (D : Real) (h : forall k : Int,
      Norm.norm (intervalIntegral g k ((k : Real)+1) volume) <= D * majorant k) :
    Norm.norm (integral volume g) <= D * tsum majorant := by
  have hs := hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
    (Set.pairwise_disjoint_Ioc_intCast Real) hi.integrableOn
  rw [iUnion_Ioc_intCast, Measure.restrict_univ] at hs
  refine hs.norm_le_of_bounded (majorant_summable.hasSum.mul_left D) (fun k => ?_)
  rw [<- intervalIntegral.integral_of_le (by linarith : (k : Real) <= (k : Real)+1)]
  exact h k

end Poles

open Poles in
/-- The local expansion on the line of integration implies the logarithmic
    bound for the twisted integral, uniformly in the character and weight. -/
theorem pole_integral : LocalPoles -> PoleIntegral := by
  intro h
  refine h.elim fun C hC => ?_
  have hp := hC.1
  have hm := majorant_pos
  refine Exists.intro (32 * (Real.pi + 4) * C * tsum majorant)
    (And.intro (by positivity) ?_)
  intro x hx q inst hq hqx chi A f hA hf hi
  have hL : 4 <= Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 4) hx
  refine le_trans (sum_intervals hi (32 * (Real.pi + 4) * C * A * Real.log x) ?_)
    (le_of_eq (by ring))
  intro k
  have hZ := hC.2 q hq chi k
  refine hZ.elim fun Z hz => ?_
  exact (unit_bound hL chi k (by positivity) hf.1 (local_bounds hA hf k) hi
    Z hz.1 hz.2.1 hz.2.2).trans (majorize hL hqx hp hA k)

end Young.PrimeOrders.Primes
