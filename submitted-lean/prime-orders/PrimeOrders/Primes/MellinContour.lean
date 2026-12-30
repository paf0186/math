import PrimeOrders.Primes.MellinInversion
import PrimeOrders.LogDerivative
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire

/- Removing the principal pole leaves a logarithmic derivative that
   is holomorphic where the real part exceeds one half, under G. -/
open Filter MeasureTheory DirichletCharacter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes.Mellin

variable {w : Real -> Real} {x : Real} {q : Nat} [NeZero q]

theorem no_zero (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    {s : Complex} (hs : 1/2 < s.re) : Ne (chi.entireLFunction s) 0 := by
  by_cases h : s = 1
  next => exact chi.entireLFunction_ne_zero_of_one_le_re (by simp [h])
  have hn := g q hq chi s hs (.inr h)
  by_cases hc : chi = 1
  next =>
    subst chi
    rw [entireLFunction_one_apply h]
    exact mul_ne_zero (sub_ne_zero.mpr h) hn
  rw [entireLFunction_of_ne_one hc]
  exact hn

theorem split_pole (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    {s : Complex} (hs : 1/2 < s.re) (hs' : Ne s 1) :
    mangoldtSeries chi s =
      -logDeriv chi.entireLFunction s + (if chi = 1 then 1 else 0) / (s-1) := by
  rw [mangoldtSeries, neg_div, <- logDeriv_apply]
  by_cases hc : chi = 1
  case neg => simp [hc, entireLFunction_of_ne_one hc]
  subst chi
  let e : DirichletCharacter Complex q := 1
  have heq : EventuallyEq (nhds s) e.entireLFunction
      ((fun z : Complex => z - 1) * e.LFunction) := by
    filter_upwards [isOpen_ne.mem_nhds hs'] with z hz using entireLFunction_one_apply hz
  have hl := (logDeriv_congr_nhds heq).eq_of_nhds
  rw [logDeriv_mul (f := fun z : Complex => z - 1) s (sub_ne_zero.mpr hs')
    (g q hq e s hs (.inr hs')) (by fun_prop) (e.differentiableAt_LFunction _ (.inl hs'))] at hl
  rw [hl]
  simp [e, logDeriv_apply]

theorem rectangle (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    (hw : Weight w) (hx : 0 < x) {a T : Real} (ha : 1/2 < a) (ha' : a < 1) (ht : 0 < T) :
    RectangleIntegral' (integrand chi w x) (Complex.mk a (-T)) (Complex.mk 2 T) =
      (if chi = 1 then (x : Complex) else 0) := by
  let z := Complex.mk a (-T)
  let u := Complex.mk 2 T
  have hr : z.re <= u.re := show a <= 2 by linarith
  have hi : z.im <= u.im := neg_le_self ht.le
  have hint : Membership.mem (nhds (1 : Complex)) (Complex.Rectangle z u) := by
    rw [rectangle_mem_nhds_iff, Set.uIoo_of_le hr, Set.uIoo_of_le hi]
    exact And.intro (And.intro ha' (by norm_num [u])) (And.intro (neg_lt_zero.mpr ht) ht)
  have hs (s) (h : Membership.mem (Complex.Rectangle z u) s) : 1/2 < s.re :=
    ha.trans_le ((mem_Rect hr hi s).mp h).1
  have he := chi.differentiable_entireLFunction
  have hreg : DifferentiableOn Complex (fun s => -logDeriv chi.entireLFunction s)
      (Complex.Rectangle z u) :=
    (he.deriv.differentiableOn.div he.differentiableOn
      (fun s h => no_zero g hq chi (hs s h))).neg
  have hk := (kernel_entire hw hx).differentiableOn (s := Complex.Rectangle z u)
  let b : Complex := if chi = 1 then 1 else 0
  have hres : (if chi = 1 then (x : Complex) else 0) = b * kernel w x 1 := by
    simp [b, kernel, at_one hw, ite_mul]
  refine ResidueTheoremOnRectangleWithSimplePole hr hi hint
    ((hreg.mul hk).add (((Complex.differentiableOn_dslope hint).mpr hk).const_mul b)) ?_
  intro s h
  have h1 : Ne s 1 := h.2
  change mangoldtSeries chi s * kernel w x s - (if chi = 1 then (x : Complex) else 0) / (s-1) =
    -logDeriv chi.entireLFunction s * kernel w x s + b * dslope (kernel w x) 1 s
  rw [split_pole g hq chi (hs s h.1) h1, hres, dslope_of_ne _ h1, slope_def_field]
  dsimp only [b]
  ring

/-- A single majorant for the vertical sides and the high horizontal segments. -/
def BoundaryBound (a : Real) (F : Complex -> Complex) : Prop :=
  Exists fun C : Real => forall b t : Real, a <= b -> b <= 2 ->
    1/4 <= Norm.norm (verticalPoint b t - 1) ->
    Norm.norm (F (verticalPoint b t)) <= C / (1 + t^2)

theorem boundary_bound (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    (hw : Weight w) (hx : 1 <= x) {d : Real} (hd : 0 < d) (hd' : d <= 1/4) :
    BoundaryBound (1/2 + d) (integrand chi w x) := by
  refine (logDerivative g).elim ?_
  intro C hc
  refine ((lift_test hw).strip hw).elim ?_
  intro A hA
  have cp := hc.1
  have ap := hA.1
  have xp : 0 < x := zero_lt_one.trans_le hx
  have qp : 0 < (q : Real) := by exact_mod_cast NeZero.pos q
  refine Exists.intro (C * (3*q) / d^2 * (A * x^(2 : Real))) ?_
  intro b t hb hb' hdist
  have hb0 : 1/2 <= b := by linarith
  have hl := hc.2 q hq chi d hd hd' (verticalPoint b t)
    (by simpa [verticalPoint] using hb) (by simpa [verticalPoint] using hb') hdist
  have him : (verticalPoint b t).im = t := by simp [verticalPoint]
  rw [him] at hl
  have hlog : Real.log (q*(3+|t|)) <= 3*(q : Real)*(1+|t|) := by
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith [mul_nonneg qp.le (abs_nonneg t)]
  have hpow : Norm.norm ((x : Complex)^verticalPoint b t) <= x^(2 : Real) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos xp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by simpa [verticalPoint] using hb')
  rw [integrand, kernel, norm_mul, norm_mul]
  have hmag := hl.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog cp.le) (sq_nonneg d))
  refine (mul_le_mul hmag (mul_le_mul (hA.2 b t hb0 hb') hpow
    (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans ?_
  calc
    _ = C * (3*q) / d^2 * (A * x^(2 : Real)) / (1+|t|)^2 := by
      field_simp
    _ <= _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [abs_nonneg t, sq_abs t])

theorem integrable_line (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    (hw : Weight w) (hx : 0 < x) {a b : Real} (ha : 1/2 < a)
    (hbound : BoundaryBound a (integrand chi w x))
    (hb : a <= b) (hb' : b <= 2) (hgap : 1/4 <= |b - 1|) :
    Integrable (fun t => integrand chi w x (verticalPoint b t)) volume := by
  have hdist (t : Real) : 1/4 <= Norm.norm (verticalPoint b t - 1) := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simpa [verticalPoint] using hgap
  have hne (t : Real) : Ne (verticalPoint b t) 1 := by
    intro h
    have := hdist t
    norm_num [h] at this
  have hv := line_continuous b
  have hd : DifferentiableOn Complex chi.LFunction {s | Ne s 1} :=
    fun s hs => (chi.differentiableAt_LFunction s (.inl hs)).differentiableWithinAt
  have hn (t : Real) := g q hq chi (verticalPoint b t)
    (by simpa [verticalPoint] using ha.trans_le hb) (.inr (hne t))
  have hc : Continuous (fun t => integrand chi w x (verticalPoint b t)) :=
    (((hd.deriv isOpen_ne).continuousOn.comp_continuous hv hne).neg.div
      (hd.continuousOn.comp_continuous hv hne) hn).mul
        ((kernel_entire hw hx).continuous.comp hv)
  refine hbound.elim ?_
  intro C hC
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    simpa only [div_eq_mul_inv] using hC b t hb hb' (hdist t)

end Young.PrimeOrders.Primes.Mellin
