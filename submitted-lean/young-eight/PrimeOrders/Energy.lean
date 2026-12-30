import PrimeOrders.Continuity
import WithBV.ShortKhale.MeanFinal

open Filter MeasureTheory
namespace Young.PrimeOrders

variable {X q : Nat} [NeZero q] {U : Real}

/-- The finite height range lets us majorize the logarithms by log X. -/
private theorem amp_bound (b : LogDerivativeBound) :
    Exists fun A : Real => And (0 < A) (Filter.Eventually (fun X : Nat =>
      forall (q : Nat) [NeZero q], Dyadic q -> q <= X ->
      forall (chi : DirichletCharacter Complex q) (t : Real), |t| <= X ->
      Norm.norm (amp X chi t) <= A * Real.log X ^ 3) atTop) := by
  refine b.elim fun C hC => Exists.intro (3*C) (And.intro (by linarith [hC.1]) ?_)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [eventually_ge_atTop 3, hlog.eventually_ge_atTop 4] with X hX hL
  change 4 <= Real.log X at hL
  intro q inst hq hqx chi t ht
  have hd := one_div_pos.mpr (by linarith : 0 < Real.log X)
  have hd' := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 4) hL
  have hre : (line X t).re = 1/2 + 1/Real.log X := PerronShift.line_re X t
  have hsep : 1/4 <= Norm.norm (line X t - 1) := by
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, hre, Complex.one_re]
    exact le_trans (by linarith) (neg_le_abs _)
  have h := hC.2 q hq chi _ hd hd' (line X t) hre.ge (by linarith) hsep
  have x3 : (3 : Real) <= X := by exact_mod_cast hX
  have qx : (q : Real) <= X := by exact_mod_cast hqx
  have qp := NeZero.pos q
  have hheight : Real.log (q * (3 + |(line X t).im|)) <= 3 * Real.log X := by
    simp only [line, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_add]
    calc
      _ <= Real.log ((X : Real) * (X : Real)^2) :=
        Real.log_le_log (by positivity) (mul_le_mul qx (by nlinarith) (by positivity)
          (Nat.cast_nonneg _))
      _ = _ := by rw [<- pow_succ', Real.log_pow]; norm_num
  have hpi : 1 <= Norm.norm (2 * (Real.pi : Complex)) := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  rw [amp, norm_div]
  refine (div_le_self (norm_nonneg _) hpi).trans (h.trans ?_)
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hheight hC.1.le)
    (sq_nonneg _)).trans (le_of_eq (by ring))

private theorem weight_sq (hs : 0 <= sigma X) (hu : 0 < U)
    (chi : DirichletCharacter Complex q) {t M : Real} (h : Norm.norm (amp X chi t) <= M) :
    Norm.norm (weight X U chi t)^2 <= M^2 * Inv.inv (t^2 + U^2) := by
  have hden : t^2 + U^2 <= Norm.norm (line X t + (U : Complex)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [line, Complex.add_re, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hs hu.le]
  have hM : 0 <= M := (norm_nonneg _).trans h
  rw [weight, norm_div, div_pow, <- div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right ?_ (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) hden)
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM])

private theorem weight_integral (hs : 0 <= sigma X) (hu : 0 < U)
    (chi : DirichletCharacter Complex q) {M : Real}
    (h : forall t : Real, |t| <= X -> Norm.norm (amp X chi t) <= M) :
    integral (band X) (fun t => Norm.norm (weight X U chi t)^2) <= M^2 * (Real.pi / U) := by
  have hi := (ShortKhale.integrable_inv_sq_add_sq U hu).const_mul (M^2)
  rw [<- ShortKhale.integral_inv_sq_add_sq U hu, <- integral_const_mul]
  unfold band
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Ioc (-(X : Real)) X) hi
    (Eventually.of_forall fun t => by
      change 0 <= M^2 * Inv.inv (t^2 + U^2)
      positivity))
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => sq_nonneg _)
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact weight_sq hs hu chi (h t (abs_le.mpr (And.intro ht.1.le ht.2)))

/-- The common weight is continuous and has square integral at most
    a constant times log(X)^6 / U, uniformly in the positive shift U. -/
theorem energy (g : G) (b : LogDerivativeBound) : Energy := by
  refine (amp_bound b).elim fun A ha => ?_
  have hp := ha.1
  refine Exists.intro (A^2 * Real.pi) (And.intro (by positivity) ?_)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [ha.2, hlog.eventually_ge_atTop 4] with X hA hL
  change 4 <= Real.log X at hL
  intro q inst hq hqx chi U hu
  refine And.intro (g.continuous_weight hL hq chi hu) ?_
  have hs : 0 <= sigma X := by
    have h : 0 < Real.log X := by linarith
    unfold sigma
    positivity
  exact (weight_integral hs hu chi (hA q hq hqx chi)).trans (le_of_eq (by ring))

end Young.PrimeOrders
