import PrimeOrders.Primes.MellinContour

/- Let the height of the rectangle tend to infinity, then take the
   real power of x outside the integral on the shifted line. -/
open Filter MeasureTheory
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
namespace Mellin

variable {a x : Real} {F : Complex -> Complex}

theorem horizontal_limit (ha : a <= 2) (hb : BoundaryBound a F)
    (y : Real -> Real) (hy : forall T, |y T| = |T|) :
    Tendsto (fun T => HIntegral' F a 2 (y T)) atTop (nhds 0) := by
  refine hb.elim ?_
  intro C hC
  have hinf : Tendsto (fun T : Real => 1 + T^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by norm_num))
  have hmaj : Tendsto (fun T : Real => C / (1+T^2) * |2-a|) atTop (nhds 0) := by
    simpa only [zero_mul] using (hinf.const_div_atTop C).mul_const |2-a|
  have hraw : Tendsto (fun T => HIntegral F a 2 (y T)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1/4 : Real)] with T ht
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro b h
    rw [Set.uIoc_of_le ha] at h
    have hdist : 1/4 <= Norm.norm (verticalPoint b (y T) - 1) := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simpa [verticalPoint, hy] using ht.trans (le_abs_self T)
    have hsq : (y T)^2 = T^2 := by rw [<- sq_abs, hy, sq_abs]
    simpa only [hsq, verticalPoint] using hC b (y T) h.1.le h.2 hdist
  simpa only [HIntegral', smul_eq_mul, mul_zero] using
    hraw.const_mul (1 / (2 * (Real.pi : Complex) * Complex.I))

theorem vertical_limit {b : Real}
    (hf : Integrable (fun t => F (verticalPoint b t)) volume) :
    Tendsto (fun T : Real => VIntegral' F b (-T) T) atTop (nhds (lineIntegral F b)) := by
  have hc : 1 / (2 * (Real.pi : Complex) * Complex.I) * Complex.I =
      1 / (2 * (Real.pi : Complex)) := by field_simp
  simp only [VIntegral', VIntegral, smul_eq_mul, <- mul_assoc, hc, lineIntegral]
  exact (intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id).const_mul _

theorem shift (ha : a <= 2) (hb : BoundaryBound a F)
    (hl : Integrable (fun t => F (verticalPoint a t)) volume)
    (hr : Integrable (fun t => F (verticalPoint 2 t)) volume)
    {r : Complex} (hrect : forall T : Real, 0 < T ->
      RectangleIntegral' F (Complex.mk a (-T)) (Complex.mk 2 T) = r) :
    lineIntegral F 2 = r + lineIntegral F a := by
  have hbot := horizontal_limit ha hb (fun T => -T) abs_neg
  have htop := horizontal_limit ha hb (fun T => T) (fun _ => rfl)
  have hlim : Tendsto (fun T : Real =>
      RectangleIntegral' F (Complex.mk a (-T)) (Complex.mk 2 T)) atTop
      (nhds (lineIntegral F 2 - lineIntegral F a)) := by
    simpa only [RectangleIntegral', RectangleIntegral, HIntegral', VIntegral',
      smul_sub, smul_add, sub_zero, zero_add] using
      (((hbot.sub htop).add (vertical_limit hr)).sub (vertical_limit hl))
  apply sub_eq_iff_eq_add.mp
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : Real)] with T ht using (hrect T ht).symm

theorem factor_line (hx : 0 < x) {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) (w : Real -> Real) :
    (fun t => integrand chi w x (verticalPoint (abscissa x) t)) =
      fun t => ((x^(abscissa x) : Real) : Complex) *
        twisted chi x (transform w (abscissa x)) t := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  funext t
  have hp : (x : Complex)^((t : Complex)*Complex.I) =
      Complex.exp (Complex.I * (t : Complex) * (Real.log x : Complex)) := by
    rw [Complex.cpow_def_of_ne_zero hn, Complex.ofReal_log hx.le]
    congr 1
    ring
  rw [integrand, kernel, twisted, transform_eq, Complex.ofReal_cpow hx.le]
  simp only [verticalPoint, Complex.cpow_add _ _ hn, hp]
  ring

end Mellin

open Mellin in
/-- Mellin inversion and contour shift for the smooth character sum. -/
theorem mellin_shift (g : G) : MellinShift := by
  intro w hw
  refine And.intro (decay hw) ?_
  intro x hx q inst hq _ chi
  have hx1 : 1 <= x := (Real.one_le_exp (by norm_num : (0 : Real) <= 4)).trans hx
  have xp := zero_lt_one.trans_le hx1
  have hlog : 4 <= Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 4) hx
  have hd : 0 < 1 / Real.log x := one_div_pos.mpr (by linarith)
  have hd' := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 4) hlog
  have ha : 1/2 < abscissa x := lt_add_of_pos_right _ hd
  have ha' : abscissa x <= 3/4 := by unfold abscissa; linarith
  have ha2 : abscissa x <= 2 := by linarith
  have hb : BoundaryBound (abscissa x) (integrand chi w x) :=
    boundary_bound g hq chi hw hx1 hd hd'
  have hl := integrable_line g hq chi hw xp ha hb le_rfl ha2
    (by rw [abs_of_nonpos (by linarith : abscissa x - 1 <= 0)]; linarith)
  have hr := integrable_line g hq chi hw xp ha hb ha2 le_rfl (by norm_num)
  have he := shift ha2 hb hl hr (fun _ ht => rectangle g hq chi hw xp ha (by linarith) ht)
  have hf := factor_line xp chi w
  rw [hf] at hl
  have hu : IsUnit ((x^(abscissa x) : Real) : Complex) :=
    isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos xp _).ne')
  refine And.intro ((integrable_const_mul_iff hu _).mp hl) ?_
  rw [inversion hw xp chi, he, lineIntegral, hf, integral_const_mul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end Young.PrimeOrders.Primes
