import PrimeOrders.Wave

open MeasureTheory Finset
noncomputable section
namespace Young.PrimeOrders

theorem mean_square_integral {h : Real} (hp : 0 < h) {f : Real -> Complex}
    (hf : ContinuousOn f (Set.Icc 0 h)) :
    Norm.norm (integral (volume.restrict (Set.Ioc 0 h)) f)^2 <=
      h * integral (volume.restrict (Set.Ioc 0 h)) (fun v => Norm.norm (f v)^2) := by
  let m := volume.restrict (Set.Ioc 0 h)
  let J := Norm.norm (integral m f)
  have jp : 0 <= J := norm_nonneg _
  have fi : Integrable f m := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have si : Integrable (fun v => Norm.norm (f v)^2) m :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ci : Integrable (fun _ => J^2) m :=
    (continuous_const.integrableOn_Ioc)
  have b : 2*J*h*J <= h^2 * integral m (fun v => Norm.norm (f v)^2) + h*J^2 := by
    have c : integral m (fun _ => J^2) = h*J^2 := by
      rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hp.le, smul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (by positivity : 0 <= 2*J*h))
    rw [<- c, <- integral_const_mul, <- integral_const_mul,
      <- integral_add (si.const_mul _) ci]
    apply integral_mono (fi.norm.const_mul _) ((si.const_mul _).add ci)
    intro v
    simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (h * Norm.norm (f v) - J)]
  apply le_of_mul_le_mul_left _ hp
  change h*J^2 <= h*(h*integral m (fun v => Norm.norm (f v)^2))
  linarith only [b]

theorem integrated_sum {h B : Real} (hp : 0 < h) {s : Finset Nat} {g : Nat -> Real -> Complex}
    (hc : forall n, Membership.mem s n -> ContinuousOn (g n) (Set.Icc 0 h))
    (point : forall v, Membership.mem (Set.Icc 0 h) v ->
      s.sum (fun n => Norm.norm (g n v)^2) <= B) :
    s.sum (fun n => Norm.norm (integral (volume.restrict (Set.Ioc 0 h)) (g n))^2)
      <= h^2 * B := by
  let m := volume.restrict (Set.Ioc 0 h)
  let f := fun n v => Norm.norm (g n v)^2
  have si : forall n, Membership.mem s n -> Integrable (f n) m := fun n hn =>
    ((hc n hn).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc
    _ <= s.sum (fun n => h * integral m (f n)) :=
      sum_le_sum (fun n hn => mean_square_integral hp (hc n hn))
    _ = h * integral m (fun v => s.sum (fun n => f n v)) := by
      rw [<- mul_sum, integral_finsetSum _ si]
    _ <= h * integral m (fun _ => B) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact setIntegral_mono_on (integrable_finsetSum _ si) continuous_const.integrableOn_Ioc
        measurableSet_Ioc (fun v hv => point v (Set.Ioc_subset_Icc_self hv))
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hp.le, smul_eq_mul]
      ring

def avgTerm (X h n : Nat) (f : Real -> Complex) : Complex :=
  (((X : Real)/h : Real) : Complex) *
    integral (volume.restrict (Set.Ioc (0 : Real) (h : Real)))
      (fun v : Real => wave X f (n+v) / (((n : Real)+v : Real) : Complex))

theorem avg_bound {X h : Nat} {f : Real -> Complex} {B : Real}
    (hX : 8 <= X) (hL : 4 <= Real.log X) (hp : 0 < h) (hf : Continuous f)
    (mw : forall v : Real, 0 <= v -> v <= h ->
      (starts X).sum (fun n => Norm.norm (wave X f (n+v))^2) <= B) :
    (starts X).sum (fun n => Norm.norm (avgTerm X h n f)^2) <= 64*B := by
  let g := fun (n : Nat) (v : Real) => wave X f (n+v) / (((n : Real)+v : Real) : Complex)
  have xp : (0 : Real) < X := by exact_mod_cast (show 0 < X by omega)
  have hh : (0 : Real) < h := by positivity
  have hc (n : Nat) (hn : Membership.mem (starts X) n) : ContinuousOn (g n) (Set.Icc 0 h) := by
    have np : (0 : Real) < n := by exact_mod_cast (start_bounds hX hn).1
    refine (wave_cont hL np hf).div (by fun_prop) ?_
    intro v hv
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg np hv.1).ne'
  have point (v : Real) (hv : Membership.mem (Set.Icc 0 (h : Real)) v) :
      (starts X).sum (fun n => Norm.norm (g n v)^2) <= (8/(X : Real))^2 * B := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mw v hv.1 hv.2) (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have nx := (start_bounds hX hn).2.1
    have low : (X : Real)/8 <= n+v := by linarith [hv.1]
    have pos : 0 < n+v := by linarith
    unfold g
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, div_eq_inv_mul, mul_pow]
    have inv : Inv.inv (n+v : Real) <= 8/(X : Real) := by
      field_simp
      linarith
    gcongr
  have bound := integrated_sum hh hc point
  unfold avgTerm
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (X : Real)/h), mul_pow]
  rw [<- mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left bound (sq_nonneg _))
  exact le_of_eq (by field_simp; ring)

end Young.PrimeOrders
