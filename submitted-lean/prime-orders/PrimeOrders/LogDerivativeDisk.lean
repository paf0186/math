import PrimeOrders.GRH
import PrimeNumberTheoremAnd.StrongPNT
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.ZetaFiniteOrder

/- The logarithmic derivative bound for zeta. The disk argument
   follows Young 2612.10047, Lemma 10.1, with the pole removed. -/

open Complex Metric
namespace Young.PrimeOrders

private theorem disk_bound {f : Complex -> Complex} (hf : Differentiable Complex f)
    (hne : forall z : Complex, Norm.norm z < 1 -> Ne (f z) 0)
    {M : Real} (hM : 0 < M)
    (hlog : forall z : Complex, Norm.norm z < 1 ->
      Real.log (Norm.norm (f z)) - Real.log (Norm.norm (f 0)) <= M)
    {d : Real} (hd : 0 < d) (hd' : d <= 1/4) {w : Complex}
    (hw : Norm.norm w <= 1 - d) :
    Norm.norm (logDeriv f w) <= 16 * M / d^2 := by
  let R := 1 - d/4
  let r := 1 - d/2
  have hr : 0 < r := by unfold r; linarith
  have hrR : r < R := by unfold r R; linarith
  have hR : R < 1 := by unfold R; linarith
  refine (LogOfAnalyticFunction (B := f) hr hrR (fun z _ => hf.analyticAt z)
    (fun z hz => hne z (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hR))).elim
      fun J hJ => ?_
  have hreal : forall z, Membership.mem (ball (0 : Complex) R) z -> (J z).re <= M := by
    intro z hz
    rw [<- hJ.2.2.2 z hz]
    exact hlog z ((mem_ball_zero_iff.mp hz).trans hR)
  have sub : Set.Subset (closedBall w (d/2)) (closedBall 0 r) := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    unfold r
    linarith
  have hdiff : DiffContOnCl Complex J (ball w (d/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hJ.1.differentiableOn.mono (sub.trans (closedBall_subset_ball hrR))
  have hC := norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < d/2) hdiff (fun z hz =>
      borelCaratheodory' hM (hr.trans hrR) hrR hJ.1.analyticOn hJ.2.1 hreal
        (sub (sphere_subset_closedBall hz)))
  rw [hJ.2.2.1 w (mem_closedBall_zero_iff.mpr (by unfold r; linarith))] at hC
  rw [logDeriv_apply]
  refine hC.trans ?_
  rw [show R - r = d/4 by unfold R r; ring]
  calc
    _ = 16 * M * r / d^2 := by field_simp; ring
    _ <= _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg d)
      exact mul_le_of_le_one_right (by positivity) (hrR.trans hR).le

private noncomputable def center (t : Real) : Complex := 3/2 + I * t

private theorem height_log (t : Real) : 1 <= Real.log (3 + |t|) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9, abs_nonneg t]

private theorem zeta_upper :
    Exists fun A : Real => And (0 < A) (forall (t : Real) (z : Complex),
      Norm.norm z <= 1 ->
      Norm.norm (zetaTimesSMinusOne_entire (z + center t)) <= A * (3 + |t|)^2) := by
  refine ((isCompact_closedBall (0 : Complex) 5).exists_bound_of_continuousOn
    zetaTimesSMinusOne_entire_differentiable.continuous.continuousOn).elim fun K hK => ?_
  refine Exists.intro (|K| + 6) (And.intro (by positivity) ?_)
  intro t z hz
  have ht := abs_nonneg t
  have hsize : Norm.norm (z + center t) <= 5/2 + |t| := by
    have ha : Norm.norm ((3 : Complex)/2) = 3/2 := by norm_num [norm_div]
    have hb : Norm.norm (I * (t : Complex)) = |t| := by
      rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (norm_add_le_of_le hz (norm_add_le_of_le ha.le hb.le)).trans (by linarith)
  by_cases high : 2 <= |t|
  case neg =>
    have hs := hK (z + center t) (mem_closedBall_zero_iff.mpr (by linarith))
    exact (hs.trans (le_abs_self K)).trans ((by linarith : |K| <= |K| + 6).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith)))
  have hne : Ne (z + center t) 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp [center] at hi
    have eq : t = -z.im := by linarith
    rw [eq, abs_neg] at high
    linarith [abs_im_le_norm z]
  rw [zetaTimesSMinusOne_entire_eq_mul_riemannZeta hne, norm_mul]
  have hb : Norm.norm (riemannZeta (z + center t)) <= 3 * (3 + |t|) := by
    unfold center
    rw [<- add_assoc]
    exact (GlobalBound hz high).trans (by linarith)
  have ha : Norm.norm (z + center t - 1) <= 2 * (3 + |t|) := by
    exact (norm_sub_le_of_le hsize (show Norm.norm (1 : Complex) <= 1 by simp)).trans (by linarith)
  calc
    _ <= 2 * (3 + |t|) * (3 * (3 + |t|)) := mul_le_mul ha hb (norm_nonneg _) (by positivity)
    _ = 6 * (3 + |t|)^2 := by ring
    _ <= _ := by gcongr; linarith [abs_nonneg K]

private theorem zeta_lower :
    Exists fun m : Real => And (0 < m) (forall t : Real,
      m <= Norm.norm (zetaTimesSMinusOne_entire (center t))) := by
  let b := Norm.norm (riemannZeta 3 / riemannZeta (3 / 2))
  have hb : 0 < b := norm_pos_iff.mpr (div_ne_zero
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))
  refine Exists.intro (1/2 * b) (And.intro (by positivity) ?_)
  intro t
  have h : (center t).re = 3/2 := by simp [center]
  have hn : Ne (center t) 1 := by
    intro heq
    rw [heq, one_re] at h
    norm_num at h
  rw [zetaTimesSMinusOne_entire_eq_mul_riemannZeta hn, norm_mul]
  have ha : 1/2 <= Norm.norm (center t - 1) := by
    have h' := re_le_norm (center t - 1)
    rw [sub_re, h, one_re] at h'
    linarith
  apply mul_le_mul ha _ hb.le (norm_nonneg _)
  unfold b center
  exact_mod_cast ZetaFixedLowerBound t

theorem G.zeta_ne (g : G) {s : Complex} (hs : 1/2 < s.re) (hn : Ne s 1) :
    Ne (riemannZeta s) 0 := by
  have h := g 1 (Exists.intro 0 (by norm_num)) 1 s hs (Or.inr hn)
  rwa [DirichletCharacter.LFunction_modOne_eq] at h

private theorem zeta_disk_ne (g : G) (t : Real) (z : Complex) (hz : Norm.norm z < 1) :
    Ne (zetaTimesSMinusOne_entire (z + center t)) 0 := by
  by_cases h : z + center t = 1
  case pos => simp [h]
  rw [zetaTimesSMinusOne_entire_eq_mul_riemannZeta h]
  refine mul_ne_zero (sub_ne_zero.mpr h) (g.zeta_ne ?_ h)
  have ht : (center t).re = 3/2 := by simp [center]
  rw [add_re, ht]
  linarith [(abs_le.mp (abs_re_le_norm z)).1]

private theorem zeta_disk_log (g : G) :
    Exists fun C : Real => And (0 < C) (forall (t : Real) (z : Complex),
      Norm.norm z < 1 ->
      Real.log (Norm.norm (zetaTimesSMinusOne_entire (z + center t))) -
      Real.log (Norm.norm (zetaTimesSMinusOne_entire (center t))) <=
        C * Real.log (3 + |t|)) := by
  refine zeta_upper.elim fun A ha => zeta_lower.elim fun m hm => ?_
  refine Exists.intro (|Real.log A| + |Real.log m| + 2) (And.intro (by positivity) ?_)
  intro t z hz
  have hu := Real.log_le_log (norm_pos_iff.mpr (zeta_disk_ne g t z hz)) (ha.2 t z hz.le)
  have hl := Real.log_le_log hm.1 (hm.2 t)
  rw [Real.log_mul ha.1.ne' (by positivity), Real.log_pow] at hu
  push_cast at hu
  have hab := le_mul_of_one_le_right (add_nonneg (abs_nonneg (Real.log A))
    (abs_nonneg (Real.log m))) (height_log t)
  linarith only [hu, hl, hab, le_abs_self (Real.log A), neg_le_abs (Real.log m)]

private theorem zeta_remove (g : G) {s : Complex} (hs : 1/2 < s.re)
    (hsep : 1/4 <= Norm.norm (s - 1)) :
    Norm.norm (logDeriv riemannZeta s) <=
      Norm.norm (logDeriv zetaTimesSMinusOne_entire s) + 4 := by
  have hn : Ne s 1 := by
    intro h
    norm_num [h] at hsep
  have heq : Filter.EventuallyEq (nhds s) zetaTimesSMinusOne_entire
      (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_ne.mem_nhds hn] with z hz
    exact zetaTimesSMinusOne_entire_eq_mul_riemannZeta hz
  have h : logDeriv zetaTimesSMinusOne_entire s =
      logDeriv (fun z : Complex => z - 1) s + logDeriv riemannZeta s := by
    rw [<- logDeriv_fun_mul s (f := fun z : Complex => z - 1) (sub_ne_zero.mpr hn)
      (g.zeta_ne hs hn) (differentiableAt_id.sub_const _) (differentiableAt_riemannZeta hn)]
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have h4 : Norm.norm (logDeriv (fun z : Complex => z - 1) s) <= 4 := by
    rw [logDeriv_apply, ((hasDerivAt_id' s).sub_const 1).deriv, norm_div, norm_one]
    exact (one_div_le_one_div_of_le (by norm_num) hsep).trans (by norm_num)
  rw [h]
  have hb := norm_sub_le (logDeriv (fun z : Complex => z - 1) s + logDeriv riemannZeta s)
    (logDeriv (fun z : Complex => z - 1) s)
  rw [add_sub_cancel_left] at hb
  exact hb.trans (add_le_add le_rfl h4)

theorem G.zeta_bound (g : G) :
    Exists fun C : Real => And (0 < C) (forall (d : Real),
      0 < d -> d <= 1/4 -> forall s : Complex,
      1/2+d <= s.re -> s.re <= 2 -> 1/4 <= Norm.norm (s - 1) ->
      Norm.norm (logDeriv riemannZeta s) <= C * Real.log (3 + |s.im|) / d^2) := by
  refine (zeta_disk_log g).elim fun C hC => ?_
  have cp := hC.1
  refine Exists.intro (16 * C + 4) (And.intro (by positivity) ?_)
  intro d hd hd' s hlo hhi hsep
  let c := center s.im
  let w := s - c
  have hw : Norm.norm w <= 1 - d := by
    have heq : w = ((s.re - 3/2 : Real) : Complex) := by
      apply Complex.ext <;> simp [w, c, center]
    rw [heq, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hT := height_log s.im
  have hdf : Differentiable Complex (fun z => zetaTimesSMinusOne_entire (z + c)) :=
    zetaTimesSMinusOne_entire_differentiable.comp (differentiable_id.add_const c)
  have h := disk_bound hdf (zeta_disk_ne g s.im)
    (mul_pos cp (by linarith : 0 < Real.log (3 + |s.im|)))
    (fun z hz => by rw [zero_add]; exact hC.2 s.im z hz) hd hd' hw
  rw [logDeriv_apply, deriv_comp_add_const, show w + c = s by unfold w; ring,
    <- logDeriv_apply] at h
  refine (zeta_remove g (by linarith) hsep).trans ((add_le_add h le_rfl).trans ?_)
  have hsq : d^2 <= Real.log (3 + |s.im|) := by nlinarith
  field_simp
  linarith

end Young.PrimeOrders
