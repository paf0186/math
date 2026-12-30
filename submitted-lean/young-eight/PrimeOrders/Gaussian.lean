import PrimeOrders.Kernel
import WithBV.ShortKhale.MeanMV

/- The Gaussian mean value estimate of ShortKhale.MeanMV applied to
   shifted logarithms. A common positive shift reduces every gap. -/
open Finset Real MeasureTheory ShortKhale
noncomputable section
namespace Young.PrimeOrders

def freq (v : Real) (n : Nat) : Real :=
  -(Real.log (n+v)) / (2*Real.pi)

theorem start_bounds {X n : Nat} (hX : 8 <= X) (hn : Membership.mem (starts X) n) :
    And (1 <= n) (And ((X : Real)/8 <= n) (n <= 4*X)) := by
  have s := mem_Icc.mp hn
  refine And.intro (by omega) (And.intro ?_ s.2)
  have nn : (X : Real) <= 8*n := by exact_mod_cast (show X <= 8*n by omega)
  linarith

theorem gap_le {m n v w : Real} (mn : m <= n) (mv : 0 < m+v) (vw : v <= w) :
    |Real.log (m+w) - Real.log (n+w)| <= |Real.log (m+v) - Real.log (n+v)| := by
  have mw : 0 < m+w := by linarith
  have nv : 0 < n+v := by linarith
  have nw : 0 < n+w := by linarith
  rw [abs_sub_comm, abs_sub_comm (Real.log (m+v)),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log mw (by linarith))),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log mv (by linarith))),
    <- Real.log_div nw.ne' mw.ne', <- Real.log_div nv.ne' mv.ne']
  apply Real.log_le_log (by positivity)
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr mn) (sub_nonneg.mpr vw)]

theorem gap_sq {m n X : Nat} {v : Real} (hm : 1 <= m) (hn : 1 <= n)
    (v0 : 0 <= v) (vx : v <= X) :
    (Real.log ((m+X : Nat) : Real) - Real.log ((n+X : Nat) : Real))^2 <=
      (Real.log (m+v) - Real.log (n+v))^2 := by
  push_cast
  rw [sq_le_sq]
  rcases le_total (m : Real) n with le | le
  . exact gap_le le (by positivity) vx
  . rw [abs_sub_comm, abs_sub_comm (Real.log (m+v))]
    exact gap_le le (by positivity) vx

theorem shift_row {X m : Nat} {v : Real} (hX : 8 <= X)
    (v0 : 0 <= v) (vx : v <= X) (hm : Membership.mem (starts X) m) :
    (starts X).sum (fun n =>
      Real.exp (-Real.pi * (2*Real.pi*X)^2 * (freq v m - freq v n)^2)) <= 11 := by
  let S := (starts X).image (fun n => n+X)
  have lim : forall n, Membership.mem S n -> And (1 <= n) (n <= 5*X) := by
    intro n hn
    refine (mem_image.mp hn).elim fun i hi => ?_
    have b := start_bounds hX hi.1
    omega
  have xp : (0 : Real) < X := by exact_mod_cast (show 0 < X by omega)
  have r := row_sum_le S (5*X) lim X xp (m+X) (mem_image_of_mem _ hm)
  unfold S at r
  rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)] at r
  apply le_trans _ (r.trans (show 1+2*((5*X : Nat) : Real)/X <= 11 by
    push_cast
    field_simp
    linarith))
  apply sum_le_sum
  intro n hn
  apply Real.exp_le_exp.mpr
  have b := gap_sq (start_bounds hX hm).1 (start_bounds hX hn).1 v0 vx
  have pi := Real.pi_pos
  calc
    _ = -Real.pi * (X : Real)^2 * (Real.log (m+v) - Real.log (n+v))^2 := by
      unfold freq
      field_simp
      ring
    _ <= _ := mul_le_mul_of_nonpos_left b (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi.le) (sq_nonneg _))

theorem poly_cont (s : Finset Nat) (c : Nat -> Complex) (l : Nat -> Real) :
    Continuous (dpoly s c l) := by
  unfold dpoly
  apply continuous_finsetSum
  intros
  fun_prop

theorem poly_norm (s : Finset Nat) (c : Nat -> Complex) (l : Nat -> Real) (t : Real) :
    Norm.norm (dpoly s c l t) <= s.sum (fun n => Norm.norm (c n)) := by
  unfold dpoly
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro n _
  rw [norm_mul, Complex.norm_exp]
  simp

theorem poly_integrable (s : Finset Nat) (c : Nat -> Complex) (l : Nat -> Real)
    (U : Real) (up : 0 < U) :
    Integrable (fun t => Real.exp (-Real.pi * (t/U)^2) *
      Norm.norm (dpoly s c l t)^2) volume := by
  have pi := Real.pi_pos
  have g := integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi / U^2)
  apply (g.mul_const ((s.sum (fun n => Norm.norm (c n)))^2)).mono'
  . exact (Continuous.mul (by fun_prop) ((poly_cont s c l).norm.pow 2)).aestronglyMeasurable
  . apply Filter.Eventually.of_forall
    intro t
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 <= Real.exp (-Real.pi * (t/U)^2) * Norm.norm (dpoly s c l t)^2)]
    rw [show -(Real.pi/U^2)*t^2 = -Real.pi*(t/U)^2 by ring]
    have pn := poly_norm s c l t
    gcongr


def gaussCost : Real := Real.exp Real.pi * (2*Real.pi) * 11

theorem gaussCost_pos : 0 < gaussCost := by
  unfold gaussCost
  positivity

theorem poly_mean {X : Nat} {v : Real} (hX : 8 <= X) (v0 : 0 <= v) (vx : v <= X)
    (c : Nat -> Complex) :
    integral (band X) (fun t => Norm.norm (dpoly (starts X) c (freq v) t)^2) <=
      gaussCost * X * (starts X).sum (fun m => Norm.norm (c m)^2) := by
  let U := 2 * Real.pi * X
  have xp : (0 : Real) < X := by exact_mod_cast (show 0 < X by omega)
  have up : 0 < U := by unfold U; positivity
  let w := fun t : Real => Real.exp (-Real.pi * (t/U)^2)
  let p := fun t => Norm.norm (dpoly (starts X) c (freq v) t)^2
  have iw : Integrable (fun t => w t * p t) volume :=
    poly_integrable _ _ _ _ up
  have ip : Continuous p := (poly_cont _ _ _).norm.pow 2
  have bound : integral (band X) p <=
      Real.exp Real.pi * integral volume (fun t => w t * p t) := by
    rw [<- integral_const_mul]
    have int := iw.const_mul (Real.exp Real.pi)
    apply le_trans _ (setIntegral_le_integral
      (s := Set.Ioc (-(X : Real)) (X : Real)) int
      (Filter.Eventually.of_forall (fun t => by unfold w p; positivity)))
    apply setIntegral_mono_on ip.integrableOn_Ioc int.integrableOn measurableSet_Ioc
    intro t ht
    have xu : (X : Real) <= U := by
      unfold U
      nlinarith [Real.pi_gt_three]
    have lo : -1 <= t/U := by field_simp; linarith [ht.1]
    have hi : t/U <= 1 := by field_simp; linarith [ht.2]
    have sq : (t/U)^2 <= 1 := by nlinarith
    have lower : 1 <= Real.exp Real.pi * w t := by
      unfold w
      rw [<- Real.exp_add, Real.one_le_exp_iff]
      nlinarith [Real.pi_pos]
    rw [<- mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) lower
  apply bound.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (weighted_ms_le (starts X) c (freq v) U up) (Real.exp_pos _).le)
  calc
    _ <= Real.exp Real.pi * (U * (starts X).sum (fun m => Norm.norm (c m)^2 * 11)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ up.le
      apply sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (shift_row hX v0 vx hm) (sq_nonneg _)
    _ = _ := by rw [<- sum_mul]; unfold U gaussCost; ring

end Young.PrimeOrders
