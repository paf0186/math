import PrimeOrders.Dual
import PrimeOrders.Continuity

open MeasureTheory Finset Real Young.PrimeOrders.PerronShift
noncomputable section
namespace Young.PrimeOrders

theorem power_phase {X n : Nat} {v : Real} (hp : 0 < n+v) (t : Real) :
    (((n : Real)+v : Real) : Complex)^line X t =
      (((n : Real)+v : Real) : Complex)^(sigma X : Complex) * phase v n t := by
  have ne := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [line, Complex.cpow_add _ _ ne, Complex.cpow_def_of_ne_zero ne
    ((t : Complex)*Complex.I), <- Complex.ofReal_log hp.le]
  unfold phase freq
  congr 2
  push_cast
  have pi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem wave_eq {X n : Nat} {v : Real} (hp : 0 < n+v) (f : Real -> Complex) :
    wave X f (n+v) = (((n : Real)+v : Real) : Complex)^(sigma X : Complex) *
      coefficient X v f n := by
  unfold coefficient wave
  rw [<- integral_const_mul]
  congr 1
  funext t
  rw [power_phase hp]
  ring

theorem power_bound {X : Nat} {x : Real} (hX : 8 <= X) (xp : 0 < x)
    (x5 : x <= 5*X) :
    Norm.norm ((x : Complex)^(sigma X : Complex)) ^ 2 <= 5*Real.exp 4 * X := by
  have big : (8 : Real) <= X := by exact_mod_cast hX
  have logp : 0 < Real.log X := Real.log_pos (by linarith)
  have lx : Real.log x <= 2*Real.log X := by
    rw [two_mul, <- Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log xp
    nlinarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos xp, Complex.ofReal_re,
    Real.rpow_def_of_pos xp, sq, <- Real.exp_add]
  calc
    _ <= Real.exp (Real.log x + 4) := by
      apply Real.exp_le_exp.mpr
      unfold sigma
      field_simp
      linarith
    _ = x*Real.exp 4 := by rw [Real.exp_add, Real.exp_log xp]
    _ <= _ := by linarith [mul_le_mul_of_nonneg_right x5 (Real.exp_pos 4).le]

def waveCost : Real := 5 * Real.exp 4 * gaussCost

theorem waveCost_pos : 0 < waveCost := by
  have := gaussCost_pos
  unfold waveCost
  positivity

theorem wave_mean {X : Nat} {v : Real} {f : Real -> Complex}
    (hX : 8 <= X) (v0 : 0 <= v) (vx : v <= X) (hf : Continuous f) :
    (starts X).sum (fun n => Norm.norm (wave X f (n+v))^2) <=
      waveCost * X^2 * integral (band X) (fun t => Norm.norm (f t)^2) := by
  calc
    _ <= 5*Real.exp 4 * X * (starts X).sum
        (fun n => Norm.norm (coefficient X v f n)^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      have b := start_bounds hX hn
      have nx : (n : Real) <= 4*X := by exact_mod_cast b.2.2
      have np : 0 < n+v := by have := b.1; positivity
      rw [wave_eq np, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (power_bound hX np (by linarith)) (sq_nonneg _)
    _ <= _ := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (coefficient_mean hX v0 vx hf) (by positivity))
      exact le_of_eq (by unfold waveCost; ring)

theorem wave_cont {X : Nat} {x h : Real} {f : Real -> Complex}
    (hL : 4 <= Real.log X) (xp : 0 < x) (hf : Continuous f) :
    ContinuousOn (fun v => wave X f (x+v)) (Set.Icc 0 h) := by
  let D := fun t => Norm.norm (f t) * (x+h) ^ sigma X
  have sig : 0 <= sigma X := by
    have := line_re_pos hL 0
    rw [line_re] at this
    linarith
  unfold wave
  apply continuousOn_of_dominated (bound := D)
  . intro v hv
    have pos := add_pos_of_pos_of_nonneg xp hv.1
    exact (hf.mul ((lineContinuous X).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr pos.ne')))).aestronglyMeasurable
  . intro v hv
    apply Filter.Eventually.of_forall
    intro t
    have pos := add_pos_of_pos_of_nonneg xp hv.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos pos, line_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pos.le
      (by linarith [hv.2]) sig) (norm_nonneg _)
  . exact (hf.norm.mul continuous_const).integrableOn_Ioc
  . apply Filter.Eventually.of_forall
    intro t
    have z : ContinuousOn (fun v : Real => ((x+v : Real) : Complex)) (Set.Icc 0 h) :=
      by fun_prop
    exact continuousOn_const.mul (z.cpow continuousOn_const (fun v hv =>
      Complex.ofReal_mem_slitPlane.mpr (add_pos_of_pos_of_nonneg xp hv.1)))

end Young.PrimeOrders
