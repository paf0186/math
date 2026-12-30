import Eight.Young91Estimate

/- Young 2612.10047, Lemma 9.1. Allow an arbitrary fixed power
   of logarithmic saving as the window length increases. -/
open Finset Filter
noncomputable section
namespace Young.PrimeOrders

namespace Removal

private theorem normalize {l h x : Real} (k : Nat)
    (big : 377487360000 <= l) (long : l^(2*k+23) <= h) (hp : 0 < h) :
    ((4*l^2/h)^2)^2 * (1474560000*x^2*h^3*l^14) <= (x/l^k)^2 := by
  have lp : 0 < l := by linarith
  have key : 377487360000*l^(2*k+22) <= h := by
    apply le_trans _ long
    rw [show 2*k+23 = (2*k+22)+1 by omega, pow_succ' l (2*k+22)]
    exact mul_le_mul_of_nonneg_right big (by positivity)
  calc
    _ = (x/l^k)^2 * (377487360000*l^(2*k+22)/h) := by
      rw [pow_add, mul_comm 2 k, pow_mul]
      field_simp
      ring
    _ <= _ := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hp).mpr key)

theorem replacement_bound {s : Stage} {N : Nat} (r : Sized N s)
    (big : 377487360000 <= Real.log N) (k : Nat)
    (long : Real.log N^(2*k+23) <= s.h) (lo : 1/(4*Real.log N) <= rho s) :
    (Icc N (2*N)).sum (fun n => (test s n - first s n)^2) <= N / Real.log N^k := by
  let l := Real.log N
  change 377487360000 <= l at big
  have l2 : 2 <= l := by linarith
  have l1 : 1 <= l := by linarith
  have lp : 0 < l := by linarith
  change 1/(4*l) <= rho s at lo
  have rp : 0 < rho s := lt_of_lt_of_le (by positivity) lo
  have hp := r.hp
  have hs : l <= s.h := by
    refine le_trans ?_ long
    simpa using (show l^1 <= l^(2*k+23) by gcongr; omega)
  have cap : scale s <= 4*l^2/s.h := by
    have q : (s.q.totient : Real) <= l := (Nat.cast_le.mpr (Nat.totient_le _)).trans r.small
    unfold scale
    calc
      _ <= l/(s.h*(1/(4*l))) := by gcongr
      _ = _ := by field_simp
  have sc : 0 <= scale s := by unfold scale; positivity
  have scaled : (Icc N (2*N)).sum (fun n => (test s n - first s n)^2) =
      scale s ^ 2 * (Icc N (2*N)).sum (fun n => (raw s n)^2) := by
    simp only [error_eq hp rp, mul_pow, mul_sum]
  rw [scaled]
  apply le_of_sq_le_sq _ (by change (0 : Real) <= N/l^k; positivity)
  rw [mul_pow]
  apply le_trans _ (normalize (x := N) k big long (Nat.cast_pos.mpr hp))
  apply mul_le_mul _ (raw_bound r l2 hs) (sq_nonneg _) (sq_nonneg _)
  gcongr

theorem replacement_pow (k : Nat) : Filter.Eventually (fun N : Nat =>
    forall s : Stage, Sized N s -> Real.log N^(2*k+23) <= s.h ->
      (Icc N (2*N)).sum (fun n => (test s n - first s n)^2) <= N / Real.log N^k) atTop := by
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [rho_lower, inf.eventually (eventually_ge_atTop 377487360000)]
    with N bound big s r long
  refine replacement_bound r big k long (bound s ?_ r.scale)
  change 377487360000 <= Real.log N at big
  have l1 : 1 <= Real.log N := by linarith
  have le : Real.log N <= s.h := by
    refine le_trans ?_ long
    simpa using (show Real.log N^1 <= Real.log N^(2*k+23) by gcongr; omega)
  linarith [r.lower]

end Removal

theorem uniformReplacement : UniformReplacement := by
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [Removal.replacement_pow 1, inf.eventually (eventually_ge_atTop 1)]
    with N bound big s r long
  change 1 <= Real.log N at big
  have len : Real.log N^(2*1+23) <= s.h := by
    apply le_trans _ long
    gcongr
    decide
  simpa only [pow_one] using bound s r len

end Young.PrimeOrders
