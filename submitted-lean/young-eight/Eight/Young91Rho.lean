import Eight.PrimeReplacement
import WithBV.PNTAP

/- Young 2612.10047, Section 9. The prime number theorem supplies
   the lower bound for the normalizing sum over (Y,2Y]. -/
open Finset Filter
noncomputable section
namespace Young.PrimeOrders.Removal

private theorem theta_interval : Filter.Eventually (fun y : Real =>
    y/2 <= Chebyshev.theta (2*y) - Chebyshev.theta y) atTop := by
  have data := Young.Analytic.thetaPNT_all 1
  refine data.elim fun C hc => ?_
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (6*C))] with y hy lg
  have bound (x : Real) (hx : y <= x) : abs (Chebyshev.theta x - x) <= x / 6 := by
    have xl : 0 < Real.log x := Real.log_pos (by linarith)
    have xp : 0 < x := by linarith
    refine (hc.2 x (hy.trans hx)).trans ?_
    rw [pow_one]
    field_simp
    have t := lg.trans (Real.log_le_log (by linarith : 0 < y) hx)
    linarith
  have h1 := abs_le.mp (bound y le_rfl)
  have h2 := abs_le.mp (bound (2*y) (by linarith))
  linarith

theorem extra_bounds {s : Stage} (yp : 0 < s.Y) {e : Nat} (he : Membership.mem (extras s) e) :
    s.Y < e /\ (e : Real) <= 2*s.Y /\ e.Prime := by
  have m := mem_filter.mp he
  have b := mem_Ioc.mp m.1
  exact And.intro ((Nat.floor_lt yp.le).mp b.1)
    (And.intro ((Nat.le_floor_iff (by positivity)).mp b.2) m.2)

theorem extras_card {s : Stage} (yp : 0 < s.Y) : ((extras s).card : Real) <= 2*s.Y := by
  have le : (extras s).card <= Nat.floor (2*s.Y) := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  exact (Nat.le_floor_iff (by positivity)).mp le

private theorem theta_diff (s : Stage) (yp : 0 < s.Y) :
    Chebyshev.theta (2*s.Y) - Chebyshev.theta s.Y =
      (extras s).sum (fun e => Real.log e) := by
  apply sub_eq_iff_eq_add'.mpr
  unfold Chebyshev.theta extras
  simp only [sum_filter]
  exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono (by linarith))).symm

theorem rho_lower : Filter.Eventually (fun N : Nat => forall s : Stage,
    Real.log N <= s.Y -> s.Y^10 <= N -> 1 / (4*Real.log N) <= rho s) atTop := by
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  have data := eventually_atTop.mp theta_interval
  refine data.elim fun T hT => ?_
  filter_upwards [inf.eventually (eventually_ge_atTop T), inf.eventually
    (eventually_ge_atTop 2)] with N lt l2 s ly big
  change 2 <= Real.log N at l2
  have lp : 0 < Real.log N := by linarith
  have y2 := l2.trans ly
  have yp : 0 < s.Y := by linarith
  have le : 2*s.Y <= N := by
    calc
      _ <= s.Y^2 := by nlinarith
      _ <= s.Y^10 := by gcongr <;> linarith
      _ <= _ := big
  have t := hT s.Y (lt.trans ly)
  rw [theta_diff s yp] at t
  have sum : s.Y/2 <= 2*s.Y*Real.log N*rho s := by
    refine t.trans ?_
    unfold rho
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have b := extra_bounds yp he
    have ep : (0 : Real) < e := yp.trans b.1
    refine (Real.log_le_log ep (b.2.1.trans le)).trans ?_
    field_simp
    linarith only [b.2.1]
  field_simp
  apply le_of_mul_le_mul_left _ yp
  linarith only [sum]

end Young.PrimeOrders.Removal
