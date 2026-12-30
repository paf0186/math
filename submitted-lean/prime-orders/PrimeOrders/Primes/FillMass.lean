import PrimeOrders.Primes.BlockTests
import PrimeOrders.Primes.Reciprocal

/- The grid loses a bounded reciprocal sum at its two endpoints.
   Use only whole dyadic intervals for the lower estimate. -/
open Filter Finset Real
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem mass_mono {T U : Finset Nat}
    (sub : forall p, Membership.mem T p -> Membership.mem U p)
    (pr : forall p, Membership.mem U p -> Nat.Prime p) : massT T <= massT U := by
  apply sum_le_sum_of_subset_of_nonneg sub
  intro p hp _
  have pos : (2 : Real) <= p := by exact_mod_cast (pr p hp).two_le
  exact div_nonneg (by norm_num) (by linarith)

theorem mem_fills {q p : Nat} {y z : Real} (hy : 0 <= y) (hz : 0 <= z) :
    Membership.mem (fills q y z) p <->
      (y < p /\ (p : Real) <= z) /\ p.Prime /\ Dvd.dvd q (p-1) := by
  rw [fills, mem_filter, mem_Ioc, Nat.floor_lt hy, Nat.le_floor_iff hz]

theorem grid_inner {X q : Nat} {d : Mode} (two : 2 <= cutoff d X)
    (large : 2 <= (X : Real)^(1/20 : Real)) :
    forall p, Membership.mem (fills q ((cutoff d X)^2) ((X : Real)^(1/20 : Real))) p ->
      Membership.mem (onGridFills d X q) p := by
  intro p hp
  have h := (mem_fills (by positivity) (by positivity)).mp hp
  have pp := h.2.1.two_le
  refine (SumBlocks.dyadic_index (by omega : 0 < p-1)).elim fun k hk => ?_
  let r := 2^k
  have rp : r < p := by unfold r; omega
  have pr : p <= 2*r := by unfold r; omega
  have low : cutoff d X <= r := by
    have up : (p : Real) <= 2*r := by exact_mod_cast pr
    nlinarith [h.1.1]
  have high : 2*(r : Real) <= (X : Real)^(1/10 : Real) := by
    have rle : (r : Real) <= p := by exact_mod_cast rp.le
    calc
      _ <= (X : Real)^(1/20 : Real) * (X : Real)^(1/20 : Real) := by gcongr; exact rle.trans h.1.2
      _ = _ := by rw [<- Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]; norm_num
  have span : Grid d X r := And.intro (Exists.intro k rfl) (And.intro low high)
  apply mem_filter.mpr
  refine And.intro ((mem_fills (by linarith) (by positivity)).mpr
    (And.intro (And.intro (low.trans_lt (by exact_mod_cast rp))
      (le_trans (by exact_mod_cast pr) high)) h.2)) ?_
  exact Exists.intro r (And.intro span (And.intro rp pr))

theorem large_loglog (a : Real) :
    Filter.Eventually (fun X : Nat => a <= log (log X)) atTop :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := Real)))).eventually_ge_atTop _

theorem cut_range (d : Mode) :
    Filter.Eventually (fun X : Nat => log X^4000 <= cutoff d X /\
      log X <= cutoff d X /\ cutoff d X <= cutoff .original X) atTop := by
  filter_upwards [long_cutoff 4000, log_large 2] with X h b
  have t : log X <= log X^4000 := by
    have b1 : 1 <= log X := by linarith only [b]
    simpa only [pow_one] using (show log X^1 <= log X^4000 by gcongr; decide)
  cases d
  . exact And.intro h (And.intro (t.trans h) le_rfl)
  . exact And.intro le_rfl (And.intro t h)

theorem small_power (C : Real) : Filter.Eventually (fun X : Nat =>
    C*log X^(9/10 : Real) <= log X) atTop := by
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : Real) < 1/10)).comp inf).eventually_ge_atTop C,
    log_large 1] with X t large
  change C <= log X^(1/10 : Real) at t
  have lp : 0 < log X := by linarith
  apply (mul_le_mul_of_nonneg_right t (by positivity : 0 <= log X^(9/10 : Real))).trans
  rw [<- Real.rpow_add lp]
  norm_num

theorem cut_small (d : Mode) : Filter.Eventually (fun X : Nat =>
    (cutoff d X)^2 <= (X : Real)^(1/20 : Real)) atTop := by
  filter_upwards [cut_range d, small_power 40, log_large 2, eventually_gt_atTop 0]
    with X h s b xp
  have yp : 0 < cutoff d X := by linarith [h.2.1]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, Real.log_rpow (by positivity)]
  have a := log_le_log yp h.2.2
  rw [cutoff, log_exp] at a
  push_cast
  linarith

theorem reciprocal_small {e : Real} (ep : 0 < e) :
    Filter.Eventually (fun y : Real => forall z : Real, y <= z ->
      forall q : Nat, Dyadic q -> (q : Real) <= log y ->
        |massT (fills q y z) - (log (log z) - log (log y)) / q.totient| <= e) atTop := by
  refine reciprocal_estimate.elim fun C h => ?_
  filter_upwards [h.2, Real.tendsto_log_atTop.eventually_ge_atTop (C/e),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with y bound large big z yz q dy small
  have lp : 0 < log y := by linarith
  apply (bound z yz q dy small).trans
  field_simp at large
  field_simp
  linarith

def mainMass (d : Mode) (X q : Nat) :=
  (log (log X) - log (log (cutoff d X))) / q.totient

theorem grid_mass (d : Mode) :
    Filter.Eventually (fun X : Nat => forall q : Nat, Dyadic q ->
      (q : Real) <= log (log X) ->
      mainMass d X q - 50 <= massT (onGridFills d X q) /\
      massT (onGridFills d X q) <= mainMass d X q + 50) atTop := by
  refine (eventually_atTop.mp (reciprocal_small (show (0 : Real) < 1 by norm_num))).elim
    fun A all => ?_
  filter_upwards [log_large A, log_large 2, cut_range d, cut_small d,
    eventually_gt_atTop 0] with X big one h small xp q dy qq
  let y := cutoff d X
  let z := (X : Real)^(1/20 : Real)
  let w := (X : Real)^(1/10 : Real)
  have two : 2 <= y := one.trans h.2.1
  have ylow : log X <= y := h.2.1
  clear h
  have yp : 0 < y := by linarith
  have yp' : 0 < log y := log_pos (by linarith)
  have lp : 0 < log X := by linarith
  have yz : y^2 <= z := small
  have yy : y <= y^2 := by nlinarith only [two]
  have z2 : 2 <= z := two.trans (yy.trans yz)
  have zw : z <= w := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast xp) (by norm_num)
  have ya := big.trans ylow
  have qy := qq.trans (log_le_log lp ylow)
  have q1 : 0 < q := dy.elim fun k hk => by rw [hk]; positivity
  have phi : (1 : Real) <= q.totient := by exact_mod_cast (Nat.totient_pos.mpr q1)
  have pp : (0 : Real) < q.totient := by linarith
  have l := (abs_le.mp (all _ (ya.trans yy) _ yz q dy
    (qy.trans (log_le_log yp yy)))).1
  have u := (abs_le.mp (all _ ya _ (yy.trans (yz.trans zw)) q dy qy)).2
  have zlog : log (log z) = log (log X) - log 20 := by
    unfold z
    rw [Real.log_rpow (by positivity), one_div, inv_mul_eq_div,
      log_div lp.ne' (by norm_num)]
  have ylog : log (log (y^2)) = log 2 + log (log y) := by
    rw [log_pow]; push_cast; rw [log_mul (by norm_num) yp'.ne']
  have wlog : log (log w) <= log (log X) := by
    unfold w
    rw [Real.log_rpow (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  constructor
  . apply le_trans _ (mass_mono (grid_inner two z2 (q := q))
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.1))
    rw [zlog, ylog] at l
    change (log (log X) - log (log y)) / q.totient - 50 <= _
    field_simp at l
    field_simp
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : Real) < 20),
      log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)]
  . have sub : massT (onGridFills d X q) <= massT (fills q y w) :=
      mass_mono (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.1)
    apply sub.trans
    change _ <= (log (log X) - log (log y)) / q.totient + 50
    field_simp at u
    field_simp
    linarith

end Young.PrimeOrders.Primes
