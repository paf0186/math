import PrimeOrders.Primes.MassRates
import PrimeOrders.Primes.Bands
import PrimeOrders.Primes.Distribution

/- Avoiding all the available primes forces a miss, independently of
   their eligibility or the success of any cofactor. -/
open Filter Finset Real
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

set_option maxRecDepth 8192 in
theorem band_bound : Filter.Eventually (fun X : Nat => forall T : Finset Nat,
    SieveSet X T -> (forall r, Membership.mem T r -> log X^400 < r) ->
    BandConditions X T) atTop := by
  refine (eventually_atTop.mp (reciprocal_small (show (0 : Real) < 1/25 by norm_num))).elim
    fun A all => ?_
  filter_upwards [log_large A, log_large 2, large_loglog 8, eventually_gt_atTop 0]
    with X big one eight xp T set low
  refine And.intro set (And.intro low ?_)
  intro i
  by_cases empty : bandPrimes X i T = ({} : Finset Nat)
  . rw [empty, massT, sum_empty]; norm_num
  refine (Finset.ne_empty_iff_nonempty.mp empty).elim fun p hp => ?_
  let y := boundary X (i+1)
  let z := boundary X i
  have yp : 0 < y := by unfold y boundary; positivity
  have zp : 0 < z := by unfold z boundary; positivity
  have eq : z = y^4 := by
    unfold z y boundary
    rw [<- Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [pow_succ]
    push_cast
    ring
  have mem := mem_filter.mp hp
  have yz : y <= z := mem.2.1.le.trans mem.2.2
  have lp : 0 < log X := by linarith
  have four : log X^4 <= log X^400 := by
    have : 1 <= log X := by linarith only [one]
    gcongr; decide
  have yl : log X <= y := by
    by_contra! t
    have h : y^4 <= log X^4 := by gcongr
    have b : log X^400 < z := (low p mem.1).trans_le mem.2.2
    rw [eq] at b
    exact b.not_ge (h.trans four)
  have qy : (8 : Real) <= log y := eight.trans (log_le_log lp yl)
  have ly : 0 < log y := by linarith only [qy]
  have sub : massT (bandPrimes X i T) <= massT (fills 8 y z) := by
    apply mass_mono _ (fun r hr => (mem_filter.mp hr).2.1)
    intro r hr
    have m := mem_filter.mp hr
    have u := set r m.1
    exact (mem_fills yp.le zp.le).mpr (And.intro m.2 (And.intro u.1 u.2.1))
  have a := (abs_le.mp (all y (big.trans yl) z yz 8 dyadic_eight (by simpa using qy))).2
  have dif : log (log z) = 2*log 2 + log (log y) := by
    rw [eq, log_pow]; push_cast; rw [log_mul (by norm_num) ly.ne']
    rw [show (4 : Real) = 2^2 by norm_num, log_pow]; norm_num
  rw [dif, show Nat.totient 8 = 4 by decide] at a
  push_cast at a
  linarith only [sub, a, Real.log_two_lt_d9]

set_option maxRecDepth 8192 in
theorem grid_bands (d : Mode) : Filter.Eventually (fun X : Nat =>
    BandConditions X (onGridFills d X 8)) atTop := by
  filter_upwards [band_bound, cut_range d, log_large 2] with X bands h big
  apply bands _ (grid_sieve (dvd_refl 8))
  intro p hp
  have one : 1 <= log X := by linarith only [big]
  have small : log X^400 <= log X^4000 := by gcongr; decide
  have cp : 0 <= cutoff d X := by linarith only [big, h.2.1]
  have mem := mem_filter.mp (mem_filter.mp hp).1
  exact (small.trans h.1).trans_lt ((Nat.floor_lt cp).mp (mem_Ioc.mp mem.1).1)

theorem small_discrepancy {C a : Real} (_cp : 0 < C) (ap : 0 < a) (d : Mode) :
    Filter.Eventually (fun X : Nat => C*X/log X^6 <= a*X/log X * rate d X) atTop := by
  filter_upwards [log_large (C/a), log_large (exp 1), log_large 1] with X large big one
  have lp : 0 < log X := by linarith
  have bound : C <= a*log X := by field_simp at large; linarith
  calc
    _ <= (a*log X)*X/log X^6 := by gcongr
    _ = a*X*(1/log X^5) := by field_simp
    _ <= a*X*(1/log X^2) := by gcongr; decide
    _ <= a*X*(rate d X/log X) := mul_le_mul_of_nonneg_left
      (SumBlocks.density_ge d big) (by positivity)
    _ = _ := by ring

theorem lower_of_avoidance (d : Mode) (j : Nat) (hj : 1 <= j)
    (F : Nat -> Prop) (U : Nat -> Finset Nat)
    (conditionsT : Filter.Eventually (fun X : Nat => BandConditions X (U X)) atTop)
    (massTbound : Filter.Eventually (fun X : Nat =>
      exp (-1050) * rate d X <= exp (-massT (U X))) atTop)
    (sub : forall X : Nat, Dyadic X ->
      ((avoids (sample X j) (U X)).card : Real) <= blockCount F X j) :
    BlockLower F (rate d) j := by
  refine band_sieve.elim fun c hc => hc.elim fun K sieve => ?_
  refine distribution.elim fun a ha => ha.elim fun C dist => ?_
  have cp := sieve.1
  have ap := dist.1
  let k := c*a*exp (-1050)/2
  have kp : 0 < k := by unfold k; positivity
  refine Exists.intro k (And.intro kp ?_)
  filter_upwards [conditionsT, sieve.2.2, dist.2.2, log_large ((2 : Real)^j),
    log_large 1, massTbound, small_discrepancy dist.2.1 kp d]
    with X conditions bands data large one mass err dx
  have lp : 0 < log X := by linarith
  have cap : (2 : Real)^j <= log X^3 := by
    apply large.trans
    simpa only [pow_one] using (show log X^1 <= log X^3 by gcongr; decide)
  refine (data j hj cap).elim fun t ht => ?_
  have tp : 0 <= t := le_trans (by positivity) ht.1
  let T := U X
  have bound := (bands T conditions (sample X j) t tp).1
  have main : 2*(k*X/log X * rate d X) <= c*t*exp (-massT T) := by
    calc
      _ = c*(a*X/log X)*(exp (-1050)*rate d X) := by unfold k; ring
      _ <= c*(a*X/log X)*exp (-massT T) :=
        mul_le_mul_of_nonneg_left mass (by positivity)
      _ <= _ := by gcongr; exact ht.1
  apply le_trans _ (sub X dx)
  apply le_trans _ bound
  linarith only [main, err, ht.2.2]

theorem tests_lower (d : Mode) (b j : Nat) (hj : 1 <= j) :
    BlockLower (missed b d) (rate d) j := by
  refine lower_of_avoidance d j hj _ (fun X => onGridFills d X 8) (grid_bands d)
    ((second_mass d).mono fun _ h => h.1) ?_
  intro X dx
  exact avoided_misses (b := b) (j := j) (d := d) (T := eligibleFills b d) dx _
    (fun _ hp => (mem_filter.mp hp).1)

end Young.PrimeOrders.Primes
