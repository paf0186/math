import PrimeOrders.Primes.Grids
import Mathlib.MeasureTheory.Function.Floor

/- Unit intervals for the two directions of the comparison with GridSI. -/
open Filter Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

private def cell (n : Nat) := Set.Ico (n : Real) (n+1)

private def stepSum (s : Finset Nat) (f : Nat -> Real) (x : Real) :=
  s.sum fun n => (cell n).indicator (fun _ => f n) x

private theorem stepSum_eq {s : Finset Nat} (f : Nat -> Real) {x : Real}
    (hx : 0 <= x) (hs : Membership.mem s (Nat.floor x)) :
    stepSum s f x = f (Nat.floor x) := by
  unfold stepSum
  rw [sum_eq_single_of_mem _ hs]
  . exact Set.indicator_of_mem ((Nat.floor_eq_iff hx).mp rfl) _
  . intro n _ ne
    apply Set.indicator_of_notMem
    exact fun h => ne ((Nat.floor_eq_iff hx).mpr h).symm

private theorem cell_int (n : Nat) (v : Real) :
    Integrable ((cell n).indicator (fun _ => v)) volume := by
  rw [integrable_indicator_iff (show MeasurableSet (cell n) from measurableSet_Ico)]
  unfold cell
  exact integrableOn_const

private theorem cell_length (n : Nat) : volume.real (cell n) = 1 := by
  rw [cell, Real.volume_real_Ico_of_le (by linarith)]
  ring

private theorem stepSum_integral (s : Finset Nat) (f : Nat -> Real) (D : Set Real) :
    integral (volume.restrict D) (stepSum s f) =
      s.sum fun n => volume.real (Set.inter (cell n) D) * f n := by
  unfold stepSum
  rw [integral_finsetSum s (fun n _ => (cell_int n (f n)).restrict)]
  apply sum_congr rfl
  intro n _
  have hm : MeasurableSet (cell n) := measurableSet_Ico
  rw [integral_indicator_const _ hm, measureReal_restrict_apply hm, smul_eq_mul]
  rfl

private theorem floor_start {N x : Real} {X : Nat}
    (hN : 12 <= N) (lo : N <= X) (hi : (X : Real) <= N+1)
    (hx : Membership.mem (Set.Icc (N/3) (3*N)) x) :
    Membership.mem (starts X) (Nat.floor x) := by
  have xl := hx.1
  have xu := hx.2
  refine mem_Icc.mpr (And.intro (Nat.le_floor ?_) ?_)
  . have le : (4 : Real) * ((X/4 : Nat) : Real) <= X := by
      exact_mod_cast Nat.mul_div_le X 4
    linarith
  . have le := Nat.floor_le (show 0 <= x by linarith)
    exact_mod_cast (show (Nat.floor x : Real) <= 4*X by linarith)

/-- For integral lengths each complete unit cell gives one summand of GridSI. -/
theorem grid_of_integral : IntegralGrid := by
  intro N q h B hN _ bound a aq ha
  let D := Set.Icc ((N : Real)/3) (3*N)
  let f := fun n => (theta q a n h - (h : Real) / q.totient)^2
  have hN' : 12 <= (N : Real) := by exact_mod_cast hN
  have eq : meanSq N q a h = integral (volume.restrict D) (stepSum (starts N) f) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have xl : (N : Real)/3 <= x := hx.1
    have xp : 0 <= x := by linarith
    rw [stepSum_eq f xp (floor_start hN' le_rfl (by linarith) hx)]
    change (thetaR q a x h - (h : Real) / q.totient)^2 = _
    rw [thetaR, Nat.floor_add_natCast xp, Nat.add_sub_cancel_left]
  have sub : LE.le (core N) (starts N) := by
    intro n hn
    have := mem_Icc.mp hn
    exact mem_Icc.mpr (by omega)
  have whole (n : Nat) (hn : Membership.mem (core N) n) :
      Set.inter (cell n) D = cell n := by
    apply Set.inter_eq_self_of_subset_left
    intro x hx
    have := mem_Icc.mp hn
    have low : (N : Real) <= 3*n := by exact_mod_cast (show N <= 3*n by omega)
    have high : (n : Real)+1 <= 3*N := by exact_mod_cast (show n+1 <= 3*N by omega)
    exact And.intro (le_trans (by linarith : (N : Real)/3 <= n) hx.1) (hx.2.le.trans high)
  apply le_trans _ (bound a aq ha)
  rw [eq, stepSum_integral]
  calc
    _ = (core N).sum (fun n => volume.real (Set.inter (cell n) D) * f n) := by
      apply sum_congr rfl
      intro n hn
      rw [whole n hn, cell_length, one_mul]
    _ <= _ := sum_le_sum_of_subset_of_nonneg sub (fun n _ _ =>
      mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- A bound depending only on the floor of the start may be summed over
    all unit cells meeting the interval, including both partial cells. -/
theorem meanSq_le_starts {N h : Real} {X q a : Nat} (hN : 12 <= N)
    (lo : N <= X) (hi : (X : Real) <= N+1) (f : Nat -> Real)
    (pos : forall n : Nat, 0 <= f n)
    (bound : forall x : Real, 0 <= x ->
      (thetaR q a x h - h / q.totient)^2 <= f (Nat.floor x)) :
    meanSq N q a h <= (starts X).sum f := by
  let D := Set.Icc (N/3) (3*N)
  have it : Integrable (stepSum (starts X) f) volume :=
    integrable_finsetSum _ fun n _ => cell_int n (f n)
  let err := fun x => (thetaR q a x h - h / q.totient)^2
  have meas : Measurable err := by
    let e := fun z : Prod Nat Nat => (theta q a z.1 (z.2-z.1) - h / q.totient)^2
    let pair := fun x : Real => (Nat.floor x, Nat.floor (x+h))
    have m : Measurable pair := by
      unfold pair
      fun_prop
    change Measurable (Function.comp e pair)
    exact (measurable_of_countable e).comp m
  have dom : Filter.Eventually (fun x => err x <= stepSum (starts X) f x)
      (ae (volume.restrict D)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet D from measurableSet_Icc)]
      with x hx
    have xl : N/3 <= x := hx.1
    have xp : 0 <= x := by linarith
    rw [stepSum_eq f xp (floor_start hN lo hi hx)]
    exact bound x xp
  have finite : Integrable err (volume.restrict D) := by
    apply it.restrict.mono' meas.aestronglyMeasurable
    filter_upwards [dom] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 <= err x from sq_nonneg _)]
    exact hx
  calc
    _ <= integral (volume.restrict D) (stepSum (starts X) f) :=
      integral_mono_ae finite it.restrict dom
    _ <= _ := by
      rw [stepSum_integral]
      apply sum_le_sum
      intro n _
      apply mul_le_of_le_one_left (pos n)
      exact (measureReal_mono Set.inter_subset_left (by unfold cell; finiteness)).trans_eq
        (cell_length n)

end Young.PrimeOrders.Primes
