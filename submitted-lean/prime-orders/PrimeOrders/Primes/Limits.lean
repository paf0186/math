import PrimeOrders.Primes.Lower

/- Enlarge the test to include every possible fill with positive
   block length and drop the cofactor condition altogether. -/
open Filter Finset Real
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

def allFills (X : Nat) := fills 8 (log X^400) ((X : Real)^(1/10 : Real))

def noDivisor (P : Nat) : Prop :=
  Exists fun j : Nat => Exists fun m : Nat => Exists fun X : Nat =>
    1 <= j /\ Odd m /\ P = 2^j*m+1 /\ Dyadic X /\ X <= m /\ m < 2*X /\
    forall p, Membership.mem (allFills X) p -> Not (Dvd.dvd p m)

set_option maxRecDepth 8192 in
theorem positive_length {X r p : Nat} (lp : 0 < log X)
    (len : 1 <= (standard X r).h) (rp : r < p) (pr : p.Prime)
    (res : Dvd.dvd 8 (p-1)) (top : (p : Real) <= (X : Real)^(1/10 : Real)) :
    Membership.mem (allFills X) p := by
  have one : (1 : Real) <= (r : Real)^(1/100 : Real) / log X^4 :=
    by simpa using ((Nat.le_floor_iff (by positivity : 0 <= (r : Real)^(1/100 : Real) / log X^4)).mp len)
  have le : log X^4 <= (r : Real)^(1/100 : Real) := by field_simp at one; exact one
  have b : log X^400 <= (r : Real) := by
    calc
      _ = (log X^4)^100 := by rw [<- pow_mul]
      _ <= ((r : Real)^(1/100 : Real))^100 := by gcongr
      _ = _ := by
        rw [<- Real.rpow_mul_natCast (by positivity)]
        norm_num
  exact (mem_fills (by positivity) (by positivity)).mpr (And.intro
    (And.intro (b.trans_lt (by exact_mod_cast rp)) top) (And.intro pr res))

set_option maxRecDepth 8192 in
theorem all_bands : Filter.Eventually (fun X : Nat => BandConditions X (allFills X)) atTop := by
  filter_upwards [band_bound, log_large 2] with X band big
  have lp : 0 < log X := by linarith
  apply band _
  . intro p hp
    have h := (mem_fills (by positivity) (by positivity)).mp hp
    exact And.intro h.2.1 (And.intro h.2.2 h.1.2)
  . intro p hp
    exact (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1

set_option maxRecDepth 8192 in
theorem all_mass : Filter.Eventually (fun X : Nat =>
    exp (-1050)*rate .extended X <= exp (-massT (allFills X))) atTop := by
  refine (eventually_atTop.mp (reciprocal_small (show (0 : Real) < 1 by norm_num))).elim
    fun A all => ?_
  filter_upwards [log_large A, log_large 2, large_loglog 8, cut_range .extended,
    cut_small .extended, eventually_gt_atTop 0] with X big two eight cut small xp
  have l : 1 <= log X := by linarith only [two]
  have lp : 0 < log X := by linarith only [two]
  have ll : 0 < log (log X) := by linarith only [eight]
  let y := log X^400
  let z := (X : Real)^(1/10 : Real)
  have low : log X <= y := by
    simpa only [pow_one] using (show log X^1 <= log X^400 by gcongr; decide)
  have yz : y <= z := by
    have up : y <= cutoff .extended X := by change log X^400 <= log X^4000; gcongr; decide
    have c := cut.2.1
    have step : cutoff .extended X <= cutoff .extended X ^ 2 := by nlinarith only [c, two]
    exact up.trans (step.trans (small.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast xp) (by norm_num))))
  have qy := eight.trans (log_le_log lp low)
  have h := (abs_le.mp (all y (big.trans low) z yz 8 dyadic_eight (by simpa using qy))).2
  have yl : log (log y) = log 400 + log (log (log X)) := by
    unfold y
    rw [log_pow]; push_cast; rw [log_mul (by norm_num) ll.ne']
  have zl : log (log z) <= log (log X) := by
    unfold z
    rw [Real.log_rpow (by positivity)]
    exact log_le_log (by positivity) (by linarith only [lp])
  rw [yl, show Nat.totient 8 = 4 by decide] at h
  push_cast at h
  have p : 0 < rate .extended X := by unfold rate; positivity
  rw [<- exp_log p, <- exp_add, exp_le_exp, rate, Real.log_rpow (by positivity),
    log_div ll.ne' lp.ne']
  change _ <= -massT (fills 8 y z)
  linarith only [h, zl, log_nonneg (show (1 : Real) <= 400 by norm_num)]

theorem unavoidable (j : Nat) (hj : 1 <= j) : FixedLower noDivisor (rate .extended) j := by
  apply (sum_blocks noDivisor .extended).2 j hj
  apply lower_of_avoidance .extended j hj noDivisor allFills all_bands all_mass
  intro X dx
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  have av := mem_filter.mp hm
  have sm := mem_filter.mp av.1
  have loc := mem_Ico.mp sm.1
  apply (mem_block (F := noDivisor) (X := X) (j := j) (m := m)).mpr
  exact And.intro av.1 (Exists.intro j (Exists.intro m (Exists.intro X
    (And.intro hj (And.intro sm.2.1 (And.intro rfl (And.intro dx
      (And.intro loc.1 (And.intro loc.2 av.2)))))))))

end Young.PrimeOrders.Primes
