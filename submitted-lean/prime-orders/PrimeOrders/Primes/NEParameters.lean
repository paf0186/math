import PrimeOrders.Primes.FillMass

/- For each cofactor interval choose a single dyadic scale on the
   original grid. The target parameter X = N*r need not be dyadic. -/
open Filter Real
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem choose_powers {alpha : Real} (a : alpha < 1/14) :
    Exists fun beta : Real => 1/100 <= beta /\ beta < 1/14 /\
      Exists fun k : Nat => 2 <= k /\ alpha + beta*(1/(k : Real)) < beta := by
  refine (exists_between (show max alpha (1/100 : Real) < 1/14 from
    max_lt a (by norm_num))).elim fun beta h => ?_
  have ha := (le_max_left _ _).trans_lt h.1
  have hb := (le_max_right _ _).trans_lt h.1
  have pos : 0 < beta-alpha := by linarith
  refine (exists_nat_gt (max 2 (beta/(beta-alpha)))).elim fun k hk => ?_
  have k2 : 2 <= k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have kp : (0 : Real) < k := by exact_mod_cast (show 0 < k by omega)
  have t := (le_max_right _ _).trans_lt hk
  refine Exists.intro beta (And.intro hb.le (And.intro h.2
    (Exists.intro k (And.intro k2 ?_))))
  field_simp at t
  field_simp
  linarith

theorem dyadic_above {y : Real} (one : 1 <= y) :
    Exists fun r : Nat => Dyadic r /\ y <= r /\ (r : Real) <= 2*y := by
  have lo : 1 <= Nat.floor y := Nat.le_floor (by simpa using one)
  refine (SumBlocks.dyadic_index lo).elim fun k hk => ?_
  refine Exists.intro (2*2^k) (And.intro (Exists.intro (k+1) (pow_succ' _ _).symm)
    (And.intro ?_ ?_))
  . exact ((Nat.floor_lt (by linarith : 0 <= y)).mp hk.2.2).le
  . push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast
      (Nat.le_floor_iff (by linarith : 0 <= y)).mp hk.2.1) (by norm_num)

theorem ne_scale (beta : Real) (bp : 0 < beta) (k : Nat) :
    Filter.Eventually (fun N : Nat => Exists fun r : Nat =>
      Grid .original (N*r) r /\
      (r : Real) <= 25 * exp (log N^(9/10 : Real))^2 /\
      (stage (N*r) r beta).Y^(4*k+2) <= N) atTop := by
  let a := ((4*k+2 : Nat) : Real) * beta
  have ap : 0 < a := by unfold a; positivity
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [small_power 40, small_power (2*a), log_large 4, eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (by norm_num : (0 : Real) < 9/10)).comp inf).eventually_ge_atTop 2]
    with N s t big np two
  let L := log N^(9/10 : Real)
  change 2 <= L at two
  have lp : 0 < log N := by linarith only [big]
  refine (dyadic_above (one_le_exp (by linarith : 0 <= 3/2*L))).elim fun r h => ?_
  have rp : (0 : Real) < r := (exp_pos _).trans_le h.2.1
  have lower : 3/2*L <= log r := by simpa using log_le_log (exp_pos _) h.2.1
  have upper : log r <= 2*L := by
    have q := log_le_log rp h.2.2
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at q
    linarith only [q, two, Real.log_two_lt_d9]
  have eq : log ((N*r : Nat) : Real) = log N + log r := by
    rw [Nat.cast_mul, log_mul (by positivity) rp.ne']
  change 40*L <= log N at s
  have short : log ((N*r : Nat) : Real) <= 3/2 * log N := by rw [eq]; linarith
  have xn : (0 : Real) < (N*r : Nat) := by push_cast; positivity
  refine Exists.intro r (And.intro (And.intro h.1 (And.intro ?_ ?_)) (And.intro ?_ ?_))
  . apply (log_le_log_iff (exp_pos _) rp).mp
    rw [log_exp]
    calc
      _ <= (3/2 * log N)^(9/10 : Real) := Real.rpow_le_rpow
        (Real.log_natCast_nonneg _) short (by norm_num)
      _ = (3/2 : Real)^(9/10 : Real) * L := Real.mul_rpow (by norm_num) lp.le
      _ <= 3/2 * L := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by linarith)
      _ <= _ := lower
  . apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) rp.ne', Real.log_rpow xn, eq]
    linarith [Real.log_two_lt_d9]
  . apply (log_le_log_iff rp (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity), log_pow, log_exp]
    push_cast
    change log r <= log 25 + 2*L
    linarith [log_nonneg (by norm_num : (1 : Real) <= 25)]
  . change ((r : Real)^beta)^(4*k+2) <= N
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, Real.log_rpow rp, <- mul_assoc]
    exact (mul_le_mul_of_nonneg_left upper ap.le).trans (by
      change a*(2*L) <= log N
      rw [show a*(2*L) = 2*a*L by ring]
      exact t)

theorem room_power {delta : Real} (dp : 0 < delta) :
    Filter.Eventually (fun X : Nat => forall r : Nat, Grid .original X r ->
      log X^13 <= (r : Real)^delta) atTop := by
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [log_large 1, inf.eventually (PrimesReview.log_pow_le_rpow 1
    (13/delta) (by norm_num : (0 : Real) < 9/10))] with X big pow r grid
  have lp : 0 < log X := by linarith
  have rp := grid_pos grid
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, Real.log_rpow (by positivity)]
  push_cast
  change (13/delta)*log (log X)^1 <= log X^(9/10 : Real) at pow
  rw [pow_one] at pow
  have low := log_le_log (exp_pos _) grid.2.1
  rw [log_exp] at low
  have u := pow.trans low
  field_simp at u
  linarith

end Young.PrimeOrders.Primes
