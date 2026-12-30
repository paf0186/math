import PrimeOrders.Primes.Counting

/- Farrell 2612.09452v1, Section 4.1 and Theorem 4.2.
   We use the prime counting main term in Young.Analytic.bv. The
   endpoints a*X and 2*a*X count a*m+1 for X <= m < 2*X exactly. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
namespace Distribution

def step (j d : Nat) := 2^(j+1)*d

def residue (j d : Nat) := 2^j*d+1

theorem step_eq (j d : Nat) : step j d = 2*(2^j*d) := by
  unfold step
  ring

theorem reduced {j : Nat} (hj : 1 <= j) (d : Nat) :
    Nat.Coprime (residue j d) (step j d) := by
  have even : Even (2^j*d) := even_iff_two_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : Ne j 0)) d)
  rw [step_eq, residue]
  exact (Nat.coprime_two_right.mpr even.add_one).mul_right (by simp)

theorem phi (j : Nat) {d : Nat} (hd : Odd d) :
    (step j d).totient = 2^j*d.totient := by
  rw [step, Nat.totient_mul ((Nat.coprime_two_left.mpr hd).pow_left (j+1)),
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

theorem residue_iff {p d : Nat} (hp : 1 <= p) (hd : Odd d) (j : Nat) :
    Nat.ModEq (step j d) p (residue j d) <->
    Exists fun m : Nat => Odd m /\ Dvd.dvd d m /\ p = 2^j*m+1 := by
  rw [step_eq, residue]
  constructor
  . intro h
    have dp : 0 < d := by have := Nat.odd_iff.mp hd; omega
    have ad : 0 < 2^j*d := by positivity
    have le : 2^j*d+1 <= p := h.symm.le_of_lt_add (by omega)
    refine ((Nat.modEq_iff_exists_eq_add le).mp h.symm).elim fun k hk => ?_
    have odd : Odd (2*k+1) := odd_iff_exists_bit1.mpr (Exists.intro k rfl)
    refine Exists.intro (d*(2*k+1)) (And.intro (hd.mul odd)
      (And.intro (dvd_mul_right _ _) ?_))
    rw [hk]
    ring
  . intro h
    refine h.elim fun m hm => ?_
    refine hm.2.1.elim fun k hk => ?_
    rw [hk] at hm
    refine (Nat.odd_mul.mp hm.1).2.exists_bit1.elim fun l hl => ?_
    rw [hm.2.2, hl, show 2^j*(d*(2*l+1))+1 = 2*(2^j*d)*l+(2^j*d+1) by ring]
    exact Nat.ModEq.modulus_mul_add

def progression (n q r : Nat) :=
  (Nat.primesLE n).filter fun p => Nat.ModEq q p r

theorem in_difference {n q r p : Nat} :
    Membership.mem (SDiff.sdiff (progression (2*n) q r) (progression n q r)) p <->
    Membership.mem (Ioc n (2*n)) p /\ p.Prime /\ Nat.ModEq q p r := by
  refine (mem_sdiff (s := progression (2*n) q r) (t := progression n q r) (a := p)).trans ?_
  simp only [progression, mem_filter, Nat.mem_primesLE, mem_Ioc]
  constructor
  . intro h
    have lo : n < p := lt_of_not_ge fun le =>
      h.2 (And.intro (And.intro le h.1.1.2) h.1.2)
    exact And.intro (And.intro lo h.1.1.1) (And.intro h.1.1.2 h.1.2)
  . intro h
    exact And.intro (And.intro (And.intro h.1.2 h.2.1) h.2.2)
      fun bad => (not_le.mpr h.1.1) bad.1.1

theorem interval_iff {a X m : Nat} (ha : 0 < a) :
    Membership.mem (Ioc (a*X) (2*(a*X))) (a*m+1) <->
      Membership.mem (Ico X (2*X)) m := by
  rw [mem_Ioc, mem_Ico, show 2*(a*X) = a*(2*X) by ring, Nat.lt_succ_iff,
    Nat.succ_le_iff, Nat.mul_le_mul_left_iff ha, Nat.mul_lt_mul_left ha]

theorem real_card_diff {s t : Finset Nat} (h : forall p, Membership.mem s p ->
    Membership.mem t p) : ((SDiff.sdiff t s).card : Real) = (t.card : Real) - s.card := by
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast card_sdiff_add_card_eq_card (s := s) (t := t) (fun _ hp => h _ hp)

/-- Divisibility in the sample selects one progression on the prime side. -/
theorem sample_count (X j : Nat) {d : Nat} (hd : Odd d) :
    (((sample X j).filter fun m => Dvd.dvd d m).card : Real) =
    ((progression (2*(2^j*X)) (step j d) (residue j d)).card : Real) -
      (progression (2^j*X) (step j d) (residue j d)).card := by
  have inc (p : Nat) (hp : Membership.mem (progression (2^j*X) (step j d) (residue j d)) p) :
      Membership.mem (progression (2*(2^j*X)) (step j d) (residue j d)) p :=
    mem_filter.mpr (And.intro (Nat.primesLE_mono (by omega) (mem_filter.mp hp).1)
      (mem_filter.mp hp).2)
  rw [<- real_card_diff inc, Nat.cast_inj]
  apply card_bij (fun m _ => 2^j*m+1)
  . intro m hm
    have h := mem_filter.mp hm
    have b := mem_filter.mp h.1
    refine in_difference.mpr (And.intro ((interval_iff (by positivity)).mpr b.1)
      (And.intro b.2.2 ?_))
    exact (residue_iff b.2.2.one_le hd j).mpr
      (Exists.intro m (And.intro b.2.1 (And.intro h.2 rfl)))
  . intro m _ k _ eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^j) (Nat.add_right_cancel eq)
  . intro p hp
    have h := in_difference.mp hp
    refine ((residue_iff h.2.1.one_le hd j).mp h.2.2).elim fun m hm => ?_
    refine Exists.intro m (Exists.intro ?_ hm.2.2.symm)
    rw [hm.2.2] at h
    exact mem_filter.mpr (And.intro (mem_filter.mpr (And.intro
      ((interval_iff (by positivity)).mp h.1) (And.intro hm.1 h.2.1))) hm.2.1)

def deviation (n q : Nat) (a : Units (ZMod q)) : Real :=
  |(({p : Nat | p.Prime /\ (p : ZMod q) = (a : ZMod q) /\ (p : Real) <= n}.ncard : Nat) : Real)
    - (Nat.primeCounting n : Real) / q.totient|

def worst (n q : Nat) := iSup (deviation n q)

theorem worst_nonneg (n q : Nat) : 0 <= worst n q :=
  le_ciSup_of_le (Set.finite_range (deviation n q)).bddAbove 1 (abs_nonneg _)

theorem progression_error (n : Nat) {q r : Nat} (cop : Nat.Coprime r q) :
    |((progression n q r).card : Real) - (Nat.primeCounting n : Real) / q.totient| <=
      worst n q := by
  have eq : {p : Nat | p.Prime /\ (p : ZMod q) = (r : ZMod q) /\ (p : Real) <= n} =
      (progression n q r : Set Nat) := by
    ext p
    simp only [Set.mem_ofPred_eq, progression, mem_coe, mem_filter, Nat.mem_primesLE,
      ZMod.natCast_eq_natCast_iff, Nat.cast_le]
    tauto
  have h := le_ciSup (Set.finite_range (deviation n q)).bddAbove (ZMod.unitOfCoprime r cop)
  unfold deviation at h
  rw [ZMod.coe_unitOfCoprime, eq, Set.ncard_coe_finset] at h
  exact h

def level (n : Nat) := Icc 1 (Nat.floor ((n : Real)^(48/100 : Real)))

theorem bv_bound : Exists fun B : Real => 0 < B /\
    forall n : Nat, 3 <= n -> (level n).sum (worst n) <= B*n/Real.log n^9 := by
  refine (Young.Analytic.bv (48/100) (by norm_num) ((9 : Nat) : Real)
    (by norm_num)).elim fun B h => Exists.intro B (And.intro h.1 ?_)
  intro n hn
  have bound := h.2 n (by exact_mod_cast hn)
  rw [Nat.floor_natCast, Real.rpow_natCast] at bound
  exact bound

/-- This is the prime counting normalization in the distribution theorem. -/
def mainTerm (X j : Nat) :=
  ((Nat.primeCounting (2*(2^j*X)) : Real) - Nat.primeCounting (2^j*X)) / 2^j

theorem divisor_error (X : Nat) {j d : Nat} (hj : 1 <= j) (hd : Odd d) :
    |(((sample X j).filter fun m => Dvd.dvd d m).card : Real) - mainTerm X j / d.totient| <=
      worst (2*(2^j*X)) (step j d) + worst (2^j*X) (step j d) := by
  let n := 2^j*X
  let q := step j d
  let r := residue j d
  have main : mainTerm X j / d.totient =
      (Nat.primeCounting (2*n) : Real) / q.totient - (Nat.primeCounting n : Real) / q.totient := by
    unfold mainTerm q n
    rw [phi j hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div,
      sub_div]
  let err := fun u => ((progression u q r).card : Real) - (Nat.primeCounting u : Real) / q.totient
  have h : |err (2*n) - err n| <= worst (2*n) q + worst n q :=
    (abs_sub _ _).trans (add_le_add (progression_error _ (reduced hj d))
      (progression_error _ (reduced hj d)))
  rw [sample_count X j hd, main, sub_sub_sub_comm]
  exact h

theorem total_error (X : Nat) {j : Nat} (hj : 1 <= j) :
    discrepancy X (sample X j) (mainTerm X j) <=
      (divisorRange X).sum (fun d => worst (2*(2^j*X)) (step j d)) +
      (divisorRange X).sum (fun d => worst (2^j*X) (step j d)) := by
  rw [discrepancy, <- sum_add_distrib]
  exact sum_le_sum fun _ hd => divisor_error X hj (mem_filter.mp hd).2.1

/-- The extra factor 2^(j+1) fits between the exponents 46/100 and 48/100. -/
theorem step_mem {X j n d : Nat} (xp : (0 : Real) < X) (xn : X <= n)
    (small : 2*(2 : Real)^j <= (X : Real)^(2/100 : Real))
    (hd : Membership.mem (divisorRange X) d) : Membership.mem (level n) (step j d) := by
  have bounds := mem_Icc.mp (mem_filter.mp hd).1
  have dp : 0 < d := bounds.1
  have cap := (Nat.le_floor_iff (by positivity : (0 : Real) <= (X : Real)^(46/100 : Real))).mp
    bounds.2
  refine mem_Icc.mpr (And.intro (show 0 < step j d by unfold step; positivity) (Nat.le_floor ?_))
  calc
    _ = 2*(2 : Real)^j*d := by rw [step_eq]; push_cast; ring
    _ <= (X : Real)^(2/100 : Real) * (X : Real)^(46/100 : Real) :=
      mul_le_mul small cap (by positivity) (by positivity)
    _ = (X : Real)^(48/100 : Real) := by rw [<- Real.rpow_add xp]; norm_num
    _ <= _ := Real.rpow_le_rpow xp.le (by exact_mod_cast xn) (by norm_num)

theorem endpoint_bound {B : Real} (bp : 0 < B)
    (bv : forall n : Nat, 3 <= n -> (level n).sum (worst n) <= B*n/Real.log n^9)
    {X j n : Nat} (x3 : 3 <= X) (xn : X <= n) (cap : (n : Real) <= 2*Real.log X^3*X)
    (small : 2*(2 : Real)^j <= (X : Real)^(2/100 : Real)) :
    (divisorRange X).sum (fun d => worst n (step j d)) <= 2*B*X/Real.log X^6 := by
  have x1 : (1 : Real) < X := by exact_mod_cast (show 1 < X by omega)
  have xp : (0 : Real) < X := by linarith
  have lp := Real.log_pos x1
  have ln := Real.log_le_log xp (Nat.cast_le.mpr xn)
  calc
    _ <= (level n).sum (worst n) := by
      refine sum_le_sum_of_injOn (step j) ?_ ?_ (fun _ _ => le_rfl)
        (fun q _ _ => worst_nonneg n q)
      . intro d _ e _ h
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(j+1)) h
      . intro q hq
        refine (mem_image.mp hq).elim fun d hd => ?_
        rw [<- hd.2]
        exact step_mem xp xn small hd.1
    _ <= B*n/Real.log n^9 := bv n (x3.trans xn)
    _ <= B*(2*Real.log X^3*X)/Real.log X^9 := by gcongr
    _ = 2*B*X/Real.log X^6 := by field_simp

/-- The theta estimate used in the proof of siegelWalfisz_li applies
    at arbitrary endpoints, as needed for blocks starting at any X. -/
theorem theta_bounds : Filter.Eventually (fun n : Nat =>
    (n : Real)/2 <= Chebyshev.theta (2*n : Nat) - Chebyshev.theta n /\
    Chebyshev.theta (2*n : Nat) - Chebyshev.theta n <= 2*(n : Real)) atTop := by
  refine (Young.Analytic.thetaPNT 1).elim fun E h => h.elim fun T ht => ?_
  have inf := tendsto_natCast_atTop_atTop (R := Real)
  filter_upwards [inf.eventually (eventually_ge_atTop T),
    (Real.tendsto_log_atTop.comp inf).eventually (eventually_ge_atTop (6*E))] with n nt lg
  change T <= (n : Real) at nt
  change 6*E <= Real.log n at lg
  have n2 := ht.2.1.trans nt
  have bound (x : Real) (nx : (n : Real) <= x) : |Chebyshev.theta x - x| <= x/6 := by
    have xp : 0 < x := by linarith
    have lx : 0 < Real.log x := Real.log_pos (by linarith)
    have le := lg.trans (Real.log_le_log (by linarith : (0 : Real) < n) nx)
    refine (ht.2.2 x (nt.trans nx)).trans ?_
    rw [pow_one]
    field_simp
    linarith
  have a := abs_le.mp (bound n le_rfl)
  have b := abs_le.mp (bound (2*n) (by linarith))
  push_cast
  constructor <;> linarith

theorem weighted_bounds {X n : Nat} (xp : (0 : Real) < X) (xn : X <= n)
    (cap : (2 : Real)*n <= (X : Real)^2) :
    let P := (Nat.primeCounting (2*n) : Real) - Nat.primeCounting n
    let T := Chebyshev.theta (2*n : Nat) - Chebyshev.theta n
    P * Real.log X <= T /\ T <= P * (2*Real.log X) := by
  let S := SDiff.sdiff (Nat.primesLE (2*n)) (Nat.primesLE n)
  have inc := Nat.primesLE_mono (show n <= 2*n by omega)
  have card : (S.card : Real) = (Nat.primeCounting (2*n) : Real) - Nat.primeCounting n := by
    rw [<- Nat.primesLE_card_eq_primeCounting, <- Nat.primesLE_card_eq_primeCounting]
    exact real_card_diff (fun _ hp => inc hp)
  have th : S.sum (fun p => Real.log p) =
      Chebyshev.theta (2*n : Nat) - Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_sdiff_eq_sub inc
  have logs (p : Nat) (hp : Membership.mem S p) :
      Real.log X <= Real.log p /\ Real.log p <= 2*Real.log X := by
    have h := mem_sdiff.mp hp
    have pp := Nat.mem_primesLE.mp h.1
    have np : n < p := lt_of_not_ge fun pn => h.2 (Nat.mem_primesLE.mpr (And.intro pn pp.2))
    have low : (X : Real) <= p := by exact_mod_cast xn.trans np.le
    have high : (p : Real) <= (X : Real)^2 :=
      le_trans (by exact_mod_cast pp.1 : (p : Real) <= 2*(n : Real)) cap
    refine And.intro (Real.log_le_log xp low) ?_
    have b := Real.log_le_log (xp.trans_le low) high
    rw [Real.log_pow, Nat.cast_ofNat] at b
    exact b
  have a := sum_le_sum (s := S) fun p hp => (logs p hp).1
  have b := sum_le_sum (s := S) fun p hp => (logs p hp).2
  rw [sum_const, nsmul_eq_mul, card, th] at a b
  exact And.intro a b

theorem main_bounds {X j : Nat} (x1 : (1 : Real) < X)
    (small : 2*(2 : Real)^j <= (X : Real)^(2/100 : Real))
    (est : forall n : Nat, X <= n ->
      (n : Real)/2 <= Chebyshev.theta (2*n : Nat) - Chebyshev.theta n /\
      Chebyshev.theta (2*n : Nat) - Chebyshev.theta n <= 2*(n : Real)) :
    1/4*X/Real.log X <= mainTerm X j /\ mainTerm X j <= 2*X/Real.log X := by
  let n := 2^j*X
  have xn : X <= n := Nat.le_mul_of_pos_left _ (by positivity)
  have xp : (0 : Real) < X := by linarith
  have lp := Real.log_pos x1
  have nr : (n : Real) = (2 : Real)^j*X := by simp [n]
  have cap : (2 : Real)*n <= (X : Real)^2 := by
    have a := Real.rpow_le_rpow_of_exponent_le x1.le (by norm_num : (2/100 : Real) <= 1)
    rw [Real.rpow_one] at a
    rw [nr, <- mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (small.trans a) xp.le
  have weights := weighted_bounds xp xn cap
  have lo := (est n xn).1.trans weights.2
  have hi := weights.1.trans (est n xn).2
  rw [nr] at lo hi
  unfold mainTerm
  constructor
  . field_simp
    linarith only [lo]
  . field_simp
    linarith only [hi]

end Distribution

open _root_.Young.PrimeOrders.Primes.Distribution in
theorem distribution : Distribution := by
  refine bv_bound.elim fun B hb => ?_
  have bp := hb.1
  refine Exists.intro (1/4) (Exists.intro (2+4*B) (And.intro (by norm_num)
    (And.intro (by positivity) ?_)))
  refine (eventually_atTop.mp theta_bounds).elim fun N hN => ?_
  have logs := (tendsto_natCast_atTop_atTop (R := Real)).eventually
    (PrimesReview.log_pow_le_rpow 3 2 (by norm_num : (0 : Real) < 2/100))
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop N, logs] with X x3 xN poly j hj h
  have x1 : (1 : Real) < X := by exact_mod_cast (show 1 < X by omega)
  have lp := Real.log_pos x1
  have small : 2*(2 : Real)^j <= (X : Real)^(2/100 : Real) :=
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : Real) <= 2)).trans poly
  have bounds := main_bounds x1 small (fun n hn => hN n (xN.trans hn))
  refine Exists.intro (mainTerm X j) (And.intro bounds.1 (And.intro (bounds.2.trans ?_) ?_))
  . gcongr
    linarith
  let n := 2^j*X
  have xn : X <= n := Nat.le_mul_of_pos_left _ (by positivity)
  have dbl : n <= 2*n := by omega
  have upper : ((2*n : Nat) : Real) <= 2*Real.log X^3*X := by
    unfold n
    push_cast
    rw [<- mul_assoc]
    gcongr
  have lower : (n : Real) <= 2*Real.log X^3*X := (Nat.cast_le.mpr dbl).trans upper
  calc
    _ <= _ := total_error X hj
    _ <= 2*B*X/Real.log X^6 + 2*B*X/Real.log X^6 :=
      add_le_add (endpoint_bound bp hb.2 x3 (xn.trans dbl) upper small)
        (endpoint_bound bp hb.2 x3 xn lower small)
    _ = 4*B*X/Real.log X^6 := by ring
    _ <= _ := by gcongr; linarith

end Young.PrimeOrders.Primes
