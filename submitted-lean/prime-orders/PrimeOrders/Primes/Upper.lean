import PrimeOrders.Primes.Counting
import WithBV.ArithSieve
import Young.SieveLog

/- Uniformity for growing valuations, Section 10 of the primes paper.
   Use the arithmetic large sieve of Farrell 2612.09452v1,
   Theorem 2.5. With n = floor(X^(1/10)), the elementary factorial
   estimate for the logarithmic prime sum suffices at level n^5. -/

open Filter Finset Real
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
namespace Upper

open Young.Sieve

/-- The class in which p divides 2^j*m+1 for an odd prime p. -/
def rootClass (j p : Nat) : Nat := (-Inv.inv (2^j : ZMod p)).val

def excluded (j : Nat) (T : Finset Nat) (p : Nat) : Finset Nat :=
  if Membership.mem T p then {rootClass j p, 0} else {rootClass j p}

theorem slope_ne (j : Nat) {p : Nat} (hp : p.Prime) (h5 : 5 <= p) :
    Ne (2^j : ZMod p) 0 := by
  have : Fact p.Prime := Fact.mk hp
  apply pow_ne_zero
  intro h
  have h2 : Dvd.dvd p 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

theorem excluded_card (j : Nat) (T : Finset Nat) {p : Nat} (hp : p.Prime)
    (h5 : 5 <= p) :
    (excluded j T p).card = if Membership.mem T p then 2 else 1 := by
  have : Fact p.Prime := Fact.mk hp
  have nz : Ne (rootClass j p) 0 := by
    apply (ZMod.val_ne_zero _).mpr
    exact neg_ne_zero.mpr (inv_ne_zero (slope_ne j hp h5))
  unfold excluded
  split
  . exact card_pair nz
  . exact card_singleton _

theorem excluded_lt (j : Nat) (T : Finset Nat) {p : Nat} (hp : p.Prime) :
    forall e : Nat, Membership.mem (excluded j T p) e -> e < p := by
  have : Fact p.Prime := Fact.mk hp
  have lt : rootClass j p < p := ZMod.val_lt _
  intro e he
  unfold excluded at he
  split at he
  . rcases mem_insert.mp he with eq | eq
    . rw [eq]
      exact lt
    . rw [mem_singleton.mp eq]
      exact hp.pos
  . rwa [mem_singleton.mp he]

theorem misses_root {j p m : Nat} (hp : p.Prime) (h5 : 5 <= p)
    (hm : (2^j*m+1).Prime) (hpm : p <= m) : Ne (m % p) (rootClass j p) := by
  have : Fact p.Prime := Fact.mk hp
  intro eq
  have e : (m : ZMod p) = -Inv.inv (2^j : ZMod p) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    exact eq
  have dvd : Dvd.dvd p (2^j*m+1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [e]
    have nz := slope_ne j hp h5
    field_simp
    ring
  have := (Nat.prime_dvd_prime_iff_eq hp hm).mp dvd
  have := Nat.le_mul_of_pos_left m (by positivity : 0 < 2^j)
  omega

theorem misses_excluded {X j m p : Nat} {T : Finset Nat}
    (hm : Membership.mem (avoids (sample X j) T) m)
    (hp : p.Prime) (h5 : 5 <= p) (px : p <= X) :
    Not (Membership.mem (excluded j T p) (m % p)) := by
  have avoid := mem_filter.mp hm
  have sm := mem_filter.mp avoid.1
  have miss := misses_root hp h5 sm.2.2 (px.trans (mem_Ico.mp sm.1).1)
  intro he
  unfold excluded at he
  split at he
  next pt =>
    rcases mem_insert.mp he with eq | eq
    . exact miss eq
    . exact avoid.2 p pt (Nat.dvd_of_mod_eq_zero (mem_singleton.mp eq))
  next => exact miss (mem_singleton.mp he)

def weight (j : Nat) (T : Finset Nat) (p : Nat) : Real :=
  ((excluded j T p).card : Real) / ((p : Real) - (excluded j T p).card)

def full (n j : Nat) (T : Finset Nat) : Real :=
  (sievePrimes n).prod (fun p => 1 + weight j T p)

def truncated (n j : Nat) (T : Finset Nat) : Real :=
  ((sievePrimes n).powerset.filter fun S => S.prod id <= n^5).sum
    (fun S => S.prod (weight j T))

theorem card_le_two (j : Nat) (T : Finset Nat) {n p : Nat}
    (hp : Membership.mem (sievePrimes n) p) : (excluded j T p).card <= 2 := by
  have mem := mem_filter.mp hp
  rw [excluded_card j T (Nat.mem_primesLE.mp mem.1).2 mem.2]
  split <;> decide

theorem card_lt (j : Nat) (T : Finset Nat) {n p : Nat}
    (hp : Membership.mem (sievePrimes n) p) : (excluded j T p).card < p := by
  have := card_le_two j T hp
  have := (mem_filter.mp hp).2
  omega

/-- The integer remainders have distinct natural representatives in
the complement of the excluded classes. -/
theorem residue_bound (X j : Nat) (T : Finset Nat) {p : Nat} (hp : p.Prime)
    (E : Finset Nat) (he : forall e : Nat, Membership.mem E e -> e < p)
    (miss : forall m : Nat, Membership.mem (avoids (sample X j) T) m ->
      Not (Membership.mem E (m % p))) :
    (((avoids (sample X j) T).image (fun m : Nat => (m : Int))).image
      (fun m => m % (p : Int))).card <= p - E.card := by
  have num : (SDiff.sdiff (range p) E).card = p - E.card := by
    rw [card_sdiff_of_subset (fun e h => mem_range.mpr (he e h)), card_range]
  rw [<- num]
  apply card_le_card_of_injOn Int.toNat
  . intro r hr
    refine (mem_image.mp hr).elim fun a ha => ?_
    refine (mem_image.mp ha.1).elim fun m hm => ?_
    rw [<- ha.2, <- hm.2, <- Int.natCast_emod, Int.toNat_natCast]
    exact mem_sdiff.mpr (And.intro (mem_range.mpr (Nat.mod_lt m hp.pos)) (miss m hm.1))
  . intro r hr s hs eq
    refine (mem_image.mp hr).elim fun a ha => ?_
    refine (mem_image.mp hs).elim fun b hb => ?_
    have pos : (0 : Int) < p := by exact_mod_cast hp.pos
    have ar : 0 <= r := (Int.emod_nonneg a pos.ne').trans ha.2.le
    have bs : 0 <= s := (Int.emod_nonneg b pos.ne').trans hb.2.le
    omega

def count (n j : Nat) (T : Finset Nat) (p : Nat) :=
  if Membership.mem (sievePrimes n) p then (excluded j T p).card else 0

theorem count_lt (n j : Nat) (T : Finset Nat) {p : Nat} (hp : p.Prime) :
    count n j T p < p := by
  unfold count
  split
  next h => exact card_lt j T h
  next => exact hp.pos

/-- Map a subset of primes to its product. Taking prime factors recovers
the subset and shows that the product is squarefree. -/
theorem truncated_le (n j : Nat) (T : Finset Nat) :
    truncated n j T <= ((Icc 1 (n^5)).filter Squarefree).sum (Sieve2.hfac (count n j T)) := by
  let D := (sievePrimes n).powerset.filter fun S => S.prod id <= n^5
  have fac (S : Finset Nat) (h : Membership.mem D S) : (S.prod id).primeFactors = S :=
    Nat.primeFactors_prod fun _ hp =>
      (Nat.mem_primesLE.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp h).1 hp)).1).2
  refine sum_le_sum_of_injOn (fun S : Finset Nat => S.prod id) ?_ ?_ ?_ ?_
  . intro S hS U hU eq
    exact (fac S hS).symm.trans ((congrArg Nat.primeFactors eq).trans (fac U hU))
  . apply image_subset_iff.mpr
    intro S hS
    have sq := Nat.squarefree_prod_primeFactors (S.prod id)
    rw [fac S hS] at sq
    exact mem_filter.mpr (And.intro (mem_Icc.mpr
      (And.intro (Nat.one_le_iff_ne_zero.mpr sq.ne_zero) (mem_filter.mp hS).2)) sq)
  . intro S hS
    apply le_of_eq
    rw [Sieve2.hfac, fac S hS]
    refine prod_congr rfl fun p hp => ?_
    rw [count, ite_eq_left (mem_powerset.mp (mem_filter.mp hS).1 hp)]
    rfl
  . intro q _ _
    exact prod_nonneg fun _ hp => weight_nonneg
      (count_lt n j T (Nat.prime_of_mem_primeFactors hp))

/-- Apply the arithmetic large sieve on the interval (X-1, 2X-1]. -/
theorem apply_sieve (X n j : Nat) (T : Finset Nat) (hn : 5 <= n) (nx : n <= X) :
    ((avoids (sample X j) T).card : Real) * truncated n j T <=
      36 * ((X : Real) + ((n^5 : Nat) : Real)^2) := by
  let A := (avoids (sample X j) T).image (fun m : Nat => (m : Int))
  have span : forall m : Int, Membership.mem A m ->
      (X : Int) - 1 < m /\ m <= (X : Int) - 1 + X := by
    intro m hm
    refine (mem_image.mp hm).elim fun a ha => ?_
    have := mem_Ico.mp (mem_filter.mp (mem_filter.mp ha.1).1).1
    omega
  have h := Sieve2.arith_large_sieve A ((X : Int) - 1) (N := X) (Q := n^5)
    span (by positivity) (by omega) (count n j T)
  have eq : A.card = (avoids (sample X j) T).card :=
    card_image_of_injective _ Nat.cast_injective
  rw [eq] at h
  refine (mul_le_mul_of_nonneg_left (truncated_le n j T) (Nat.cast_nonneg _)).trans (h ?_)
  intro p pr _
  refine And.intro (count_lt n j T pr) ?_
  unfold count
  split
  next hp =>
    have mem := mem_filter.mp hp
    exact residue_bound X j T pr (excluded j T p) (excluded_lt j T pr)
      (fun _ hm => misses_excluded hm pr mem.2 ((Nat.mem_primesLE.mp mem.1).1.trans nx))
  next => exact residue_bound X j T pr {} (by simp) (by simp)

/-- The mean of log d is at most 4 log n since the weight of the
subsets containing p is at most 2/p of the total weight. -/
theorem mean_bound (n j : Nat) (T : Finset Nat) (hn : 5 <= n) :
    (sievePrimes n).sum (fun p => log p * (weight j T p / (1 + weight j T p))) <=
      4 * log n := by
  have sum : (sievePrimes n).sum (fun p => log p / p) <= 2 * log n := by
    refine le_trans ?_ (sum_log_div_primesLE_le n (by omega))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => div_nonneg (log_natCast_nonneg p) (by positivity))
  calc
    _ <= (sievePrimes n).sum (fun p => 2 * (log p / p)) := by
      refine sum_le_sum fun p hp => ?_
      unfold weight
      rw [weight_div_one_add (card_lt j T hp)]
      have le : ((excluded j T p).card : Real) <= 2 := by
        exact_mod_cast card_le_two j T hp
      calc
        _ <= log p * (2 / p) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right le (by positivity)) (log_natCast_nonneg p)
        _ = _ := by ring
    _ <= _ := by
      rw [<- mul_sum]
      linarith

/-- Markov's inequality at log(n^5) retains at least a fifth of the
full product. The factorial estimate allows this choice with n^10 <= X. -/
theorem truncate (n j : Nat) (T : Finset Nat) (hn : 5 <= n) :
    full n j T <= 5 * truncated n j T := by
  let P := sievePrimes n
  let w := weight j T
  let W := fun S : Finset Nat => S.prod w
  let L := fun S : Finset Nat => S.sum (fun p => log p)
  have hl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hw : forall p : Nat, Membership.mem P p -> 0 <= w p :=
    fun _ hp => weight_nonneg (card_lt j T hp)
  have hW : forall S : Finset Nat, Membership.mem P.powerset S -> 0 <= W S :=
    fun _ hS => prod_nonneg fun p hp => hw p (mem_powerset.mp hS hp)
  have tot : P.powerset.sum W = full n j T := sum_powerset_prod P w
  have hfull : 0 <= full n j T := by
    rw [<- tot]
    exact sum_nonneg hW
  have moment : P.powerset.sum (fun S => W S * L S) <= full n j T * (4 * log n) := by
    refine (sum_powerset_prod_mul_sum P w (fun p => log p) hw).trans_le ?_
    exact mul_le_mul_of_nonneg_left (mean_bound n j T hn) hfull
  let fits := fun S : Finset Nat => S.prod id <= n^5
  have tail : (P.powerset.filter (fun S => Not (fits S))).sum W * (5 * log n) <=
      full n j T * (4 * log n) := by
    rw [sum_mul]
    refine le_trans ?_ moment
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun S => Not (fits S)) P.powerset) fun S hS _ =>
        mul_nonneg (hW S hS) (show 0 <= L S from
          sum_nonneg fun p _ => log_natCast_nonneg p))
    apply sum_le_sum
    intro S hS
    have mem := mem_filter.mp hS
    apply mul_le_mul_of_nonneg_left _ (hW S mem.1)
    have gt : n^5 < S.prod id := lt_of_not_ge mem.2
    have le : (n : Real)^5 <= S.prod (fun p => (p : Real)) := by
      rw [<- Nat.cast_prod]
      exact_mod_cast gt.le
    have lg := log_le_log (by positivity) le
    rw [log_pow, log_prod] at lg
    . norm_num at lg
      exact lg
    . intro p hp
      exact_mod_cast (Nat.mem_primesLE.mp
        (mem_filter.mp (mem_powerset.mp mem.1 hp)).1).2.ne_zero
  have split := sum_filter_add_sum_filter_not P.powerset fits W
  rw [tot] at split
  change truncated n j T + _ = _ at split
  apply le_of_mul_le_mul_right _ hl
  linarith only [tail, congrArg (fun z => z * (5 * log n)) split]

/-- At p in T the second residue contributes a factor 1 - 1/(p-1)
to the reciprocal of the full product. -/
theorem local_factor (j : Nat) (T : Finset Nat) {p : Nat} (pr : p.Prime)
    (h5 : 5 <= p) :
    (p : Real) / ((p : Real) - 1) <= (1 + weight j T p) *
      (if Membership.mem T p then exp (-(1 / ((p : Real) - 1))) else 1) := by
  have hp : (5 : Real) <= p := by exact_mod_cast h5
  have h1 : 0 < (p : Real) - 1 := by linarith
  have h2 : 0 < (p : Real) - 2 := by linarith
  rw [weight, excluded_card j T pr h5]
  split
  . push_cast
    calc
      _ = (1 + 2 / ((p : Real) - 2)) * (1 - 1 / ((p : Real) - 1)) := by
        field_simp
        ring
      _ <= _ := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) (by positivity)
  . push_cast
    apply le_of_eq
    field_simp
    ring

theorem full_bound (n j : Nat) (T : Finset Nat) (hn : 5 <= n)
    (sub : forall p : Nat, Membership.mem T p -> Membership.mem (sievePrimes n) p) :
    log n / 3 <= full n j T * exp (-massT T) := by
  let f := fun p : Nat => exp (-(1 / ((p : Real) - 1)))
  have prod : (sievePrimes n).prod (fun p => if Membership.mem T p then f p else 1) =
      exp (-massT T) := by
    rw [prod_ite_mem, inter_eq_right.mpr (fun p hp => sub p hp), massT, <- sum_neg_distrib,
      exp_sum]
  refine (log_div_three_le_prod_primes n hn).trans ?_
  rw [full, <- prod, <- prod_mul_distrib]
  unfold sievePrimes
  gcongr 1 with p hp
  . intro p hp
    have h : (5 : Real) <= p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by positivity) (by linarith)
  . have m := mem_filter.mp hp
    exact local_factor j T (Nat.mem_primesLE.mp m.1).2 m.2

/-- The sieve costs 72 X in the numerator, truncation costs a factor
of 5, and omitting 2 and 3 from the ordinary Euler product costs 3. -/
theorem block_bound (X n j : Nat) (T : Finset Nat) (hn : 5 <= n)
    (size : n^10 <= X)
    (sub : forall p : Nat, Membership.mem T p -> Membership.mem (sievePrimes n) p) :
    ((avoids (sample X j) T).card : Real) * log n <=
      1080 * X * exp (-massT T) := by
  let A : Real := (avoids (sample X j) T).card
  have a0 : 0 <= A := Nat.cast_nonneg _
  have sieve : A * truncated n j T <= 72 * X := by
    have s := apply_sieve X n j T hn ((Nat.le_self_pow (by decide) n).trans size)
    have q : ((n : Real)^5)^2 <= X := by
      rw [<- pow_mul]
      exact_mod_cast size
    push_cast at s
    linarith only [s, q]
  have low := full_bound n j T hn sub
  have cut := truncate n j T hn
  calc
    A * log n <= A * (3 * (full n j T * exp (-massT T))) :=
      mul_le_mul_of_nonneg_left (by linarith only [low]) a0
    _ = full n j T * (3 * A * exp (-massT T)) := by ring
    _ <= 5 * truncated n j T * (3 * A * exp (-massT T)) :=
      mul_le_mul_of_nonneg_right cut (by positivity)
    _ = A * truncated n j T * (15 * exp (-massT T)) := by ring
    _ <= 72 * X * (15 * exp (-massT T)) :=
      mul_le_mul_of_nonneg_right sieve (by positivity)
    _ = _ := by ring

def limit (X : Nat) : Nat := Nat.floor ((X : Real)^(1/10 : Real))

theorem contains {X : Nat} {T : Finset Nat} (hT : SieveSet X T) :
    forall p : Nat, Membership.mem T p -> Membership.mem (sievePrimes (limit X)) p := by
  intro p hp
  have r := hT p hp
  apply mem_filter.mpr
  refine And.intro (Nat.mem_primesLE.mpr (And.intro (Nat.le_floor r.2.2) r.1)) ?_
  have := r.1.two_le
  have d := Nat.le_of_dvd (by omega : 0 < p-1) r.2.1
  omega

theorem limit_pow (X : Nat) : (limit X)^10 <= X := by
  have floor : (limit X : Real) <= (X : Real)^(1/10 : Real) := Nat.floor_le (by positivity)
  have bound : (limit X : Real)^10 <= ((X : Real)^(1/10 : Real))^10 := by gcongr
  rw [<- rpow_mul_natCast (by positivity)] at bound
  norm_num at bound
  exact_mod_cast bound

theorem limit_log (X : Nat) (hx : 1 < X) (hn : 5 <= limit X) :
    log X <= 20 * log (limit X) := by
  have xp : (0 : Real) < X := by positivity
  have big : (5 : Real) <= limit X := by exact_mod_cast hn
  have le : (X : Real)^(1/10 : Real) <= (limit X : Real)^2 := by
    have lt : (X : Real)^(1/10 : Real) < (limit X : Real) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have lg := log_le_log (by positivity) le
  rw [log_rpow xp, log_pow] at lg
  norm_num at lg
  linarith

end Upper

open Upper in
/-- The ordinary prime exclusions cost a logarithm. Every prime in T
also excludes zero, uniformly in the power of two in the sample. -/
theorem upper_sieve : UpperSieve := by
  refine Exists.intro 21600 (And.intro (by norm_num) ?_)
  have tend := (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1/10)).comp
    (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [eventually_gt_atTop 1, tend.eventually_ge_atTop 5] with X hx big j _ T hT
  have hn : 5 <= limit X := Nat.le_floor (by exact_mod_cast
    (show (5 : Real) <= (X : Real)^(1/10 : Real) from big))
  have lx : 0 < log X := log_pos (by exact_mod_cast hx)
  apply le_of_mul_le_mul_right _ lx
  calc
    _ <= ((avoids (sample X j) T).card : Real) * (20 * log (limit X)) :=
      mul_le_mul_of_nonneg_left (limit_log X hx hn) (by positivity)
    _ = 20 * (((avoids (sample X j) T).card : Real) * log (limit X)) := by ring
    _ <= 20 * (1080 * X * exp (-massT T)) :=
      mul_le_mul_of_nonneg_left (block_bound X _ j T hn (limit_pow X) (contains hT))
        (by norm_num)
    _ = _ := by
      field_simp
      ring

end Young.PrimeOrders.Primes
