import PrimeOrders.Primes.BandsProduct

/- The finite bands and the level of the sieve in (11) of the
   primes paper. The formulas for spent and lossSum are
   the exact finite geometric sums through the first n bands. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes.Bands

variable {X : Nat} {T : Finset Nat}

def scale (i : Nat) : Real := (1/10) * (1/4 : Real)^i
def depth (i : Nat) : Nat := 2*(i+1)
def spent (n : Nat) : Real := 16/45 - (4/15*n + 16/45) * (1/4 : Real)^n
def lossSum (n : Nat) : Real := (1 - (1/4 : Real)^n)/3

theorem spent_succ (n : Nat) : spent (n+1) = spent n + scale n * depth n := by
  unfold spent scale depth
  rw [pow_succ]
  push_cast
  ring

theorem loss_succ (n : Nat) : lossSum (n+1) = lossSum n + (1/4 : Real)^(n+1) := by
  unfold lossSum
  rw [pow_succ]
  ring

theorem boundary_eq (X i : Nat) : boundary X i = (X : Real) ^ scale i := by
  unfold boundary scale
  rw [div_pow, one_pow]
  congr 1
  ring

theorem scale_le (i : Nat) : scale i <= 1/10 := by
  unfold scale
  induction i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, <- mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans ih

theorem large_prime (h : SieveSet X T) (p : Nat) (hp : Membership.mem T p) : 3 <= p := by
  have pr := (h p hp).1.two_le
  have dv := (h p hp).2.1
  omega

theorem good_weight (h : SieveSet X T) : unitWeights T weight := by
  intro p hp
  have lower : (3 : Real) <= p := by exact_mod_cast large_prime h p hp
  unfold weight
  have pos : 0 < (p : Real)-1 := by linarith
  exact And.intro (by positivity)
    ((one_div_le_one_div_of_le zero_lt_one (by linarith : (1 : Real) <= p-1)).trans
      (by norm_num))

private theorem band_size (i : Nat)
    {S : Finset Nat} (sub : S <= bandPrimes X i T) :
    (modulusOf S : Real) <= (X : Real) ^ (scale i * S.card) := by
  rw [modulusOf, Nat.cast_prod, Real.rpow_mul_natCast (by positivity), <- boundary_eq,
    <- prod_const]
  gcongr with p hp
  exact (mem_filter.mp (sub hp)).2.2

private theorem band_loss (i : Nat) {P : Finset Nat} (h : unitWeights P weight)
    (m : massT P <= 2/5) :
    -poly (powersetCard (depth i+1) P) weight <=
      (1/4 : Real)^(i+1) * poly (trunc P (depth i)) weight := by
  have even : Even (depth i) := even_two_mul _
  have hm : P.sum weight <= 1/2 := m.trans (by norm_num)
  have pos := sum_nonneg (s := P) (f := weight) fun p hp => (h p hp).1
  have low : (1/2 : Real) <= poly (trunc P (depth i)) weight :=
    le_trans (by linarith only [hm]) ((survive_lower h).trans (bonferroni h _ even).2)
  rw [poly_layer, pow_succ, even.neg_one_pow, one_mul, neg_one_mul, neg_neg]
  calc
    _ <= P.sum weight ^ (depth i+1) := layer_upper h _
    _ <= (1/2 : Real) ^ (depth i+1) := by gcongr
    _ = (1/4 : Real)^(i+1) * (1/2) := by
      rw [pow_succ _ (depth i), depth, pow_mul]
      norm_num
    _ <= _ := mul_le_mul_of_nonneg_left low (by positivity)

theorem one_band (hx : (1 : Real) <= X) (h : BandConditions X T) (i : Nat) :
    Bounds X (bandPrimes X i T) (scale i * depth i) ((1/4 : Real)^(i+1))
      (trunc (bandPrimes X i T) (depth i)) (powersetCard (depth i+1) (bandPrimes X i T)) := by
  have hw : unitWeights (bandPrimes X i T) weight :=
    fun p hp => good_weight h.1 p (mem_filter.mp hp).1
  refine {
    upper := ?_
    extra := ?_
    separate := trunc_disjoint _ _
    model := hw
    approx := fun _ hu => bonferroni hu _ (even_two_mul _)
    loss := band_loss i hw (h.2.2 i)
  }
  . intro S hS
    have small := mem_filter.mp hS
    have sub := mem_powerset.mp small.1
    refine And.intro sub ((band_size i sub).trans (Real.rpow_le_rpow_of_exponent_le hx ?_))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small.2) (by unfold scale; positivity)
  . intro S hS
    have card := mem_powersetCard.mp hS
    refine And.intro card.1 ((band_size i card.1).trans
      (Real.rpow_le_rpow_of_exponent_le hx ?_))
    rw [card.2, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add_right (scale_le i) _

def past (X i : Nat) (T : Finset Nat) : Finset Nat :=
  T.filter fun p => boundary X i < p

private theorem past_zero (h : SieveSet X T) : past X 0 T = {} := by
  apply eq_empty_of_forall_notMem
  intro p hp
  have m := mem_filter.mp hp
  exact m.2.not_ge (by simpa [boundary] using (h p m.1).2.2)

private theorem past_succ (hx : (1 : Real) <= X) (i : Nat) :
    past X (i+1) T = Max.max (past X i T) (bandPrimes X i T) := by
  have smaller : boundary X (i+1) <= boundary X i := by
    rw [boundary_eq, boundary_eq]
    apply Real.rpow_le_rpow_of_exponent_le hx
    unfold scale
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (by norm_num)) (by norm_num)
  ext p
  simp only [past, bandPrimes, mem_filter, mem_union]
  constructor
  . intro m
    rcases le_or_gt (p : Real) (boundary X i) with lo | hi
    . exact Or.inr (And.intro m.1 (And.intro m.2 lo))
    . exact Or.inl (And.intro m.1 hi)
  . rintro (m | m)
    . exact And.intro m.1 (smaller.trans_lt m.2)
    . exact And.intro m.1 m.2.1

private theorem past_disjoint (i : Nat) : Disjoint (past X i T) (bandPrimes X i T) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact (mem_filter.mp hp).2.not_ge (mem_filter.mp hq).2.2

theorem first_bands (hx : (1 : Real) <= X) (h : BandConditions X T) (n : Nat) :
    Exists fun U => Exists fun E => Bounds X (past X n T) (spent n) (lossSum n) U E := by
  induction n with
  | zero =>
    rw [past_zero h.1, show spent 0 = 0 by norm_num [spent],
      show lossSum 0 = 0 by norm_num [lossSum]]
    exact Exists.intro _ (Exists.intro _ empty_bounds)
  | succ n ih =>
    refine ih.elim fun U hu => hu.elim fun E he => ?_
    rw [past_succ hx, spent_succ, loss_succ]
    exact Exists.intro _ (Exists.intro _ (he.merge (one_band hx h n) (past_disjoint n)))

theorem all_bands (hx : (1 : Real) <= X) (h : BandConditions X T) :
    Exists fun n => Exists fun U => Exists fun E => Bounds X T (spent n) (lossSum n) U E := by
  have lim : Tendsto (boundary X) atTop (nhds 1) := by
    have small : Tendsto scale atTop (nhds 0) := by
      simpa only [mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : Real) <= 1/4) (by norm_num)).const_mul (1/10 : Real)
    have pos : (0 : Real) < X := by linarith
    simpa only [Real.rpow_zero, <- boundary_eq] using
      (tendsto_const_nhds.rpow small (Or.inl pos.ne'))
  refine (lim.eventually (gt_mem_nhds (by norm_num : (1 : Real) < 2))).exists.elim fun n hn => ?_
  have eq : past X n T = T := by
    apply filter_true_of_mem
    intro p hp
    exact lt_of_lt_of_le hn (by exact_mod_cast (h.1 p hp).1.two_le)
  refine Exists.intro n ?_
  simpa only [eq] using first_bands hx h n

theorem spent_le (n : Nat) : spent n + 1/10 <= 46/100 := by
  unfold spent
  have pos : 0 <= (4/15*(n : Real) + 16/45) * (1/4 : Real)^n := by positivity
  linarith

theorem loss_le (n : Nat) : lossSum n <= 1/3 := by
  unfold lossSum
  linarith [show 0 <= (1/4 : Real)^n by positivity]

end Young.PrimeOrders.Primes.Bands
