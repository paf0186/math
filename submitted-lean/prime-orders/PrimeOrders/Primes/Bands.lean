import PrimeOrders.Primes.BandsModel

/- The two expansions in (11) of the primes paper.
   Evaluating a monomial at divisibility indicators counts multiples
   of a squarefree divisor. Its model value is the reciprocal totient.
   In either expansion each divisor occurs at most once. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
namespace Bands

variable {X : Nat} {S T : Finset Nat} {U E : Family} {n : Nat}

def hit (m p : Nat) : Real := if Dvd.dvd p m then 1 else 0

theorem hit_unit (T : Finset Nat) (m : Nat) : unitWeights T (hit m) := by
  intro p _
  unfold hit
  split <;> norm_num

theorem sum_survive (A T : Finset Nat) :
    A.sum (fun m => survive T (hit m)) = ((avoids A T).card : Real) := by
  have eq (m p : Nat) : 1 - hit m p = if Not (Dvd.dvd p m) then 1 else 0 := by
    by_cases dv : Dvd.dvd p m <;> simp [hit, dv]
  simp only [survive, eq, prod_boole, sum_boole, avoids]

private theorem dvd_iff (pr : forall p, Membership.mem S p -> p.Prime) (m : Nat) :
    (forall p, Membership.mem S p -> Dvd.dvd p m) <-> Dvd.dvd (modulusOf S) m := by
  constructor
  . exact prod_primes_dvd m (fun p hp => (pr p hp).prime)
  . intro h p hp
    exact dvd_trans (dvd_prod_of_mem (fun q => q) hp) h

theorem sum_hit (A : Finset Nat) (pr : forall p, Membership.mem S p -> p.Prime) :
    A.sum (fun m => S.prod (hit m)) =
      ((A.filter fun m => Dvd.dvd (modulusOf S) m).card : Real) := by
  unfold hit
  simp only [prod_boole, dvd_iff pr, sum_boole]

theorem model_monomial (pr : forall p, Membership.mem S p -> p.Prime) :
    S.prod weight = 1 / ((modulusOf S).totient : Real) := by
  have pos : 0 < modulusOf S := prod_pos fun p hp => (pr p hp).pos
  have fac : (modulusOf S).primeFactors = S := Nat.primeFactors_prod pr
  have eq : (modulusOf S).totient = S.prod (fun p => p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, fac, show S.prod (fun p => p) = modulusOf S
      from rfl, Nat.div_self pos, one_mul]
  rw [eq, Nat.cast_prod]
  unfold weight
  rw [prod_div_distrib, prod_const_one]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (pr p hp).one_le, Nat.cast_one]

theorem in_range (h : SieveSet X T) (s : S <= T)
    (size : (modulusOf S : Real) <= (X : Real)^(46/100 : Real)) :
    Membership.mem (divisorRange X) (modulusOf S) := by
  have pr : forall p, Membership.mem S p -> p.Prime := fun p hp => (h p (s hp)).1
  have pos : 0 < modulusOf S := prod_pos fun p hp => (pr p hp).pos
  have fac : (modulusOf S).primeFactors = S := Nat.primeFactors_prod pr
  have sq := Nat.squarefree_prod_primeFactors (modulusOf S)
  rw [fac] at sq
  refine mem_filter.mpr (And.intro (mem_Icc.mpr (And.intro pos (Nat.le_floor size)))
    (And.intro ?_ sq))
  apply prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
  intro p hp
  exact (pr p hp).odd_of_ne_two (by have := large_prime h p (s hp); omega)

/-- Both the upper and lower families are compared with the same
    discrepancy. Injectivity is needed before taking absolute values. -/
theorem compare (h : SieveSet X T) (u : fits X T (46/100) U)
    (A : Finset Nat) (t : Real) :
    |A.sum (fun m => poly U (hit m)) - t * poly U weight| <= discrepancy X A t := by
  let err := fun d : Nat => |((A.filter fun m => Dvd.dvd d m).card : Real) - t / d.totient|
  have pr (S : Finset Nat) (hs : Membership.mem U S) (p : Nat) (hp : Membership.mem S p) :
      p.Prime := (h p ((u S hs).1 hp)).1
  have sub : U.image modulusOf <= divisorRange X := by
    intro d hd
    refine (mem_image.mp hd).elim fun S hs => ?_
    rw [<- hs.2]
    exact in_range h (u S hs.1).1 (u S hs.1).2
  have fac (S : Finset Nat) (hs : Membership.mem U S) :
      (modulusOf S).primeFactors = S := Nat.primeFactors_prod (pr S hs)
  have inj : Set.InjOn modulusOf (U : Set (Finset Nat)) := by
    intro S hs R hr eq
    exact (fac S hs).symm.trans ((congrArg Nat.primeFactors eq).trans (fac R hr))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := err) sub (fun _ _ _ => abs_nonneg _))
  unfold poly
  rw [sum_image inj, sum_comm, mul_sum, <- sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro S hs
  simp only [prod_neg, <- mul_sum, sum_hit A (pr S hs), model_monomial (pr S hs)]
  rw [mul_left_comm t, <- mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    mul_one_div]

theorem estimates (hx : (1 : Real) <= X) (h : SieveSet X T)
    (b : Bounds X T (spent n) (lossSum n) U E)
    (A : Finset Nat) (t : Real) (ht : 0 <= t) :
    (Real.exp (-1)/2)*t*Real.exp (-massT T) - discrepancy X A t <= ((avoids A T).card : Real) /\
    ((avoids A T).card : Real) <= 2*t*Real.exp (-massT T) + discrepancy X A t := by
  have up : fits X T (46/100) U := by
    intro S hs
    have u := b.upper S hs
    exact And.intro u.1 (u.2.trans (Real.rpow_le_rpow_of_exponent_le hx
      (by linarith [spent_le n])))
  have low : fits X T (46/100) (Max.max U E) := by
    intro S hs
    rcases mem_union.mp hs with hu | he
    . exact up S hu
    have e := b.extra S he
    exact And.intro e.1 (e.2.trans (Real.rpow_le_rpow_of_exponent_le hx (spent_le n)))
  have m := model_bounds h b
  rw [<- sum_survive]
  constructor
  . have lower := (abs_le.mp (compare h low A t)).1
    refine le_trans ?_ (sum_le_sum (s := A) (f := fun r => poly (Max.max U E) (hit r)) ?_)
    . linarith only [lower, mul_le_mul_of_nonneg_left m.1 ht]
    . intro r _
      rw [poly_union b.separate]
      exact (b.approx _ (hit_unit T r)).1
  . have upper := (abs_le.mp (compare h up A t)).2
    refine le_trans (sum_le_sum (s := A) (g := fun r => poly U (hit r)) ?_) ?_
    . exact fun r _ => (b.approx _ (hit_unit T r)).2
    . linarith only [upper, mul_le_mul_of_nonneg_left m.2 ht]

end Bands

/-- The band sieve of the primes paper, equations (10) and
    (11), with an explicit remainder for an arbitrary finite sample. -/
theorem band_sieve : BandSieve := by
  refine Exists.intro (Real.exp (-1)/2) (Exists.intro 2
    (And.intro (by positivity) (And.intro (by norm_num) ?_)))
  filter_upwards [eventually_ge_atTop 1] with X hx T h A t ht
  have one : (1 : Real) <= X := by exact_mod_cast hx
  refine (Bands.all_bands one h).elim fun n hn => hn.elim fun U hu => hu.elim fun E he => ?_
  exact Bands.estimates one h.1 he A t ht

end Young.PrimeOrders.Primes
