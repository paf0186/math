import Primes8p.Analysis
import Primes8p.Assembly
import Primes8p.Lift

open Filter Finset
open scoped Classical
noncomputable section
namespace Young.Primes8p

def misses (P : Nat -> Prop) (x : Nat) :=
  (Icc 1 x).filter fun m => m % 8 = 7 /\ Not (P m)

def primeMisses (P : Nat -> Prop) (x : Nat) :=
  (Icc 1 x).filter fun p => Nat.Prime p /\ p % 32 = 29 /\ Not (P p)

private theorem primeMiss {P : Nat -> Prop} {p x : Nat}
    (h : Membership.mem (primeMisses P x) p) :
    Membership.mem (Icc 1 x) p /\ p.Prime /\ p % 32 = 29 /\ Not (P p) :=
  mem_filter.mp h

def Density (P Q : Nat -> Prop) : Prop :=
  forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
    ((misses P x).card : Real) <= eps*x /\
    ((primeMisses Q x).card : Real) <= eps*(x / Real.log x)) atTop

/-- The remaining counting argument, through the arithmetic certificates.
    No matrix existence assertion is included in the two counts. -/
def Counting : Prop :=
  PrefixSI -> forall start C : Nat,
    Density (Cert start C) (fun p => Cert start C ((p-1)/4))

theorem primeOfTiling {p : Nat} (hp : p.Prime) (r : p % 32 = 29)
    (h : Tiled (4*((p-1)/4))) : Tiled (p-1) /\ H (8*p) := by
  rw [show 4*((p-1)/4) = p-1 by omega] at h
  exact And.intro h (lift hp (hp.odd_of_ne_two (by omega)) h)

/-- Theorem 1 with the interval bound, counting step and published
    two-square width lemma explicitly supplied. -/
theorem orders (si : AllSI) (count : Counting) (width : ShortWidth) :
    Density (fun m => Tiled (4*m)) (fun p => Tiled (p-1) /\ H (8*p)) := by
  refine (ofWidth width).elim fun start h => h.elim fun C tile => ?_
  intro eps pos
  filter_upwards [count (prefixes si) start C eps pos] with x bounds
  constructor
  . refine le_trans ?_ bounds.1
    apply Nat.cast_le.mpr
    apply card_le_card
    intro m hm
    have w := mem_filter.mp hm
    exact mem_filter.mpr (And.intro w.1 (And.intro w.2.1
      (fun cert => w.2.2 (tile m cert))))
  . refine le_trans ?_ bounds.2
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    have w := primeMiss hp
    exact mem_filter.mpr (And.intro w.1 (And.intro w.2.1 (And.intro w.2.2.1
      (fun cert => w.2.2.2 (primeOfTiling w.2.1 w.2.2.1 (tile _ cert))))))

end Young.Primes8p
