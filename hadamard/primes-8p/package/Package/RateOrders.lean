import Package.IntegerRate
import Package.Mass
import Package.PrimeRate
import Package.Gap
import Package.Transfers

open Filter Finset
open scoped Classical
noncomputable section

namespace Young.SignedOrders
open Eight.Rows.Signed PrimeOrders Primes8p

private theorem rateOdd_mono {F K : Nat -> Prop} (h : RateOdd F)
    (implies : forall m, Odd m -> F m -> K m) : RateOdd K := by
  refine h.elim fun C hc => Exists.intro C (And.intro hc.1 ?_)
  filter_upwards [hc.2] with x bound
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  have mem := mem_filter.mp hm
  exact mem_filter.mpr (And.intro mem.1 (And.intro mem.2.1
    (fun f => mem.2.2 (implies m mem.2.1 f))))

private theorem ratePrime_mono {F K : Nat -> Prop} (h : RatePrime F)
    (implies : forall P, P.Prime -> Odd P -> F P -> K P) : RatePrime K := by
  refine h.elim fun C hc => Exists.intro C (And.intro hc.1 ?_)
  filter_upwards [hc.2] with x bound
  apply le_trans _ bound
  apply Primes.count_mono
  intro P hp ho no yes
  exact no (implies P hp ho yes)

/-- Under (G) of Farrell 2612.11821, Section 1, the signed construction
gives the integer orders and the joint prime orders with quantitative
bounds for their exceptional sets. -/
theorem signedRateOrders (g : G) :
    RateOdd (fun m => Quaternary (4*m) /\ Tiled (4*m)) /\
    RatePrime (fun P => Exists fun j : Nat => Exists fun m : Nat =>
      1 <= j /\ Odd m /\ P = 2^j*m+1 /\ Quaternary (4*m) /\ Tiled (4*m) /\
      (2 <= j -> Quaternary (P-1) /\ Tiled (P-1) /\ H (8*P)) /\ Table P j) := by
  refine (eventually_atTop.mp of_hit).elim fun b sizes => ?_
  have mass := rateMass g b
  constructor
  . apply rateOdd_mono (integerRate g b mass)
    intro m odd hit
    have q := sizes b le_rfl m odd hit
    exact And.intro q (tiledOfQuaternary q)
  . apply ratePrime_mono (primeRate g b mass)
    intro P hp ho hit
    refine hit.elim fun j hj => hj.elim fun m hm => ?_
    have q := sizes b le_rfl m hm.2.1 hm.2.2.2
    have factor : P-1 = 2^j*m := by simp [hm.2.2.1]
    have table := tableOfOddPart hp ho hm.1 factor q
    exact Exists.intro j (Exists.intro m (And.intro hm.1 (And.intro hm.2.1
      (And.intro hm.2.2.1 (And.intro q (And.intro (tiledOfQuaternary q)
        (And.intro table.2.2.1 table)))))))

end Young.SignedOrders
