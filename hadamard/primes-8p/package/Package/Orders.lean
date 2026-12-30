import Package.Count
import Package.Gap
import Package.Transfers
import Primes8p.Lift
import Young.Dyadic

open Filter Finset
open scoped Classical

namespace Young.SignedOrders
open Eight.Rows.Signed PrimeOrders Primes8p

private theorem almostOdd_mono {F K : Nat -> Prop} (h : AlmostOdd F)
    (implies : forall m, Odd m -> F m -> K m) : AlmostOdd K := by
  intro eps he
  filter_upwards [h eps he] with x bound
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  have mem := mem_filter.mp hm
  exact mem_filter.mpr (And.intro mem.1 (And.intro mem.2.1
    (fun f => mem.2.2 (implies m mem.2.1 f))))

private theorem almostPrime_mono {F K : Nat -> Prop} (h : AlmostPrime F)
    (implies : forall P, P.Prime -> Odd P -> F P -> K P) : AlmostPrime K := by
  intro eps he
  filter_upwards [h eps he] with x bound
  apply le_trans _ bound
  apply Primes.count_mono
  intro P hp ho no yes
  exact no (implies P hp ho yes)

private theorem predecessor_from_signed {P j m : Nat} (hp : P.Prime) (ho : Odd P)
    (factor : P = 2^j*m+1) (q : Quaternary (4*m)) (hj : 2 <= j) :
    Quaternary (P-1) /\ Tiled (P-1) /\ H (8*P) := by
  have exponent : j-2+2 = j := Nat.sub_add_cancel hj
  have order : 2^(j-2)*(4*m) = P-1 := by
    calc
      _ = 2^(j-2+2)*m := by rw [pow_add]; ring
      _ = P-1 := by rw [exponent, factor]; omega
  have predecessor : Quaternary (P-1) := by
    rw [<- order]
    exact quaternaryMul (quaternaryOfReal (sylvester (j-2))) q
  have tiled := tiledOfQuaternary predecessor
  exact And.intro predecessor (And.intro tiled (Primes8p.lift hp ho tiled))

/-- Under (G) of Farrell 2612.11821, Section 1, the signed construction
gives quaternary and tiled orders for almost every odd integer and at
the odd part of P-1 for almost every odd prime P. For j at least two,
Walsh multiplication and the prime case of Kline, Zenodo 24597897 v0.1.0,
Theorem 1, give the tiled predecessor and the real order 8*P. -/
theorem signedPredecessorOrders (g : G) :
    AlmostOdd (fun m => Quaternary (4*m) /\ Tiled (4*m)) /\
    AlmostPrime (fun P => Exists fun j : Nat => Exists fun m : Nat =>
      1 <= j /\ Odd m /\ P = 2^j*m+1 /\ Quaternary (4*m) /\ Tiled (4*m) /\
      (2 <= j -> Quaternary (P-1) /\ Tiled (P-1) /\ H (8*P))) := by
  obtain h := eventually_atTop.mp of_hit
  refine h.elim fun b sizes => ?_
  have counts := count g b
  constructor
  . apply almostOdd_mono counts.1
    intro m odd hit
    have q := sizes b le_rfl m odd hit
    exact And.intro q (tiledOfQuaternary q)
  . apply almostPrime_mono counts.2
    intro P prime odd hit
    refine hit.elim fun j hj => hj.elim fun m hm => ?_
    have q := sizes b le_rfl m hm.2.1 hm.2.2.2
    have predecessor := predecessor_from_signed prime odd hm.2.2.1 q
    exact Exists.intro j (Exists.intro m (And.intro hm.1 (And.intro hm.2.1
      (And.intro hm.2.2.1 (And.intro q (And.intro (tiledOfQuaternary q) predecessor))))))

/-- Under (G), the predecessor conclusions and the valuation table hold
outside the same exceptional set of odd primes. -/
theorem signedOrders (g : G) :
    AlmostOdd (fun m => Quaternary (4*m) /\ Tiled (4*m)) /\
    AlmostPrime (fun P => Exists fun j : Nat => Exists fun m : Nat =>
      1 <= j /\ Odd m /\ P = 2^j*m+1 /\ Quaternary (4*m) /\ Tiled (4*m) /\
      (2 <= j -> Quaternary (P-1) /\ Tiled (P-1) /\ H (8*P)) /\ Table P j) := by
  have orders := signedPredecessorOrders g
  refine And.intro orders.1 (almostPrime_mono orders.2 ?_)
  intro P prime odd result
  refine result.elim fun j hj => hj.elim fun m hm => ?_
  have factor : P-1 = 2^j*m := by simp [hm.2.2.1]
  have q := hm.2.2.2.1
  have tiled := hm.2.2.2.2.1
  have predecessor := hm.2.2.2.2.2
  have table := tableOfOddPart prime odd hm.1 factor q
  refine Exists.intro j (Exists.intro m ?_)
  exact And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2.1
    (And.intro q (And.intro tiled (And.intro predecessor table)))))

end Young.SignedOrders
