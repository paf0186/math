import PrimeOrders.Prime

open Finset Filter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders
open Young.Results

theorem eq_exponent {a b m n : Nat} (om : Odd m) (on : Odd n)
    (eq : 2^a*m = 2^b*n) : a = b := by
  have step {i j u v : Nat} (odd : Odd v) (h : 2^i*u = 2^j*v) : i <= j := by
    have div : Dvd.dvd (2^i) (2^j*v) := by rw [<- h]; exact dvd_mul_right _ _
    have cop := (Nat.coprime_two_left.mpr odd).pow_left i
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_dvd (by positivity) (cop.dvd_of_dvd_mul_right div))
  exact le_antisymm (step on eq) (step om eq.symm)

def EveryValuation (p : Nat) : Prop :=
  forall j m : Nat, 1 <= j -> Odd m -> p-1 = 2^j*m ->
    H (8*m) /\ H (4*(2^(3-j))^2*p)

theorem by_valuation {p : Nat} (hp : p.Prime) (good : Predecessor p) :
    EveryValuation p := by
  intro j m _ om eq
  refine And.intro ?_ ?_
  . refine good.elim fun k hk => hk.elim fun n hn => ?_
    have e := eq.symm.trans hn.2.1
    have same := eq_exponent om hn.1 e
    rw [same] at e
    have mn := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(k+1)) e
    rw [mn]
    exact hn.2.2
  . have dvd : Dvd.dvd (2^(min 3 j)) (p-1) := by
      rw [eq]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_right 3 j)) m
    have ord := primeOrder hp good (min_le_left 3 j) dvd
    rwa [show 3 - min 3 j = 3-j by omega] at ord

theorem all_valuations (few : FewMisses) :
    forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
      (((primes X).filter (fun p => Not (EveryValuation p))).card : Real)
        <= e * (X / Real.log X)) atTop := by
  intro e ep
  filter_upwards [few e ep] with X h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  have m := mem_filter.mp hp
  exact mem_filter.mpr (And.intro m.1 fun yes =>
    m.2 (by_valuation (mem_filter.mp m.1).2 yes))

end Young.PrimeOrders
