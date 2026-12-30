import PrimeOrders.Rows
import Eight.FinishRows

/- The package corollaries use LFunction_ne_zero_of_half_lt_re in
   PrimeOrders.Closed. The corresponding conditional forms below take
   either the sliding interval estimate or dyadic nonvanishing. -/
open Filter Finset
open scoped Classical
namespace Young.PrimeOrders
open Young.Results

theorem orders_si (s : SI) : Conclusions := rows_si Eight.finishRows s

theorem orders_g (g : G) : Conclusions := rows_g Eight.finishRows g

theorem prime_orders : Conclusions := from_rows Eight.finishRows

private theorem specialize {Q : Nat -> Prop} [h : DecidablePred Q] {a : Nat}
    (p : Almost Q a) :
    forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
      let S := (primes X).filter Q
      ((S.filter (fun r => Not (H (a*r)))).card : Real) <= e*S.card) atTop := by
  have eq : h = Classical.decPred Q := Subsingleton.elim _ _
  subst h
  exact p

theorem prime_64 :
    forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
      (((primes X).filter (fun p => Not (H (64*p)))).card : Real)
        <= e*(primes X).card) atTop := by
  simpa [Almost] using prime_orders.2.1

theorem prime_16 :
    forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
      let S := (primes X).filter fun p => Dvd.dvd 4 (p-1)
      ((S.filter (fun p => Not (H (16*p)))).card : Real) <= e*S.card) atTop :=
  specialize prime_orders.2.2.1

theorem prime_4 :
    forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
      let S := (primes X).filter fun p => Dvd.dvd 8 (p-1)
      ((S.filter (fun p => Not (H (4*p)))).card : Real) <= e*S.card) atTop :=
  specialize prime_orders.2.2.2

theorem prime_valuations :
    forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
      (((primes X).filter (fun p => Not (EveryValuation p))).card : Real)
        <= e * (X / Real.log X)) atTop :=
  all_valuations prime_orders.1

end Young.PrimeOrders
