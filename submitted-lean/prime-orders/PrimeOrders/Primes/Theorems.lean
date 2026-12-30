import PrimeOrders.Primes.Quantitative
import PrimeOrders.Primes.Alternate
import PrimeOrders.Primes.Limits

/- Joint bounds count an odd prime only once, even if both required
   orders fail. The three hypotheses are used separately. -/
open Filter Finset
open scoped Classical
namespace Young.PrimeOrders.Primes

def Joint : Prop :=
  forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
    (((Young.Results.primes X).filter (fun p => Not (EveryValuation p))).card : Real)
      <= e * (X / Real.log X)) atTop

theorem joint_si (s : PaperSI) : Joint := all_valuations (orders_paper_si s).1

theorem joint_g (g : G) : Joint := joint_si (paper_si_of_g g)

theorem joint_ne (ne : NE) : Joint := all_valuations (orders_ne ne).1

theorem uniform_failures (g : G) :
    Exists fun C : Real => Exists fun c0 : Real => 0 < C /\ 0 < c0 /\
    Filter.Eventually (fun x : Real => forall j : Nat, 1 <= j ->
      (2 : Real)^j <= c0*Real.sqrt x/Real.log x ->
      0 < countAt (fun _ => True) x j /\
      countAt fails x j <= C*rate .extended x * countAt (fun _ => True) x j) atTop := by
  refine ((uniform_g g).and (failures_subset matrix_width .extended)).exists.elim fun b use => ?_
  refine use.1.elim fun C h => h.elim fun c data => ?_
  refine Exists.intro C (Exists.intro c (And.intro data.1 (And.intro data.2.1 ?_)))
  filter_upwards [data.2.2] with x st j hj cap
  have r := st j hj cap
  exact And.intro r.1 ((at_mono use.2).trans r.2)

end Young.PrimeOrders.Primes
