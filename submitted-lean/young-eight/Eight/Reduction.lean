import Eight.Statements
import Eight.Construction

/- Young 2612.10047, Sections 8 and 11. Include powers of two in
the set of successes so the analytic estimate only needs odd tests. -/
namespace Young.Eight
open Filter Finset ButsonTowers.ShortIntervalBound
open scoped Classical

def Pass (start C m : Nat) : Prop :=
  Exists fun a : Nat => Exists fun q : Nat => m = 2^a*q /\
    Exists fun x => Exists fun k => Exists fun r => Exists fun n =>
    Exists fun e => Exists fun p => Exists fun h =>
      2 <= k /\ Packets x k /\ Test x k start C q r n e p h

noncomputable def failures (start C X : Nat) : Finset Nat :=
  (Icc 1 X).filter fun m => Not (Pass start C m)

def PrimeTests (start C : Nat) : Prop :=
  forall eta : Real, 0 < eta -> Filter.Eventually (fun X : Nat =>
    ((failures start C X).card : Real) <= X * Real.log (Real.log X) ^ (-1 + eta)) atTop

theorem Pass.hadamard {start C m : Nat} (ok : Pass start C m)
    (build : BuildMatrices start C) : H (8*m) := by
  cases ok with | intro a ok =>
  cases ok with | intro q h =>
  rw [h.1, show 8*(2^a*q) = 2^a*(8*q) by ring]
  apply (sylvester a).mul
  have t := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact t.2.2.hadamard t.1 t.2.1 build

theorem rate_of_tests {start C : Nat} (build : BuildMatrices start C)
    (count : PrimeTests start C) : AlmostAllEightRate := by
  intro eta heta
  filter_upwards [count eta heta] with X hx
  apply le_trans _ hx
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  have h := mem_filter.mp hm
  exact mem_filter.mpr (And.intro h.1 fun ok => h.2 (ok.hadamard build))

theorem almostAll_of_tests {start C : Nat} (build : BuildMatrices start C)
    (count : PrimeTests start C) : AlmostAllEight :=
  (rate_of_tests build count).almostAll

end Young.Eight
