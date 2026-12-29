module

public import TwoPair.Recursion
public import TwoPair.BaseInput

/-!
# Explicit inputs for the split product

The multiplier on the plane of order nine uses its four lines through zero.
The starting point at five has unequal masks and fails the stronger test.
-/

@[expose] public section

namespace TwoPair.Sparse

abbrev Plane := ZMod 3 × ZMod 3

def nine (i : Fin 4) (v : Plane) : ℤ :=
  if v = 0 then 1 else
  if ![v.1, v.2, v.1+v.2, v.1-v.2] i = 0 then -2 else 0

theorem nine_flat : Flat nine := by
  constructor
  · unfold Encoded
    simp only [funext_iff]
    decide +kernel
  all_goals decide +kernel

def five (i : Fin 4) (x : ZMod 5) : ℤ :=
  if x = 0 then 1 else
  if x = ![(1 : ZMod 5),4,2,3] i then (if i = 0 ∨ i = 2 then -2 else 2) else 0

theorem five_split : Split five := by
  constructor
  · unfold Encoded
    simp only [funext_iff]
    decide +kernel
  all_goals decide +kernel

theorem five_strict : Strict five := by unfold Strict; decide +kernel

theorem five_not_flat : ¬ Flat five := by
  intro h
  exact (by decide +kernel : corr (five 0) (five 0) 1 ≠ energy (1 : ZMod 5)) (h.perfect 0 1)

theorem five_supply : Supply 5 :=
  ⟨ZMod 5, inferInstance, inferInstance, inferInstance, five, five_split, five_strict, ZMod.card 5⟩

/-- Genuine recursion at odd lengths. The groups need not be cyclic. -/
theorem tower (k : ℕ) : Supply (9^k * 5) := by
  have e : Fintype.card Plane = 9 := by rw [Fintype.card_prod,ZMod.card]
  simpa only [e] using five_supply.iterate nine_flat k

theorem tower_power (k l : ℕ) :
    HasHadamard (4 * (9^k * 5 * (2^l+1))) := by
  obtain ⟨_,_,hv,hc⟩ := power_input l
  simpa only [ZMod.card] using (tower k).use_with hv hc

end TwoPair.Sparse
