module

public import TwoPair.SparseProfiles

/-!
# A cyclic split seed resistant to independent translations
-/

@[expose] public section

namespace TwoPair.Sparse

def code25 (x : ZMod 25) : ℤ :=
  [0, -1, -2, -1, 4, -2, 1, -3, 3, -1, -3, -4, -3, -3, -3, 3, -1, 4, -3, 2, 2, -4, 1, -1, -1][x.val]'(by
    have := x.val_lt
    exact this)

def seed (i : Fin 4) (x : ZMod 25) : ℤ :=
  if x = 0 then 1 else
  if code25 x = (i.val:ℤ)+1 then 2 else if code25 x = -((i.val:ℤ)+1) then -2 else 0

set_option maxHeartbeats 8000000 in
theorem seed_split : Split seed := by
  constructor
  · unfold Encoded
    simp only [funext_iff]
    decide +kernel
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
theorem seed_robust : Robust seed := by
  intro d hd
  rcases hd with rfl|rfl <;> unfold Separated agrees <;> decide +kernel

theorem seed_not_flat : ¬ Flat seed := by
  intro h
  exact (by decide +kernel : corr (seed 0) (seed 0) 1 ≠ energy (1 : ZMod 25)) (h.perfect 0 1)

end TwoPair.Sparse
