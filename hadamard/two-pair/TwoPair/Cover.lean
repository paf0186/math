module

public import TwoPair.Tables

@[expose] public section

namespace TwoPair

/-- Every ordered pair of indices from the same pair occurs as the even
and odd labels of some cell. -/
def Covers {n : ℕ} (T : Table n) : Prop :=
  ∀ e o : Fin 4, e.val / 2 = o.val / 2 → ∃ i j : Fin n, (T i j).e = e ∧ (T i j).o = o

theorem covers5 : Covers table5 := by
  unfold Covers
  decide +kernel

theorem covers7 : Covers table7 := by
  unfold Covers
  decide +kernel

end TwoPair
