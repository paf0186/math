import Identification.Walsh

/-! The four slots of an affine plane sampled by its translation and two directions. -/

namespace WholeLines

abbrev PlaneData (I : Type*) := I × (Fin 2 → I)

section

variable {I : Type*} [AddCommMonoid I] [Module (ZMod 2) I]

/-- The coefficient vector selects the directions added to the translation. -/
def planeSlots (p : PlaneData I) (u : Fin 2 → ZMod 2) : I :=
  p.1 + ∑ i, u i • p.2 i

/-- The support of the four slots, with any repeated labels identified. -/
def planeSupport [DecidableEq I] (p : PlaneData I) : Finset I :=
  Finset.univ.image (planeSlots p)

/-- A sampled triple is genuine if its four slots have distinct labels. -/
def planeGenuine (p : PlaneData I) : Prop := Function.Injective (planeSlots p)

end

end WholeLines
