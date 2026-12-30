import Young.Blocks

open Matrix
namespace Young

/-- A square weighing matrix with prescribed row and label incidences.
The row index also enumerates columns, independently of their labels. -/
def Pattern {I L : Type} [Fintype I] [DecidableEq I] [DecidableEq L]
    (weight : ℕ) (seen : I → L → Prop) : Prop :=
  ∃ (W : Matrix I I ℝ) (lab : I → L), W * Wᵀ = (weight : ℝ) • 1 ∧
    (∀ i j, W i j = 0 ∨ W i j ∈ unitary ℝ) ∧
    ∀ i l, ∑ j, (if lab j = l then (W i j)^2 else 0) =
      @ite ℝ (seen i l) (Classical.propDecidable _) 1 0

abbrev F4 := Fin 4
abbrev LargeRow (q L d : ℕ) := (Fin (q+1) × Fin L) × Fin d × F4
abbrev SmallRow (a d : ℕ) := Fin a × Fin d × F4
end Young
