import Young.Pattern
import Young.HalfRows
import Young.PatternOps
import Young.PatternFinish

open Matrix
namespace Young

noncomputable def bitIndex : Fin 2 × Bool ≃ F4 :=
  ((Equiv.refl _).prodCongr (Fintype.equivFinOfCardEq (show Fintype.card Bool = 2 by simp))).trans
    finProdFinEquiv

noncomputable def flipBit (i : F4) : F4 := bitIndex ((bitIndex.symm i).1, !(bitIndex.symm i).2)

theorem flipBit_twice (i : F4) : flipBit (flipBit i) = i := by simp [flipBit]

def Twin {I L : Type} [Fintype I] [DecidableEq I] [DecidableEq L]
    (weight : ℕ) (seen : I → L × F4 → Prop) : Prop :=
  ∃ (W : Matrix I I ℝ) (lab : I → L × F4) (flip : I → I),
    W * Wᵀ = (weight : ℝ) • 1 ∧
    (∀ i j, W i j = 0 ∨ W i j ∈ unitary ℝ) ∧
    (∀ i l, ∑ j, (if lab j = l then (W i j)^2 else 0) =
      @ite ℝ (seen i l) (Classical.propDecidable _) 1 0) ∧
    Function.Involutive flip ∧
    (∀ j, lab (flip j) = ((lab j).1, flipBit (lab j).2)) ∧
    ∀ i j, (W i (flip j))^2 = (W i j)^2

end Young
