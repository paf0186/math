import Young.Widths
import Mathlib.Tactic.Choose

open Finset
namespace Young

theorem sparseWidth {ι L : Type} [Fintype ι] [Fintype L] {t b : ℕ}
    (rows : Fintype.card ι = t*b) (labels : Fintype.card L = t)
    (V : ι → L → Fin b → ℚ)
    (unique : ∀ i l, ∃ a, (V i l a = 1 ∨ V i l a = -1) ∧ ∀ z, z ≠ a → V i l z = 0)
    (orth : ∀ i j, i ≠ j → ∑ l, ∑ z, V i l z * V j l z = 0) : R t b := by
  choose pos one zero using unique
  let e := (Fintype.equivFinOfCardEq labels).symm
  refine Rows.toR (ι := ι)
    ⟨fun i k => pos i (e k), fun i k => (V i (e k) (pos i (e k)) : ℝ), ?_, ?_⟩
    (Fintype.equivFinOfCardEq rows).symm
  · intro i k
    rcases one i (e k) with h|h <;> rw [h] <;> constructor <;> simp
  · intro i j h
    have eq (l : L) : ∑ z, V i l z * V j l z =
        if pos i l = pos j l then V i l (pos i l) * V j l (pos j l) else 0 := by
      rw [sum_eq_single (pos i l)]
      · split
        · rename_i he; rw [he]
        · rename_i he; rw [zero j l _ he, mul_zero]
      · intro z _ ne; rw [zero i l z ne, zero_mul]
      · simp
    have hz := orth i j h
    rw [← e.sum_comp (fun l => ∑ z, V i l z * V j l z)] at hz
    simp_rw [eq] at hz
    simpa [Rat.cast_sum, apply_ite] using congrArg (fun x : ℚ => (x : ℝ)) hz
end Young
