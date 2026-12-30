import WholeLines.GraphBasis
import WholeLines.GraphCorner

/-! The corner test for the canonical bases attached to graph selections. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Matrix I I ℚ} {R C : Finset I}

private theorem graphBasis_row_signLine (hh : ButsonTowers.IsHadamard H)
    (j : I) (S : GraphSelection H R) (hd : LostClosedDisjoint H R) (i : I) :
    CoordinateSignLine univ (graphBasis j S i) ∨
      ∃ Q ∈ S.blocks, ClosedHalfSignLine H Q (graphBasis j S i) := by
  by_cases h : ∃ Q ∈ S.blocks, i ∈ Q
  · obtain ⟨Q, hQ, hi⟩ := h
    exact Or.inr ⟨Q, hQ, graphBasis_row_closed hh j S hd hQ hi⟩
  · have ha := graphBasis_row_coordinate j S h
    exact Or.inl ⟨i, mem_univ i, Or.inl ((ha i).trans (if_pos rfl)),
      fun k hk => (ha k).trans (if_neg (Ne.symm hk))⟩

private theorem graphBasis_has_closed_row (hh : ButsonTowers.IsHadamard H)
    (j : I) (S : GraphSelection H R) (hd : LostClosedDisjoint H R) {Q : Finset I}
    (hQ : Q ∈ S.blocks) : ∃ i, ClosedHalfSignLine H Q (graphBasis j S i) := by
  have hcard := (mem_closedSets.mp (S.valid Q hQ).1).1
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < Q.card by rw [hcard]; decide)
  exact ⟨i, graphBasis_row_closed hh j S hd hQ hi⟩

/-- The simultaneous canonical reflections preserve signs precisely for an independent selection. -/
theorem graphBasis_signs_iff_no_graphEdge (hh : ButsonTowers.IsHadamard H)
    (j k : I) (S : GraphSelection H R) (T : GraphSelection H.transpose C)
    (hR : LostClosedDisjoint H R) (hC : LostClosedDisjoint H.transpose C) :
    Oracle.Signs (graphBasis j S * H * (graphBasis k T).transpose) ↔
      ∀ Q ∈ S.blocks, ∀ P ∈ T.blocks, ¬ GraphEdge H Q P :=
  simultaneous_signs_iff_no_graphEdge hh
    (graphBasis_row_signLine hh j S hR)
    (graphBasis_row_signLine (had_transpose hh) k T hC)
    (fun _ => graphBasis_has_closed_row hh j S hR)
    (fun _ => graphBasis_has_closed_row (had_transpose hh) k T hC)

end WholeLines
