import Young.PatternOps
import Young.PatternFinish
import Pairing.Bound

namespace Young

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {N b : Nat} {S : J -> Finset L}

/-- Young 2612.10047, Section 2, from counts on the original row type. -/
theorem Pattern.finish_of_balanced (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    (labs : Fintype.card L = 2 * N) (pat : Pattern N (fun j l => Membership.mem (S j) l))
    (h : BalancedCounts S) : R (2 * N) b := by
  have labels : Nonempty L := Fintype.card_pos_iff.mp (by rw [labs]; omega)
  cases h.exists_pairs (Classical.choice labels) (rows.trans (Nat.mul_assoc _ _ _)) with
  | intro e he =>
    have paired : Pattern N (fun x l => Membership.mem (S (e x)) l) :=
      pat.reindex e (fun _ _ => Iff.rfl)
    refine Pattern.finish pos (Fintype.card_fin _) labs paired ?_
    intro i l
    rw [(he i).2]
    exact Finset.mem_compl

/-- Width zero, including the matrix hypotheses and the pairing step. -/
theorem Pattern.empty_finish (pos : 0 < N) : R (2 * N) 0 := by
  let S : Fin 0 -> Finset (Fin (2 * N)) := Fin.elim0
  have pat : Pattern N (fun j l => Membership.mem (S j) l) := by
    refine Exists.intro 0 (Exists.intro Fin.elim0 ?_)
    exact And.intro (Subsingleton.elim _ _)
      (And.intro (fun i => i.elim0) (fun i => i.elim0))
  exact Pattern.finish_of_balanced pos (by simp) (Fintype.card_fin _) pat
    (fun T => by simp [PatternFiber])

end Young
