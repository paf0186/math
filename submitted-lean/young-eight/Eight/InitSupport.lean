import Eight.InitParts

/- Young 2612.10047, Sections 4.2 and 4.4. Relabel a support after
choosing an equivalence from positions and channels to matrix indices. -/
noncomputable section
namespace Young.Eight.Rows.Start
open Finset Matrix OddPart Second
open scoped Classical

variable {I X H C : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
  [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C] {n : Nat}

def sees (E : I -> I -> Prop) (lab : I -> X) (i : I) (x : X) : Prop :=
  Exists fun j => lab j = x /\ E i j

def Distinct (E : I -> I -> Prop) (lab : I -> X) : Prop :=
  forall i j k, E i j -> E i k -> lab j = lab k -> j = k

theorem markMatrix (hn : 0 < n) {A : Mat H} (entry : Entries A)
    (gram : A*A^T = (n : Real) .* (1 : Mat H)) (e : Equiv I H)
    {E : I -> I -> Prop} (support : forall i j, A (e i) (e j) <> 0 <-> E i j)
    {lab : I -> X} (inj : Distinct E lab) : Marked n lab (sees E lab) := by
  let W := A.submatrix e e
  have g : W*W^T = (n : Real) .* (1 : Mat I) := by
    unfold W
    rw [transpose_submatrix, submatrix_mul_equiv, gram]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  have inc (i : I) (x : X) : (univ.sum fun j => if lab j = x then W i j ^ 2 else 0) =
      if sees E lab i x then 1 else 0 := by
    have zero (j : I) (h : Not (E i j)) : W i j = 0 :=
      not_ne_iff.mp (mt (support i j).mp h)
    split
    next seen =>
      cases seen with | intro j hj =>
      rw [sum_eq_single_of_mem j (mem_univ _)]
      . rw [ite_eq_left hj.1]
        have s := (entry (e i) (e j)).resolve_left ((support i j).mpr hj.2)
        simpa [W, sq] using s.1
      . intro k _ ne
        split
        next eq =>
          rw [zero k (fun ek => ne (inj i k j ek hj.2 (eq.trans hj.1.symm)))]
          simp
        . rfl
    next ns =>
      apply sum_eq_zero
      intro j _
      split
      next eq =>
        rw [zero j (fun ej => ns (Exists.intro j (And.intro eq ej)))]
        simp
      . rfl
  exact Marked.mk (Exists.intro W (Exists.intro lab
    (And.intro g (And.intro (fun i j => entry (e i) (e j)) inc))))
    (hits_of_columns hn g inc)

def halves (H : Type) : Equiv (Prod Bool H) (Sum H H) :=
  Equiv.mk (fun x => if x.1 then .inr x.2 else .inl x.2)
    (Sum.elim (fun a => (false,a)) (fun a => (true,a)))
    (by intro x; cases x with | mk s a => cases s <;> rfl)
    (by intro x; cases x <;> rfl)

end Young.Eight.Rows.Start
