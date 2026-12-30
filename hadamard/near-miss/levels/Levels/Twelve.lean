module

public import Levels.SmallRepair

/-! The exact Hall distance at twelve and the two remaining options above it. -/
@[expose] public section
namespace NearMiss.Levels.Twelve
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall
variable {n q : Nat} {X : Mat n} {R C : Finset (Fin n)}
  {r c : Large q -> Small} {D : LargeSquare q}

def cost (A B : Square q) : Int :=
  univ.sum fun i => univ.sum fun j => if Ne (A i j) (B i j) then (1:Int) else 0

theorem ten (hr : Balanced r) (hc : Balanced c) (hd : Signs D) (hq : q = 2) :
    cost (positive r c D) (repair r c D) = 10 := by
  have bulk (i j : Large q) : (if Ne (D i j) (square r c D i j) then (1:Int) else 0) =
      if r i = 0 then (if c j = 0 then 1 else 0) else 0 := by
    by_cases h : r i = 0 <;> by_cases k : c j = 0 <;>
      rcases hd i j with a|a <;> simp [square,h,k,a]
  have large (i : Large q) :
      (univ.sum fun j => if Ne (D i j) (square r c D i j) then (1:Int) else 0) =
        if r i = 0 then 2 else 0 := by
    simp only [bulk]
    by_cases h : r i = 0
    . simp only [h,ite_true,sum_boole]
      exact_mod_cast (show (field c 0).card = 2 from (hc 0).trans hq)
    simp [h]
  have hlarge : (univ.sum fun i => if r i = 0 then (2:Int) else 0) = 4 := by
    rw [<- sum_filter,sum_const,nsmul_eq_mul]
    change ((field r 0).card:Int) * 2 = 4
    rw [hr 0,hq]; decide
  have hcorner : (univ.sum fun i => univ.sum fun j =>
      if Ne (P i j) (corner i j) then (1:Int) else 0) = 6 := by decide +kernel
  simp only [cost,Fintype.sum_sum_type,positive,repair,block,Matrix.of_apply,
    ne_self_iff_false,ite_false,sum_const_zero,add_zero,zero_add]
  have ht : (univ.sum fun i => univ.sum fun j =>
      if Ne (D i j) (square r c D i j) then (1:Int) else 0) = 4 :=
    (sum_congr rfl (fun i _ => large i)).trans hlarge
  exact (congr (congrArg (fun a : Int => fun b : Int => a+b) hcorner) ht).trans (by decide)

def witness (w : OrrickWitness X R C) : Mat n :=
  HSMul.hSMul w.sign ((repair w.rowField w.colField w.largeBlock).submatrix
    w.rowLabels.symm w.colLabels.symm)

theorem valid (w : OrrickWitness X R C) (hn : n = 12) :
    And (IsHadamard (witness w)) (d X (witness w) = 10) := by
  let A := positive w.rowField w.colField w.largeBlock
  let Y := repair w.rowField w.colField w.largeBlock
  let Z := repairedBlock w.rowField w.colField w.largeBlock
  have hq : w.q = 2 := by have := w.order; omega
  have hd : Signs w.largeBlock := fun i j => by
    simpa [orrick, block, Matrix.submatrix_apply] using
      w.hadamard.1 (w.rowLabels (.inr i)) (w.colLabels (.inr j))
  have hy : Signs Y := by
    have hu : Signs corner := by
      intro i j
      by_cases h : Or (i = 0) (j = 0)
      . simp [corner,h]
      simpa [corner,h] using p_sign i j
    intro i j
    cases i <;> cases j
    . exact hu _ _
    . exact p_sign _ _
    . exact p_sign _ _
    rename_i i j
    change Or (square w.rowField w.colField w.largeBlock i j = 1)
      (square w.rowField w.colField w.largeBlock i j = -1)
    simp only [square,Matrix.of_apply]
    split <;> rcases hd i j with e|e <;> omega
  have hk : IsSign (witness w) := by
    intro i j
    have hs := hy (w.rowLabels.symm i) (w.colLabels.symm j)
    change Or (w.sign * Y (w.rowLabels.symm i) (w.colLabels.symm j) = 1)
      (w.sign * Y (w.rowLabels.symm i) (w.colLabels.symm j) = -1)
    rcases w.sign_spec with h|h <;> rw [h] <;> omega
  have heq : Y * Y.transpose = Z * Z.transpose :=
    gram w.cols_balanced w.field_sums hd hq
  have hg : witness w * (witness w).transpose = w.repaired * w.repaired.transpose := by
    simp only [witness,OrrickWitness.repaired,Matrix.transpose_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv]
    unfold Y Z at heq
    rw [heq]
  refine And.intro (And.intro hk (hg.trans w.repaired_hadamard.2)) ?_
  have eq (i j : Index w.q) : Iff
      (Ne (X (w.rowLabels i) (w.colLabels j)) (witness w (w.rowLabels i) (w.colLabels j)))
      (Ne (A i j) (Y i j)) := by
    have ha : w.sign * X (w.rowLabels i) (w.colLabels j) = A i j :=
      congrFun (congrFun w.positive_eq i) j
    have hb : witness w (w.rowLabels i) (w.colLabels j) = w.sign * Y i j := by
      simp [witness,Matrix.submatrix_apply,Y]
    rw [hb,<- ha]
    rcases w.sign_spec with e|e <;> simp [e,neg_eq_iff_eq_neg]
  rw [d_sum,<- w.rowLabels.sum_comp]
  refine Eq.trans ?_ (ten w.rows_balanced w.cols_balanced hd hq)
  unfold cost
  apply sum_congr rfl
  intro i _
  rw [<- w.colLabels.sum_comp]
  exact sum_congr rfl fun j _ => if_congr (eq i j) rfl rfl

theorem all_twelve (h : PositiveHallDefect X R C) (hn : n = 12) : atDistance X 10 := by
  let w := Classical.choice (to_orrick h)
  have hw := valid w hn
  exact distance_of_witness hw.1 (le_of_eq hw.2) (fun K hk => by
    have := hall_lower h hk
    omega)

theorem hall_levels (a b : Fin n -> Bool) (r c : Equiv.Perm (Fin n))
    (h : PositiveHallDefect (signed (X.submatrix r c) a b) R C) :
    Or (And (n = 12) (atDistance X 10))
      (And (20 <= n) (Or (atDistance X (n:Int)) (atDistance X ((n:Int)+2)))) := by
  let Y := signed (X.submatrix r c) a b
  have hs : distances Y = distances X := (sign_distances a b _).trans (distances_perm r c X)
  by_cases hn : n = 12
  . have h10 : And (Membership.mem (distances Y) 10) (minDist Y = 10) := all_twelve h hn
    unfold minDist at h10
    rw [hs] at h10
    exact Or.inl (And.intro hn h10)
  have hg := h.order_ge
  have hm := h.order_mod
  have hex : Exists fun K => IsHadamard (n := n) K := by
    cases (hall_distance a b r c h).2.2.1 with | intro K hk => exact Exists.intro K hk.1
  have hw : Membership.mem (distances X) (minDist X) := (minDist_spec X hex).1
  refine Or.inr (And.intro (by omega) ?_)
  rcases Tight.distance_options a b r c h with bad|lo|hi
  . exact False.elim (hn bad.1)
  . rw [lo] at hw
    exact Or.inl (And.intro hw lo)
  rw [hi] at hw
  exact Or.inr (And.intro hw hi)

end NearMiss.Levels.Twelve
