module

public import NearMiss.Bounds
public import NearMiss.Invariance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! Optimality of the witness in Mark, aiXiv 2611.03103, Theorem 7.3. -/
@[expose] public section
namespace NearMiss.Mark
open Finset

def unpack (w : Array Nat) : Mat 8 := Matrix.of fun i j =>
  if (w[i.val]?.getD 0).testBit j.val then -1 else 1

def A := unpack #[84,44,30,230,133,73,111,51]
def repaired := unpack #[84,44,31,2,133,73,103,49]

variable {m : Nat} {B : Mat m}

def index (m : Nat) : Equiv (Prod (Fin 8) (Fin m)) (Fin (8*m)) := finProdFinEquiv

def tensor (Z : Mat 8) (M : Mat m) : Mat (8*m) :=
  Matrix.of fun i j =>
    Z ((index m).symm i).1 ((index m).symm j).1 *
      M ((index m).symm i).2 ((index m).symm j).2

private theorem tensor_entry (Z : Mat 8) (M : Mat m) (i j : Fin 8) (a b : Fin m) :
    tensor Z M (index m (i,a)) (index m (j,b)) = Z i j * M a b := by
  simp [tensor]

private theorem tensor_sign {Z : Mat 8} (hz : IsSign Z) (hb : IsSign B) :
    IsSign (tensor Z B) := by
  intro i j
  unfold tensor
  simp only [Matrix.of_apply]
  rcases hz ((index m).symm i).1 ((index m).symm j).1 with h|h <;>
    rcases hb ((index m).symm i).2 ((index m).symm j).2 with g|g <;>
    rw [h,g] <;> decide

private theorem split (f : Fin (8*m) -> Int) :
    univ.sum f = univ.sum (fun a : Fin m => univ.sum fun i : Fin 8 => f (index m (i,a))) := by
  rw [<- Equiv.sum_comp (index m) f, Fintype.sum_prod_type_right]

private theorem tensor_dot (Z : Mat 8) (M : Mat m) (i j : Fin 8) (a b : Fin m) :
    rowDot (tensor Z M) (index m (i,a)) (index m (j,b)) =
    rowDot Z i j * rowDot M a b := by
  unfold rowDot
  rw [split,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_mul]
  apply sum_congr rfl
  intro l _
  rw [tensor_entry,tensor_entry]
  ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem repaired_dot :
    forall i j, rowDot repaired i j = if i = j then (8:Int) else 0 := by
  decide +kernel

private theorem unpack_sign (w : Array Nat) : IsSign (unpack w) := by
  intro i j
  unfold unpack
  simp only [Matrix.of_apply]
  split <;> simp

theorem witness (hb : IsHadamard B) : IsHadamard (tensor repaired B) := by
  refine And.intro (tensor_sign (unpack_sign _) hb.1) ?_
  ext i j
  cases (index m).surjective i with
  | intro p hp =>
    cases (index m).surjective j with
    | intro q hq =>
      subst i j
      cases p with
      | mk u a =>
        cases q with
        | mk v b =>
          rw [<- rowDot_eq_mul,tensor_dot,repaired_dot,hb.rowDot_eq,
            Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
          by_cases h : u = v <;> by_cases g : a = b <;> simp [h,g]

private theorem transpose_distance {n : Nat} (X Y : Mat n) :
    d X.transpose Y.transpose = d X Y := by
  have hd (M N : Mat n) : d M N = univ.sum (fun i => univ.sum fun j =>
      if Ne (M i j) (N i j) then (1:Int) else 0) := by
    apply sum_congr rfl
    intro i _
    exact (sum_boole _ _).symm
  rw [hd,hd,sum_comm]
  rfl

private theorem pairs :
    And (|rowDot A.transpose 0 2| = 4) (And (|rowDot A.transpose 1 5| = 4)
      (And (|rowDot A.transpose 3 7| = 4) (|rowDot A.transpose 4 6| = 2))) := by
  decide +kernel

theorem lower (hb : IsHadamard B) {H : Mat (8*m)} (hh : IsHadamard H) :
    7*(m:Int)^2 <= d (tensor A B) H := by
  let f := k (tensor A B).transpose H.transpose
  have row (i j : Fin 8) (a : Fin m) (hij : Ne i j) :
      |rowDot A.transpose i j| * (m:Int) <= 2*(f (index m (i,a)) + f (index m (j,a))) := by
    have h : Ne (index m (i,a)) (index m (j,a)) := by simp [hij]
    have p := abs_rowDot_le (tensor_sign (Z := A) (unpack_sign _) hb.1).transpose hh.transpose h
    change |rowDot (tensor A.transpose B.transpose) _ _| <= _ at p
    rw [tensor_dot,hb.1.transpose.rowDot_self,abs_mul,abs_of_nonneg (Int.natCast_nonneg m)] at p
    exact p
  have per (a : Fin m) : 7*(m:Int) <= univ.sum (fun i => f (index m (i,a))) := by
    have h1 := row 0 2 a (by decide)
    have h2 := row 1 5 a (by decide)
    have h3 := row 3 7 a (by decide)
    have h4 := row 4 6 a (by decide)
    rw [pairs.1] at h1
    rw [pairs.2.1] at h2
    rw [pairs.2.2.1] at h3
    rw [pairs.2.2.2] at h4
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num at *
    linarith
  rw [<- transpose_distance]
  unfold d
  rw [split]
  have t := sum_le_sum (s := univ) (fun a _ => per a)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at t
  exact le_trans (le_of_eq (by ring : 7*(m:Int)^2 = (m:Int)*(7*m))) t

private theorem base_distance : d A repaired = 7 := by decide +kernel

theorem witness_distance (hb : IsHadamard B) :
    d (tensor A B) (tensor repaired B) = 7*(m:Int)^2 := by
  have u (i j : Fin 8) (a b : Fin m) :
      Ne (A i j * B a b) (repaired i j * B a b) = Ne (A i j) (repaired i j) := by
    rcases hb.1 a b with h|h <;> simp [h]
  have v (i j : Fin 8) (a b : Fin m) :
      (if Ne (tensor A B (index m (i,a)) (index m (j,b)))
        (tensor repaired B (index m (i,a)) (index m (j,b))) then (1:Int) else 0) =
      if Ne (A i j) (repaired i j) then 1 else 0 := by
    simp only [tensor_entry,u]
  have hc (i : Fin 8) (a : Fin m) : k (tensor A B) (tensor repaired B) (index m (i,a)) =
      (m:Int)*k A repaired i := by
    unfold k changed
    rw [<- sum_boole,split]
    simp_rw [v]
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_boole]
  unfold d
  rw [split]
  simp_rw [hc]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,<- mul_sum]
  change (m:Int)*(m*d A repaired) = _
  rw [base_distance]
  ring

theorem optimal (hb : IsHadamard B) :
    And (IsSign (tensor A B)) (minDist (tensor A B) = 7*(m:Int)^2) := by
  refine And.intro (tensor_sign (unpack_sign _) hb.1) ?_
  have p := minDist_spec (tensor A B) (Exists.intro _ (witness hb))
  apply le_antisymm (p.2 (Exists.intro _ (And.intro (witness hb) (witness_distance hb))))
  cases p.1 with
  | intro H h => rw [<- h.2]; exact lower hb h.1

end NearMiss.Mark
