module

public import NearMiss.CutoffDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Identities at one changed entry. -/
public section
namespace NearMiss.Cutoff

open Finset
variable {n : Nat} {X : Mat n}

theorem flip_flip (X : Mat n) (i j : Fin n) : flip (flip X i j) i j = X := by
  ext a b
  simp only [flip,Matrix.of_apply]
  split <;> simp_all

theorem flip_transpose (X : Mat n) (i j : Fin n) :
    (flip X i j).transpose = flip X.transpose j i := by
  ext a b
  simp only [flip,Matrix.of_apply,Matrix.transpose_apply]
  by_cases h : b = i <;> simp [h]

theorem defect_flip (X : Mat n) (i j k : Fin n) (hk : Ne k i) :
    defect (flip X i j) i k = defect X i k - 2*X i j*X k j := by
  rw [defect_eq,defect_eq,ite_eq_right hk.symm]
  unfold rowDot
  rw [<- sum_erase_add _ _ (mem_univ j), <- sum_erase_add _ (fun c => X i c * X k c) (mem_univ j)]
  have h : ((univ.erase j).sum fun c => flip X i j i c * flip X i j k c) =
      (univ.erase j).sum (fun c => X i c * X k c) := by
    apply sum_congr rfl
    intro c hc
    simp [flip,hk,(mem_erase.mp hc).1]
  rw [h]
  simp only [flip, Matrix.of_apply, ite_true, ite_eq_right hk]
  ring

theorem defect_other (X : Mat n) (i j a b : Fin n) (ha : Ne a i) (hb : Ne b i) :
    defect (flip X i j) a b = defect X a b := by
  simp [defect_eq,rowDot,flip,ha,hb]

theorem split_symmetric (f : Fin n -> Fin n -> Int) (i : Fin n)
    (hs : forall a b, f a b = f b a) (hz : f i i = 0) :
    (univ.sum fun a => univ.sum (f a)) =
    ((univ.erase i).sum fun a => (univ.erase i).sum (f a)) + 2*univ.sum (f i) := by
  simp only [sum_erase_eq_sub (mem_univ i),sum_sub_distrib,hz]
  rw [sum_congr rfl (f := fun a => f a i) (g := f i) (fun a _ => hs a i)]
  ring

theorem split_energy (hx : IsSign X) (i : Fin n) :
    E X = ((univ.erase i).sum fun a => (univ.erase i).sum fun b => defect X a b ^ 2)
        + 2 * univ.sum (fun a => defect X i a ^ 2) := by
  rw [E_defect hx]
  exact split_symmetric (fun a b => defect X a b ^ 2) i
    (fun a b => by rw [defect_comm X a b]) (by simp [defect_self hx])

theorem mark_flip : MarkFlip := by
  intro m Z hz i j
  have h : ((univ.erase i).sum fun a => (univ.erase i).sum fun b =>
      defect (flip Z i j) a b ^ 2) =
      ((univ.erase i).sum fun a => (univ.erase i).sum fun b => defect Z a b ^ 2) := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [defect_other _ _ _ _ _ (mem_erase.mp ha).1 (mem_erase.mp hb).1]
  have p : ((univ.erase i).sum fun k => defect (flip Z i j) i k ^ 2) =
      (univ.erase i).sum (fun k => defect Z i k ^ 2 + 4 - 4 * Z i j * (defect Z i k * Z k j)) := by
    apply sum_congr rfl
    intro k hk
    rw [defect_flip Z i j k (mem_erase.mp hk).1]
    rcases hz i j with hi|hi <;> rcases hz k j with hk'|hk' <;> rw [hi,hk'] <;> ring
  simp only [sum_sub_distrib,sum_add_distrib, <- mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,
    sum_erase_eq_sub (mem_univ i),defect_self hz,defect_self (flip_sign hz i j)] at p
  rw [split_energy (flip_sign hz i j) i,split_energy hz i,h,score, Matrix.mul_apply]
  linarith

theorem E_nonneg (hx : IsSign X) : 0 <= E X := by
  rw [E_defect hx]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem zero_iff (hx : IsSign X) : Iff (E X = 0) (IsHadamard X) := by
  rw [E_defect hx]
  constructor
  . intro h
    refine And.intro hx (sub_eq_zero.mp ?_)
    change defect X = 0
    ext i j
    have h' := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      sum_nonneg (fun j _ => sq_nonneg (defect X i j)))).mp h i (mem_univ i)
    have h'' := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      sq_nonneg (defect X i j))).mp h' j (mem_univ j)
    exact sq_eq_zero_iff.mp h''
  . intro hh
    simp [defect,hh.2]

theorem flip_from_zero (hx : IsSign X) (he : E X = 0) (i j : Fin n) :
    E (flip X i j) = 8 * ((n:Int) - 1) := by
  rw [mark_flip X hx,he]
  simp [score,defect,((zero_iff hx).mp he).2]

end NearMiss.Cutoff
