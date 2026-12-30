module

public import Levels.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs

/-! A row of the projection is determined by any incident edge. -/
@[expose] public section
namespace NearMiss.Levels

open Finset Cutoff
variable {n s : Nat} {X : Mat n} {i j k : Fin n}

def dot (X : Mat n) (i j : Fin n) : Int :=
  (active X.transpose).sum fun c => X i c * X j c

def proj (X : Mat n) (j k : Fin n) : Int :=
  (if k = j then (n:Int) else 0) -
    (compl (active X.transpose)).sum fun c => X j c * X k c

theorem dot_comm (X : Mat n) (i j : Fin n) : dot X i j = dot X j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_eq (X : Mat n) (j k : Fin n) : dot X j k = proj X j k + defect X j k := by
  rw [defect_eq, rowDot, <- sum_add_sum_compl (active X.transpose)]
  unfold proj dot
  simp only [eq_comm (a := k) (b := j)]
  ring

theorem proj_self (hx : IsSign X) (j : Fin n) : proj X j j = ((active X.transpose).card:Int) := by
  have h (c : Fin n) : X j c * X j c = 1 := by rcases hx j c with h|h <;> simp [h]
  have hh := dot_eq X j j
  simpa [dot,h,defect_self hx] using hh.symm

theorem inactive_zero {Y : Mat n} {c : Fin n}
    (hc : Membership.mem (compl (active Y)) c) (l : Fin n) : defect Y c l = 0 := by
  by_contra h
  exact mem_compl.mp hc (active_of_ne h)

theorem eval_proj (j : Fin n) (v : Fin n -> Int)
    (hv : forall c, Membership.mem (compl (active X.transpose)) c ->
      (univ.sum fun k => X k c * v k) = 0) :
    (univ.sum fun k => proj X j k * v k) = (n:Int) * v j := by
  simp only [proj,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
    sum_mul,mul_assoc]
  rw [sum_comm]
  have h (c : Fin n) (hc : Membership.mem (compl (active X.transpose)) c) :
      (univ.sum fun k => X j c * (X k c * v k)) = 0 := by rw [<- mul_sum,hv c hc,mul_zero]
  rw [sum_eq_zero h,sub_zero]

theorem eval_row (X : Mat n) (i j : Fin n) :
    (univ.sum fun k => proj X j k * defect X i k) = (n:Int) * defect X i j := by
  apply eval_proj j (defect X i)
  intro c hc
  simp_rw [mul_comm (X _ c)]
  change (defect X * X) i c = 0
  rw [intertwine,Matrix.mul_apply]
  exact sum_eq_zero fun l _ => by rw [defect_comm X.transpose l c,inactive_zero hc,mul_zero]

theorem eval_sq (hx : IsSign X) (j : Fin n) :
    (univ.sum fun k => proj X j k ^ 2) = (n:Int) * ((active X.transpose).card:Int) := by
  rw [<- proj_self hx j]
  simp only [pow_two]
  apply eval_proj j (proj X j)
  intro c hc
  have hd (l : Fin n) : (univ.sum fun k => X k c * X k l) =
      if c = l then (n:Int) else 0 := by
    have h := inactive_zero hc l
    rw [defect_eq,sub_eq_zero] at h
    exact h
  simp only [proj,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
    mul_sum]
  rw [sum_comm]
  have h (l : Fin n) : (univ.sum fun k => X k c * (X j l * X k l)) =
      X j l * (if c = l then (n:Int) else 0) := by
    simp_rw [mul_left_comm (X _ c) (X j l)]
    rw [<- mul_sum,hd]
  simp only [h,mul_ite,mul_zero,sum_ite_eq,hc,ite_true,sub_self]

theorem Regular.project (r : Regular X s) (h : Membership.mem (neighbors X i) j) (k : Fin n) :
    defect X i j * proj X j k = ((active X.transpose).card:Int) * defect X i k := by
  let a : Int := (active X.transpose).card
  have hsq : defect X i j ^ 2 = 16 := by rw [<- sq_abs,r.entry i j h]; decide
  have hz : (univ.sum fun l => (defect X i j * proj X j l - a * defect X i l)^2) = 0 := by
    have e (l : Fin n) :
        (defect X i j * proj X j l - a * defect X i l)^2 =
        defect X i j ^ 2 * proj X j l ^ 2 -
        (2 * a * defect X i j) * (proj X j l * defect X i l) +
        a * (a * defect X i l ^ 2) := by ring
    simp only [e,sum_add_distrib,sum_sub_distrib,<- mul_sum,eval_sq r.sign,eval_row]
    have hm : a * (univ.sum fun l => defect X i l ^ 2) = 16 * (n:Int) := by
      rw [mul_comm]
      exact r.mass i (active_of_ne (memN.mp h))
    rw [hm]
    change _ * ((n:Int) * a) - _ + _ = _
    rw [hsq]
    linarith [congrArg (fun z : Int => a * (n:Int) * z) hsq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hz k (mem_univ k)))

theorem Regular.proj_support (r : Regular X s) (h : Membership.mem (neighbors X i) j) :
    Iff (Ne (proj X j k) 0) (Membership.mem (neighbors X i) k) := by
  have ha : Ne ((active X.transpose).card:Int) 0 := by
    rw [<- r.bal]
    have := card_pos.mpr (Exists.intro _ (active_of_ne (memN.mp h)))
    omega
  have he := congrArg (fun x : Int => Ne x 0) (r.project h k)
  have h1 := memN.mp h
  simp only [ne_eq] at h1 ha
  simpa only [ne_eq,mul_eq_zero,h1,ha,false_or,memN,eq_iff_iff] using he

theorem Regular.blocks (r : Regular X s) {l : Fin n}
    (h : Membership.mem (neighbors X i) j) (h' : Membership.mem (neighbors X l) j) :
    neighbors X i = neighbors X l := by
  ext k
  exact (r.proj_support h).symm.trans (r.proj_support h')

theorem Regular.edge (r : Regular X s) (h : Membership.mem (neighbors X i) j) :
    |dot X i j| = 4 := by
  have z : proj X i j = 0 := by
    by_contra hh
    exact memN.mp ((r.proj_support (symN h)).mp hh) (defect_self r.sign j)
  rw [dot_eq,z,zero_add,r.entry _ _ h]

theorem Regular.twins (r : Regular X s) (h : Membership.mem (neighbors X i) j)
    (g : Membership.mem (neighbors X i) k) : |dot X j k| = ((active X.transpose).card:Int) := by
  have z : defect X j k = 0 := by
    by_contra hh
    have e := r.blocks g (memN.mpr hh)
    rw [e] at h
    exact memN.mp h (defect_self r.sign j)
  have he := congrArg abs (r.project h k)
  rw [abs_mul,abs_mul,r.entry _ _ h,r.entry _ _ g,abs_of_nonneg (Int.natCast_nonneg _)] at he
  rw [dot_eq,z,add_zero]
  omega

theorem Regular.outside (r : Regular X s) (h : Membership.mem (neighbors X i) j)
    (hk : Not (Membership.mem (neighbors X i) k)) (hl : Not (Membership.mem (neighbors X j) k)) :
    dot X i k = 0 := by
  have z : proj X i k = 0 := by
    by_contra hh
    exact hl ((r.proj_support (symN h)).mp hh)
  have z' : defect X i k = 0 := by
    by_contra hh
    exact hk (memN.mpr hh)
  rw [dot_eq,z,z',zero_add]

end NearMiss.Levels
