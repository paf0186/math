module

public import NearMiss.CutoffDefs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Improvement when two exceptional rows meet all the others at magnitude two. -/
public section
namespace NearMiss.Cutoff

open Finset
variable {n : Nat} {X : Mat n} {s : Finset (Fin n)}

private theorem compl_size (hs : s.card = 2) :
    (((compl s).card : Nat) : Int) = (n : Int) - 2 := by
  have h := card_le_univ s
  rw [card_compl, Fintype.card_fin, hs]
  rw [Fintype.card_fin, hs] at h
  omega

private theorem split_total (f : Fin n -> Int) (s : Finset (Fin n))
    (a b : Int) (ha : forall i, Membership.mem s i -> f i = a)
    (hb : forall i, Not (Membership.mem s i) -> f i = b) :
    univ.sum f = (s.card : Int)*a + ((compl s).card : Int)*b := by
  rw [<- sum_add_sum_compl s]
  rw [sum_congr rfl (g := fun _ => a) ha,
    sum_congr (show compl s = compl s from rfl) (f := f) (g := fun _ => b) (fun i hi => hb i (mem_compl.mp hi))]
  simp only [sum_const, nsmul_eq_mul]

private theorem row_total (hs : pairSide X s) (i : Fin n) :
    (univ.sum fun j => defect X i j ^ 2) =
      if Membership.mem s i then 4*((n : Int)-2) else 8 := by
  have hv (j : Fin n) : defect X i j ^ 2 =
      (if Iff (Membership.mem s i) (Membership.mem s j) then (0 : Int) else 2) ^ 2 := by
    rw [<- sq_abs (defect X i j), hs.2]
  simp_rw [hv]
  by_cases hi : Membership.mem s i
  case pos =>
    rw [ite_eq_left hi,split_total _ s 0 4 (by intro j hj; simp [hi,hj])
      (by intro j hj; simp [hi,hj]),compl_size hs.1]
    ring
  case neg =>
    rw [ite_eq_right hi,split_total _ s 4 0 (by intro j hj; simp [hi,hj])
      (by intro j hj; simp [hi,hj]), hs.1]
    simp

theorem pair_energy (hx : IsSign X) (hs : pairSide X s) :
    E X = 16*((n : Int)-2) := by
  rw [E_defect hx]
  simp_rw [row_total hs]
  rw [split_total _ s (4*((n : Int)-2)) 8 (by intro i hi; simp [hi])
    (by intro i hi; simp [hi]),compl_size hs.1,hs.1]
  push_cast
  ring

private theorem third (hs : pairSide X s) (i : Fin n) :
    (defect X * defect X * (defect X).transpose) i i = 0 := by
  have z (a b : Fin n) (h : Iff (Membership.mem s a) (Membership.mem s b)) :
      defect X a b = 0 := abs_eq_zero.mp (by rw [hs.2, ite_eq_left h])
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro k _
  by_cases h : Iff (Membership.mem s i) (Membership.mem s j)
  case pos => rw [z i j h,mul_zero]
  by_cases g : Iff (Membership.mem s i) (Membership.mem s k)
  case pos => rw [z i k g,zero_mul,zero_mul]
  have u : Iff (Membership.mem s k) (Membership.mem s j) := by
    by_cases hi : Membership.mem s i <;> simp [hi] at h g <;> simp [h,g]
  rw [z k j u,mul_zero,zero_mul]

theorem intertwine (X : Mat n) : defect X * X = X * defect X.transpose := by
  unfold defect
  rw [Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem score_first (hx : IsSign X) (i : Fin n) :
    univ.sum (score X i) = univ.sum (fun j => defect X i j ^ 2) := by
  have id : defect X * X * X.transpose =
      defect X * defect X + HSMul.hSMul (n : Int) (defect X) := by
    have g : X * X.transpose = defect X + HSMul.hSMul (n : Int) (1 : Mat n) :=
      (sub_add_cancel _ _).symm
    rw [Matrix.mul_assoc,g,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
  have h : (defect X * X * X.transpose) i i = (defect X * defect X) i i := by
    rw [id,Matrix.add_apply,Matrix.smul_apply,defect_self hx,smul_zero,add_zero]
  rw [Matrix.mul_apply,Matrix.mul_apply] at h
  calc
    _ = _ := (sum_congr rfl (fun j _ => mul_comm (X i j) ((defect X * X) i j))).trans h
    _ = _ := sum_congr rfl fun j _ => by rw [defect_comm X j i,pow_two]

private theorem score_second (hx : IsSign X) (hs : pairSide X s) (i : Fin n) :
    (univ.sum fun j => score X i j ^ 2) =
      (n : Int) * univ.sum (fun j => defect X i j ^ 2) := by
  have g : X * X.transpose = defect X + HSMul.hSMul (n : Int) (1 : Mat n) :=
    (sub_add_cancel _ _).symm
  let B := defect X * X
  have id : (B * B.transpose) i i =
      (n : Int) * (defect X * (defect X).transpose) i i := by
    unfold B
    rw [Matrix.transpose_mul, <- Matrix.mul_assoc, Matrix.mul_assoc (defect X) X,
      g, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul,
      Matrix.add_apply,third hs,zero_add,Matrix.smul_apply,smul_eq_mul]
  have unit (j : Fin n) : X i j ^ 2 = 1 := by
    rcases hx i j with h|h <;> simp [h]
  simp only [score,mul_pow,unit,one_mul]
  simp only [pow_two]
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,B] using id

theorem score_moments (hx : IsSign X) (hs : pairSide X s)
    {i : Fin n} (hi : Membership.mem s i) :
    And (univ.sum (score X i) = 4*((n : Int)-2))
      ((univ.sum fun j => score X i j ^ 2) = 4*(n : Int)*((n : Int)-2)) := by
  rw [score_first hx,score_second hx hs,row_total hs,ite_eq_left hi]
  exact And.intro rfl (by ring)

theorem abs_score_le (hx : IsSign X) (i j : Fin n) :
    |score X i j| <= univ.sum fun k => |defect X.transpose j k| := by
  have hunit (a b : Fin n) : |X a b| = 1 := by
    rcases hx a b with h|h <;> simp [h]
  rw [score,intertwine,abs_mul,hunit,one_mul,Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [abs_mul,hunit,one_mul,defect_comm]

theorem four_abs {z : Int} (hz : Dvd.dvd 4 z) : 4*|z| <= z^2 := by
  cases hz with | intro a e =>
    rw [e,abs_mul]
    have h : |a| <= a^2 := by
      by_cases ha : a = 0
      case pos => simp [ha]
      have h1 : 1 <= |a| := by have := abs_pos.mpr ha; omega
      nlinarith [sq_abs a]
    norm_num
    linarith

theorem row_abs (hh : homogeneous X) (j : Fin n) :
    4*(univ.sum fun k => |defect X j k|) <= univ.sum fun k => defect X j k ^ 2 := by
  rw [mul_sum]
  exact sum_le_sum fun k _ => four_abs (hh j k)

private theorem homogeneous_score (hx : IsSign X) (hs : pairSide X s)
    (hh : homogeneous X.transpose) {i : Fin n} (hi : Membership.mem s i)
    (hn : 12 <= n) : Exists fun j => (n : Int) <= score X i j := by
  have h := score_moments hx hs hi
  have eq : E X.transpose = 16 * ((n : Int)-2) := (E_transpose hx).trans (pair_energy hx hs)
  rw [E_defect hx.transpose] at eq
  have ht : 4 * (univ.sum fun j => |score X i j|) <= 16*((n : Int)-2) := by
    rw [<- eq,mul_sum]
    apply sum_le_sum
    intro j _
    exact (mul_le_mul_of_nonneg_left (abs_score_le hx i j) (by decide : (0:Int) <= 4)).trans
      (row_abs hh j)
  have hz : (univ.sum fun j => |score X i j| - score X i j) = 0 := by
    apply le_antisymm
    . rw [sum_sub_distrib,h.1]; omega
    . exact sum_nonneg fun j _ => sub_nonneg.mpr (le_abs_self _)
  have hz' := (sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (le_abs_self (score X i j)))).mp hz
  by_contra hc
  have sq : (univ.sum fun j => score X i j ^ 2) <=
      ((n : Int)-1)*univ.sum (score X i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have hi' : score X i j < (n:Int) := lt_of_not_ge (fun h => hc (Exists.intro j h))
    have hp : 0 <= score X i j := by
      have := hz' j (mem_univ j)
      have := abs_nonneg (score X i j)
      omega
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by omega) hp
  rw [h.1,h.2] at sq
  nlinarith

private theorem mixed_score (hx : IsSign X) (hs : pairSide X s)
    {t : Finset (Fin n)} (ht : pairSide X.transpose t)
    {i : Fin n} (hi : Membership.mem s i) (hn : 12 <= n) :
    Exists fun j => (n : Int) <= score X i j := by
  have h := score_moments hx hs hi
  have out (j : Fin n) (hj : Membership.mem (compl t) j) : |score X i j| <= 4 := by
    apply (abs_score_le hx i j).trans
    rw [split_total _ t 2 0 (by intro k hk; simp [ht.2,mem_compl.mp hj,hk])
      (by intro k hk; simp [ht.2,mem_compl.mp hj,hk]),ht.1]
    simp
  have lin : (compl t).sum (score X i) <= 4 * ((n : Int)-2) := by
    have he : (compl t).sum (fun _ => (4:Int)) = 4 * ((n : Int)-2) := by
      rw [sum_const,nsmul_eq_mul,compl_size ht.1,mul_comm]
    rw [<- he]
    exact sum_le_sum fun j hj => (le_abs_self _).trans (out j hj)
  have quad : ((compl t).sum fun j => score X i j ^ 2) <= 16 * ((n : Int)-2) := by
    have he : (compl t).sum (fun _ => (16:Int)) = 16 * ((n : Int)-2) := by
      rw [sum_const,nsmul_eq_mul,compl_size ht.1,mul_comm]
    rw [<- he]
    apply sum_le_sum
    intro j hj
    nlinarith [out j hj, abs_nonneg (score X i j),sq_abs (score X i j)]
  have a := h.1
  have b := h.2
  rw [<- sum_add_sum_compl t] at a b
  by_contra hc
  have cap (j : Fin n) : score X i j <= (n:Int)-1 := by
    have : score X i j < (n:Int) := lt_of_not_ge (fun h => hc (Exists.intro j h))
    omega
  have nt := ht.1
  rw [card_eq_two] at nt
  cases nt with
  | intro j hj =>
    cases hj with
    | intro k hk =>
      have p : 0 <= t.sum (score X i) := by linarith only [a,lin]
      have u : (t.sum fun j => score X i j ^ 2) <= 2*((n:Int)-1)^2 := by
        rw [hk.2,sum_pair hk.1] at p
        rw [hk.2,sum_pair hk.1]
        have hj' := cap j
        have hk' := cap k
        have hjl : -((n:Int)-1) <= score X i j := by omega
        have hkl : -((n:Int)-1) <= score X i k := by omega
        nlinarith [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hjl),
          mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hkl)]
      have h12 : (12:Int) <= n := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr h12)]

theorem double_improvement (hx : IsSign X) (hd : doubleCase X)
    (hn : 12 <= n) (mark : MarkFlip) :
    And (E X = 16*((n : Int)-2)) (Exists fun i => Exists fun j => E (flip X i j) < E X) := by
  cases hd.1 with
  | intro s hs =>
    refine And.intro (pair_energy hx hs) ?_
    have ne : s.Nonempty := card_pos.mp (by rw [hs.1]; decide)
    cases ne with
    | intro i hi =>
      have score_ge : Exists fun j => (n:Int) <= score X i j := by
        rcases hd.2 with hh|hh
        . exact homogeneous_score hx hs hh hi hn
        . cases hh with
          | intro t ht => exact mixed_score hx hs ht hi hn
      cases score_ge with
      | intro j hj =>
        refine Exists.intro i (Exists.intro j ?_)
        rw [mark X hx]
        omega

end NearMiss.Cutoff
