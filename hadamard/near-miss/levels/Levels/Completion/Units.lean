module

public import Levels.Completion.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unit vectors parametrize all orthogonal additions when q is even. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
variable {q : Nat} {c d x y : Vec q}

theorem odd_dot (e : dotProduct c c % 2 = 1) (h : forall i, x i % 2 = 1) :
    dotProduct c x % 2 = 1 := by
  have hd : Dvd.dvd 2 (dotProduct c x - dotProduct c c) := by
    unfold dotProduct
    rw [<- sum_sub_distrib]
    apply dvd_sum
    intro i _
    have a : Or (c i % 2 = 0) (c i % 2 = 1) := by omega
    have b : (c i * x i) % 2 = (c i * c i) % 2 := by
      rw [Int.mul_emod,Int.mul_emod (c i) (c i),h i]
      rcases a with a|a <;> simp [a]
    omega
  omega

theorem odd_min {I : Type} [Fintype I] {w : I -> Int}
    (ho : forall i, w i % 2 = 1) (he : dotProduct w w = (Fintype.card I : Int)) :
    Signs w := by
  have hp (i : I) : 0 <= w i * w i - 1 := by
    have hi := ho i
    rcases (show Or (w i <= -1) (1 <= w i) by omega) with h|h <;> nlinarith
  have e : univ.sum (fun i => w i * w i - 1) = 0 := by
    rw [sum_sub_distrib,show univ.sum (fun i => w i * w i) = _ from he]
    simp
  intro i
  exact sign_sq.mpr (sub_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp e i (mem_univ i)))

theorem dot_pos (h : Ne c 0) : 0 < dotProduct c c := by
  have hn (i) := mul_self_nonneg (c i)
  have h0 : 0 <= dotProduct c c := sum_nonneg (fun i _ => hn i)
  apply lt_of_le_of_ne h0
  intro he
  exact h (funext fun i => mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp he.symm i (mem_univ i)))

namespace Pair
variable (p : Pair q)

theorem odd_join (eq : q % 2 = 0) (h : p.Rel c d) (u : dotProduct c c = a q) :
    forall i, join c d i % 2 = 1 := by
  have ha : a q % 2 = 1 := by unfold a; omega
  have oddU (i) : p.U.mulVec (c+d) i % 2 = 1 := by
    have hh : p.V.mulVec c i = -p.U.mulVec d i := congrFun h i
    have e : p.U.mulVec (c+d) i = dotProduct c (p.U i - p.V i) := by
      rw [mulVec_add,Pi.add_apply,dotProduct_sub,dotProduct_comm c,
        dotProduct_comm c (p.V i)]
      change p.U.mulVec c i + p.U.mulVec d i = p.U.mulVec c i - p.V.mulVec c i
      omega
    rw [e]
    apply odd_dot (by rw [u,ha])
    intro j
    have s : Sign (p.V i j + p.U i j) := p.signs i (.inl j)
    unfold Sign at s
    rw [Pi.sub_apply]
    omega
  have hu := p.low.dual (ne_of_gt p.apos)
  have odd (i) : (c i + d i) % 2 = 1 := by
    have ec : dotProduct (p.U.transpose i) (p.U.transpose i) = a q :=
      (gram_dot.mp hu i i).trans (ite_eq_left rfl)
    have h1 := odd_dot (by rw [ec,ha] : dotProduct (p.U.transpose i) (p.U.transpose i) % 2 = 1) oddU
    change p.U.transpose.mulVec (p.U.mulVec (c+d)) i % 2 = 1 at h1
    unfold Gram at hu
    rw [transpose_transpose] at hu
    rw [mulVec_mulVec,hu,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,
      Int.mul_emod,ha,one_mul,Int.emod_emod,Pi.add_apply] at h1
    exact h1
  rintro (i|i)
  . exact odd i
  change (c i - d i) % 2 = 1
  have := odd i
  omega

theorem unit_sign (eq : q % 2 = 0) (h : p.Rel c d) (u : dotProduct c c = a q) :
    Signs (join c d) := by
  have hd := p.balance h h
  rw [u, mul_comm (b q)] at hd
  have hde := cancel p.apos hd
  apply odd_min (p.odd_join eq h u)
  rw [join_dot,u,<- hde,Fintype.card_sum,Fintype.card_fin]
  unfold a b
  omega

def Addition (w : Word q) :=
  And (Signs w) (forall i, dotProduct (p.keep i) w = 0)

theorem addition_iff (eq : q % 2 = 0) {w : Word q} :
    Iff (p.Addition w) (Exists fun c => Exists fun d =>
      And (w = join c d) (And (p.UnitLine c) (p.Rel c d))) := by
  constructor
  . intro h
    cases split_word h.1
    rename_i c hc
    cases hc
    rename_i d hd
    subst w
    have r := p.cross.mpr h.2
    exact Exists.intro c (Exists.intro d (And.intro rfl (And.intro
      (And.intro (p.mem.mpr (Exists.intro d r)) (p.weights r h.1).1) r)))
  intro h
  cases h
  rename_i c hc
  cases hc
  rename_i d hd
  rw [hd.1]
  exact And.intro (p.unit_sign eq hd.2.2 hd.2.1.2) (p.cross.mp hd.2.2)

theorem orth_of_dvd {a : Int} (ha : 0 < a) (hc : dotProduct c c = a)
    (hx : dotProduct x x = a) (hd : Dvd.dvd a (dotProduct c x))
    (hne : Ne c x) (hneg : Ne c (-x)) : dotProduct c x = 0 := by
  have h1 := dot_pos (sub_ne_zero.mpr hne)
  have h2 := dot_pos (sub_ne_zero.mpr hneg)
  rw [sub_neg_eq_add] at h2
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hc,hx,dotProduct_comm x c] at h1
  rw [add_dotProduct,dotProduct_add,dotProduct_add,hc,hx,dotProduct_comm x c] at h2
  cases hd
  rename_i k hk
  rcases (show Or (k <= -1) (Or (k = 0) (1 <= k)) by omega) with h|h|h
  . nlinarith
  . rw [hk,h,mul_zero]
  nlinarith

theorem orth (eq : q % 2 = 0) (u : p.UnitLine c) (v : p.UnitLine x)
    (hne : Ne c x) (hneg : Ne c (-x)) : dotProduct c x = 0 := by
  exact orth_of_dvd p.apos u.2 v.2 (p.integral eq u.1 v.1) hne hneg

end Pair
end NearMiss.Levels.Completion
