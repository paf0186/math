module

public import Levels.Completion.Moves
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Modulo a prime at least five, any three rows of the odd weight
matrix are independent. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Pair
open Matrix Finset
variable {q : Nat} (p : Pair q) {i j k : Idx q}

theorem separate (eq : q % 2 = 0) (hne : Ne i j) :
    Exists fun l => And (Sign (p.U i l)) (p.U j l = 0) := by
  by_contra! no
  have each (l) : Dvd.dvd 2 (p.U i l * p.U i l - p.U i l * p.U j l) := by
    rcases (ternary (p.signs i) l).2 with a|a
    . simp [a]
    have b := ((ternary (p.signs j) l).2.resolve_left (no l a))
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> decide
  have d := dvd_sum (s := univ) fun l _ => each l
  rw [sum_sub_distrib] at d
  change Dvd.dvd 2 (dotProduct (p.U i) (p.U i) - dotProduct (p.U i) (p.U j)) at d
  rw [gram_dot.mp p.low,gram_dot.mp p.low,ite_eq_left rfl,ite_eq_right hne] at d
  unfold a at d
  omega

theorem ratio {x y r v l : Int} (h : Dvd.dvd l (r*x + v*y)) (hr : Sign r)
    (hv : Or (v = 0) (Sign v)) (hx : Not (Dvd.dvd l x)) :
    Exists fun t : Int => And (Sign t) (Dvd.dvd l (y - t*x)) := by
  rcases hv with hv|hv
  . rcases hr with hr|hr <;> simp [hr,hv,hx] at h
  rcases hr with hr|hr <;> rcases hv with hv|hv
  . exact Exists.intro (-1) (And.intro (Or.inr rfl) (by convert h using 1; rw [hr,hv]; ring))
  . exact Exists.intro 1 (And.intro (Or.inl rfl)
      (by convert dvd_neg.mpr h using 1; rw [hr,hv]; ring))
  . exact Exists.intro 1 (And.intro (Or.inl rfl) (by convert h using 1; rw [hr,hv]; ring))
  exact Exists.intro (-1) (And.intro (Or.inr rfl)
    (by convert dvd_neg.mpr h using 1; rw [hr,hv]; ring))

theorem three_independent (eq : q % 2 = 0) (hij : Ne i j) (hik : Ne i k)
    {l : Nat} (hl : l.Prime) (large : 5 <= l) {x y z : Int}
    (rel : forall t, Dvd.dvd (l:Int) (p.U i t*x + (p.U j t*y + p.U k t*z))) :
    Dvd.dvd (l:Int) x := by
  by_contra hx
  cases p.separate eq hik
  rename_i t holdt
  cases holdt
  rename_i ht ht'
  cases p.separate eq hij
  rename_i u holdu
  cases holdu
  rename_i hu hu'
  have d := rel t
  rw [ht',zero_mul,add_zero] at d
  have e := rel u
  rw [hu',zero_mul,zero_add] at e
  cases ratio d ht (ternary (p.signs j) t).2 hx
  rename_i v holdv
  cases holdv
  rename_i hv dv
  cases ratio e hu (ternary (p.signs k) u).2 hx
  rename_i w holdw
  cases holdw
  rename_i hw dw
  have van (a) : (p.U i a + p.U j a*v + p.U k a*w) = 0 := by
    have f : Dvd.dvd (l:Int) ((p.U i a + p.U j a*v + p.U k a*w)*x) := by
      convert dvd_sub (dvd_sub (rel a) (dvd_mul_of_dvd_right dv (p.U j a)))
        (dvd_mul_of_dvd_right dw (p.U k a)) using 1
      ring
    rw [Int.natCast_dvd, Int.natAbs_mul, hl.dvd_mul] at f
    have g := f.resolve_right (mt Int.natCast_dvd.mpr hx)
    have bnd (r : Idx q) : And (-1 <= p.U r a) (p.U r a <= 1) := by
      rcases (ternary (p.signs r) a).2 with h|h|h <;> omega
    have r1 := bnd i
    have r2 := bnd j
    have r3 := bnd k
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.natCast_dvd.mpr g)
    rcases hv with hv|hv <;> rcases hw with hw|hw <;> rw [hv,hw] <;>
      simp only [mul_neg,mul_one] <;> omega
  have dot := congrArg (fun f => dotProduct (p.U i) f)
    (show p.U i + HSMul.hSMul v (p.U j) + HSMul.hSMul w (p.U k) = 0 by
      funext r
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mul_comm v, mul_comm w] using van r)
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero,gram_dot.mp p.low,
    ite_eq_right hij,ite_eq_right hik,mul_zero,add_zero] at dot
  exact (ne_of_gt p.apos) dot

theorem small_independent (eq : q % 2 = 0) (J : Finset (Idx q)) (few : J.card <= 3)
    {l : Nat} (hl : l.Prime) (large : J.card = 3 -> 5 <= l) : Independent p.U J l := by
  intro z hz i hi
  have rem : (J.erase i).card <= 2 := by rw [card_erase_of_mem hi]; omega
  have h (t) := hz t
  simp only [<- add_sum_erase _ _ hi] at h
  rcases (show Or ((J.erase i).card = 0) (Or ((J.erase i).card = 1)
    ((J.erase i).card = 2)) by omega) with a|a|a
  . rw [card_eq_zero.mp a] at h
    simp only [sum_empty, add_zero] at h
    have e := (gram_dot.mp p.low i i).trans (ite_eq_left rfl)
    by_contra bad
    have v : p.U i = 0 := by
      funext t
      rcases (ternary (p.signs i) t).2 with r|r|r
      . exact r
      all_goals have := h t; simp [r,bad] at this
    rw [v,zero_dotProduct] at e
    exact (ne_of_gt p.apos) e.symm
  . cases card_eq_one.mp a
    rename_i j hj
    have ne : Ne i j := Ne.symm (ne_of_mem_erase (by rw [hj]; simp : Membership.mem (J.erase i) j))
    cases p.separate eq ne
    rename_i t holdt
    cases holdt
    rename_i ht ht'
    have e := h t
    rcases ht with ht|ht <;> simpa [hj,ht,ht'] using e
  have hl3 := large (by rw [card_erase_of_mem hi] at a; omega)
  cases card_eq_two.mp a
  rename_i j holdj
  cases holdj
  rename_i k holdk
  cases holdk
  rename_i hjk he
  have n1 := ne_of_mem_erase (by rw [he]; simp : Membership.mem (J.erase i) j)
  have n2 := ne_of_mem_erase (by rw [he]; simp : Membership.mem (J.erase i) k)
  apply p.three_independent eq (Ne.symm n1) (Ne.symm n2) hl hl3 (y := z j) (z := z k)
  intro t
  simpa [he,hjk] using h t

theorem two_moves (eq : q % 2 = 0)
    {c : Vec q} (h : p.UnitLine c) (J : Finset (Idx q)) (few : J.card <= 2) :
    Iff ((p.pick (turn J)).UnitLine c)
      (forall i, Membership.mem J i -> (p.pick (turn {i})).UnitLine c) := by
  apply p.joint_iff_one eq h
  intro l hl _
  exact p.small_independent eq J (by omega) hl (by omega)

theorem three_moves (eq : q % 2 = 0) (h3 : Not (Dvd.dvd 3 (q-1)))
    {c : Vec q} (h : p.UnitLine c) (J : Finset (Idx q)) (few : J.card <= 3) :
    Iff ((p.pick (turn J)).UnitLine c)
      (forall i, Membership.mem J i -> (p.pick (turn {i})).UnitLine c) := by
  apply p.joint_iff_one eq h
  intro l hl hd
  apply p.small_independent eq J few hl
  intro _
  have := hl.two_le
  have := p.order
  by_contra small
  rcases (show Or (l = 2) (Or (l = 3) (l = 4)) by omega) with e|e|e <;> subst l
  . omega
  . contradiction
  exact (by decide : Not (Nat.Prime 4)) hl

end NearMiss.Levels.Completion.Pair
