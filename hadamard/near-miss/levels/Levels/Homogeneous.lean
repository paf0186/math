module

public import Levels.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs

/-! The only degree larger than one occurs at order eight (for n >= 8). -/
@[expose] public section
namespace NearMiss.Levels
open Finset Cutoff
variable {n s : Nat} {X : Mat n} {i j k : Fin n}

def pairBlock (X : Mat n) (i j : Fin n) := max (neighbors X i) (neighbors X j)

theorem Regular.pair_size (r : Regular X s) (h : Membership.mem (neighbors X i) j) :
    (pairBlock X i j).card = 2*s := by
  have hd : Disjoint (neighbors X i) (neighbors X j) := by
    apply disjoint_left.mpr
    intro k hi hj
    have e := r.blocks hi hj
    rw [e] at h
    exact memN.mp h (defect_self r.sign j)
  unfold pairBlock
  rw [card_union_of_disjoint hd,r.degree i (subA X j (symN h)),r.degree j (subA X i h),two_mul]

theorem Regular.orth (r : Regular X s) (h : Membership.mem (neighbors X i) j)
    (hk : Not (Membership.mem (pairBlock X i j) k)) :
    And (dot X i k = 0) (dot X j k = 0) := by
  have hh := not_or.mp (mt mem_union.mpr hk)
  exact And.intro (r.outside h hh.1 hh.2) (r.outside (symN h) hh.2 hh.1)

theorem unrelated (X : Mat n) (a : Finset (Fin n)) (ha : a.card < (active X).card) :
    Exists fun k => And (Membership.mem (active X) k) (Not (Membership.mem a k)) := by
  by_contra h
  have hs : active X <= a := by
    intro k hk
    by_contra he
    exact h (Exists.intro k (And.intro hk he))
  exact ha.not_ge (card_le_card hs)

theorem four_groups (r : Regular X s) (t : Regular X.transpose s)
    (h : Membership.mem (neighbors X i) j) (ha : 2*s < (active X).card) :
    s <= 1 := by
  have hi := subA X j (symN h)
  have hj := subA X i h
  cases unrelated X (pairBlock X i j) (by rw [r.pair_size h]; exact ha) with | intro k hk =>
    have hz := r.orth h hk.2
    have hd := triangle_dvd r t hi hj hk.1
    rw [hz.1,hz.2,add_zero,add_zero] at hd
    have ha4 : Dvd.dvd (4*(s:Int)) ((active X).card:Int) := by
      by_cases h4 : (active X).card <= 4*s
      . have hh := pair_dvd r t hi hk.1
        rw [hz.1,add_zero] at hh
        have h2 := dvd_sub hh (dvd_refl _)
        have h3 := Int.le_of_dvd (by omega) h2
        exact dvd_of_eq (by omega)
      cases memA.mp hk.1 with | intro l hl =>
        have hb : (max (pairBlock X i j) (pairBlock X k l)).card < (active X).card := by
          have hh := card_union_le (pairBlock X i j) (pairBlock X k l)
          rw [r.pair_size h,r.pair_size hl] at hh
          omega
        cases unrelated X _ hb with | intro m hm =>
          have hu := not_or.mp (mt mem_union.mpr hm.2)
          have ht := triangle_dvd r t hi hk.1 hm.1
          rw [hz.1,(r.orth h hu.1).1,(r.orth hl hu.2).1,add_zero,add_zero,add_zero] at ht
          exact ht
    have hdot := dvd_sub hd ha4
    rw [add_sub_cancel_left] at hdot
    have h4 : Dvd.dvd (4*(s:Int)) 4 := by
      have hh := (dvd_abs _ _).mpr hdot
      rwa [r.edge h] at hh
    have := Int.le_of_dvd (by decide) h4
    omega

theorem degree_one_or_eight (r : Regular X s) (t : Regular X.transpose s) (hn : 8 <= n) :
    Or (s = 1) (And (n = 8) (And (s = 2) ((active X).card = 4))) := by
  have hn' := r.size
  have hpos : 0 < s := by
    by_contra hz
    rw [show s = 0 by omega,zero_mul] at hn'
    omega
  have hact : (active X).Nonempty := by
    apply card_pos.mp
    by_contra hz
    rw [show (active X).card = 0 by omega,mul_zero] at hn'
    omega
  cases hact with | intro i hi =>
    cases memA.mp hi with | intro j hj =>
      by_cases ha : 2*s < (active X).card
      . have := four_groups r t hj ha
        omega
      have hsub : pairBlock X i j <= active X := union_subset (subA X i) (subA X j)
      have hb := card_le_card hsub
      rw [r.pair_size hj] at hb
      have h2 : ((active X).card:Int) = 2*(s:Int) := by omega
      have hd := pair_dvd r t hi (subA X i hj)
      rw [h2,dvd_add_right (dvd_refl _)] at hd
      have hh := (dvd_abs _ _).mpr hd
      rw [r.edge hj] at hh
      have := Int.le_of_dvd (by decide) hh
      by_cases he : s = 1
      . exact Or.inl he
      have hs : s = 2 := by omega
      rw [hs] at hn'
      omega

/-- Exactly one off-diagonal nonzero of magnitude four in every row. -/
def Perfect (X : Mat n) : Prop :=
  forall i, Exists fun j => And (Ne i j) (And (|defect X i j| = 4)
    (forall k, Ne k j -> defect X i k = 0))

theorem Regular.perfect (r : Regular X 1) : Perfect X := by
  have he : active X = univ := eq_univ_of_card _ (by
    rw [Fintype.card_fin]
    simpa using r.size)
  intro i
  have hi : Membership.mem (active X) i := by rw [he]; exact mem_univ i
  cases card_eq_one.mp (r.degree i hi) with | intro j hj =>
    have hm : Membership.mem (neighbors X i) j := by simp [hj]
    refine Exists.intro j (And.intro ?_ (And.intro (r.entry i j hm) ?_))
    . intro h
      exact memN.mp hm (by rw [h,defect_self r.sign])
    intro k hk
    by_contra hne
    have hk' := memN.mpr hne
    simp [hj,hk] at hk'

theorem homogeneous_boundary (hx : IsSign X) (hn : 12 <= n) (he : E X = 16 * (n:Int))
    (hr : homogeneous X) (hc : homogeneous X.transpose) :
    And (Perfect X) (Perfect X.transpose) := by
  cases regular_both hx hr hc (by omega) he with | intro s hs =>
    have h : s = 1 := by have := degree_one_or_eight hs.1 hs.2 (by omega); omega
    subst s
    exact And.intro hs.1.perfect hs.2.perfect

end NearMiss.Levels
