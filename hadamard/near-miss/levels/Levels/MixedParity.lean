module

public import Levels.MixedMoments
import Mathlib.Tactic.Ring

/-! The parity of a scaled score determines how many majority columns can
carry a nonzero score. -/
@[expose] public section

namespace Levels.Mixed

open NearMiss NearMiss.Cutoff Finset

variable {n : Nat} {X : Mat n} {i k a b : Fin n} {t : Finset (Fin n)}

private def bit (x : Int) : Int := if x = -1 then 1 else 0

private theorem weight_eq (j : Fin n) :
    weight X.transpose j = (univ.sum (fun l => bit (X l j))) := rfl

private theorem weight_dot_mod (hx : IsSign X) (h4 : (Dvd.dvd 4 n)) (j c : Fin n) :
    (Dvd.dvd 4 (defect X j c + 2 * weight X j + 2 * weight X c)) := by
  have h : (Dvd.dvd 4 (univ.sum (fun l => (X j l * X c l - 1 + 2 * bit (X j l) + 2 * bit (X c l))))) := by
    apply dvd_sum
    intro l _
    rcases hx j l with u | u <;> rcases hx c l with v | v <;> rw [u,v] <;> decide
  simp only [sum_add_distrib, sum_sub_distrib, <- mul_sum, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, mul_one] at h
  change (Dvd.dvd 4 (rowDot X j c - (n : Int) + 2 * weight X j + 2 * weight X c)) at h
  have hn : (Dvd.dvd (4 : Int) (n : Int)) := by exact_mod_cast h4
  rw [defect_eq]
  split <;> omega

def agree (X : Mat n) (i k : Fin n) (e : Int) (j : Fin n) : Int :=
  if X i j * X k j = e then 1 else 0

theorem agree_sum (hx : IsSign X) (hik : (Ne i k)) {e : Int} (he : (Or (e = 1) (e = -1))) :
    2 * (univ.sum (fun j => agree X i k e j)) = (n : Int) + e * defect X i k := by
  rw [mul_sum, defect_eq, ite_eq_right hik, rowDot, sub_zero, mul_sum]
  have one (j : Fin n) : 2 * agree X i k e j = 1 + e * (X i j * X k j) := by
    rcases he with rfl | rfl <;> rcases hx i j with u | u <;> rcases hx k j with v | v <;>
      rw [agree,u,v] <;> decide
  simp [one, sum_add_distrib]

theorem PairShape.score_parity (hx : IsSign X) (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (hik : (Ne i k)) (h4 : (Dvd.dvd 4 n)) (ht : Partition X.transpose t) (htc : t.card = 2)
    (_hn : 12 <= n) :
    (Exists fun (e : Int) => (And (Or (e = 1) (e = -1)) (forall j, scaled X i j % 2 =
        if (Membership.mem t j) then 1 - agree X i k e j else agree X i k e j))) := by
  have witness : (compl t).Nonempty := card_pos.mp (by
    have := card_compl_pair htc
    omega)
  cases witness
  rename_i c hc
  let S := (compl ({i,k} : Finset (Fin n)))
  let C := defect X i k + (S.sum (fun l => defect X i l))
  have hw : (Dvd.dvd 4 (defect X i k)) := by
    have h := hs.inner hik
    split at h <;> rcases abs_choice (defect X i k) with e | e <;> omega
  have wc (j : Fin n) :
      weight X.transpose j % 2 =
        (weight X.transpose c + if (Membership.mem t j) then 1 else 0) % 2 := by
    have hp := ht.dots j c
    have h := weight_dot_mod hx.transpose h4 j c
    unfold base at hp
    by_cases hj : (Membership.mem t j) <;> (simp [hj, mem_compl.mp hc] at hp; simp [hj]) <;> omega
  have hm (j : Fin n) : scaled X i j % 2 =
      (C / 4 + bit (X i j) + bit (X k j) - weight X.transpose j) % 2 := by
    have hb : (S.sum (fun l => bit (X l j))) =
        weight X.transpose j - bit (X i j) - bit (X k j) := by
      rw [weight_eq, <- sum_add_sum_compl ({i,k} : Finset (Fin n)), sum_pair hik]
      unfold S
      ring
    have hterm : (Dvd.dvd 8 (S.sum (fun l => (defect X i l * X l j - defect X i l + 4 * bit (X l j))))) := by
      apply dvd_sum
      intro l hl
      rcases (hs.cross_pm hl).1 with e | e <;> rcases hx l j with f | f <;> rw [e,f] <;> decide
    rw [sum_add_distrib, sum_sub_distrib, <- mul_sum, hb] at hterm
    have hinner : (Dvd.dvd 8 (defect X i k * X k j - defect X i k)) := by
      rcases hx k j with e | e <;> rw [e] <;> omega
    have hsc := hs.scaled_eq hx hik h4 j
    rw [PairShape.row_formula hx hik] at hsc
    change 4 * scaled X i j = X i j *
      (defect X i k * X k j + (S.sum (fun l => defect X i l * X l j))) at hsc
    unfold C
    rcases hx i j with e | e <;> rw [e] at hsc <;> omega
  let r := (C / 4 - weight X.transpose c) % 2
  refine Exists.intro (if r = 0 then -1 else 1) (And.intro ?_ ?_)
  . split <;> simp
  intro j
  have h := hm j
  have p := wc j
  by_cases hr : r = 0
  . rw [ite_eq_left hr]
    change (C / 4 - weight X.transpose c) % 2 = 0 at hr
    rcases hx i j with u | u <;> rcases hx k j with v | v <;>
      by_cases hj : (Membership.mem t j) <;>
      (simp [hj, bit, u, v] at h p; simp [hj, agree, u, v]) <;> omega
  . rw [ite_eq_right hr]
    change (Ne ((C / 4 - weight X.transpose c) % 2) 0) at hr
    rcases hx i j with u | u <;> rcases hx k j with v | v <;>
      by_cases hj : (Membership.mem t j) <;>
      (simp [hj, bit, u, v] at h p; simp [hj, agree, u, v]) <;> omega

theorem PairShape.odd_bound (hx : IsSign X) (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (hik : (Ne i k)) (h4 : (Dvd.dvd 4 n)) (ht : Partition X.transpose t) (htc : t.card = 2)
    (hn : 12 <= n) :
    2 * ((compl t).sum (fun j => scaled X i j % 2)) <= (n : Int) +
      (if (Membership.mem ({i,k} : Finset (Fin n)) a) then 4 else 0) - 4 +
        2 * (t.sum (fun j => scaled X i j % 2)) := by
  have witness := hs.score_parity hx hik h4 ht htc hn
  cases witness
  rename_i e witness
  cases witness
  rename_i he hpar
  have h := agree_sum hx hik he
  rw [<- sum_add_sum_compl t] at h
  have hin : (t.sum (fun j => agree X i k e j)) = 2 - (t.sum (fun j => scaled X i j % 2)) := by
    calc
      _ = (t.sum (fun j => (1 - scaled X i j % 2))) := by
        apply sum_congr rfl
        intro j hj
        have hh := hpar j
        rw [ite_eq_left hj] at hh
        omega
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, htc]; rfl
  have hout : ((compl t).sum (fun j => agree X i k e j)) = ((compl t).sum (fun j => scaled X i j % 2)) := by
    apply sum_congr rfl
    intro j hj
    simp [hpar, mem_compl.mp hj]
  rw [hin, hout] at h
  have hw := hs.inner hik
  have he' : e * defect X i k <= |defect X i k| := by
    have hb := abs_le.mp (le_refl |defect X i k|)
    rcases he with rfl | rfl <;> simp <;> omega
  rw [hw] at he'
  omega

end Levels.Mixed
