module

public import Levels.Adjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card

/-! The edit counts of a repair at distance n. -/
@[expose] public section
namespace NearMiss.Levels.Peak

open Finset Cutoff
variable {n : Nat} {X H : Mat n}

/-- A choice of the unique partner on one axis. -/
structure Partners (X : Mat n) (p : Equiv.Perm (Fin n)) : Prop where
  involutive : Function.Involutive p
  ne : forall i, Ne i (p i)
  abs_defect : forall i, |defect X i (p i)| = 4
  other : forall i j, Ne j (p i) -> defect X i j = 0

theorem exists_partners (h : Perfect X) : Exists fun p => Partners X p := by
  cases h.partner with | intro p hp
  exact Exists.intro p
    { involutive := hp.1, ne := fun i => (hp.2 i).1,
      abs_defect := fun i => (hp.2 i).2.1, other := fun i => (hp.2 i).2.2 }

theorem distance_transpose (X H : Mat n) : d X.transpose H.transpose = d X H := by
  simp only [d_sum, Matrix.transpose_apply]
  exact sum_comm

theorem count_as_sum (X H : Mat n) (i : Fin n) :
    k X H i = univ.sum fun c => if Ne (X i c) (H i c) then (1:Int) else 0 := by
  simp only [k, changed, sum_boole]

theorem mem_changed_iff (X H : Mat n) (i c : Fin n) :
    Iff (Membership.mem (changed X H i) c) (Ne (X i c) (H i c)) := by
  simp [changed]

theorem unchanged_row {i : Fin n} (h : k X H i = 0) (c : Fin n) : X i c = H i c := by
  have hz : (changed X H i).card = 0 := by
    exact_mod_cast (show ((changed X H i).card : Int) = 0 from h)
  have hnm : Not (Membership.mem (changed X H i) c) := by rw [card_eq_zero.mp hz]; simp
  exact by simpa [mem_changed_iff] using hnm

theorem of_changed (hx : IsSign X) (hh : IsSign H) {i c : Fin n}
    (hne : Ne (X i c) (H i c)) : H i c = -X i c := by
  rcases hx i c with a | a <;> rcases hh i c with b | b <;> omega

theorem dot_change (hx : IsSign X) (hh : IsSign H) {i j : Fin n}
    (hj : forall c, X j c = H j c) :
    rowDot X i j - rowDot H i j =
      2 * (changed X H i).sum (fun c => X i c * X j c) := by
  rw [rowDot, rowDot, <- sum_sub_distrib]
  have he (c : Fin n) : X i c * X j c - H i c * H j c =
      if Membership.mem (changed X H i) c then 2 * (X i c * X j c) else 0 := by
    rw [<- hj c]
    by_cases hc : X i c = H i c
    . simp [mem_changed_iff, hc]
    rw [ite_eq_left ((mem_changed_iff X H i c).mpr hc), of_changed hx hh hc]
    ring
  simp only [he, sum_ite_mem_eq, <- mul_sum]

private theorem dot_parity (hx : IsSign X) (hh : IsSign H) (i j : Fin n) :
    Dvd.dvd (4 : Int) (rowDot X i j - rowDot H i j + 2 * k X H i + 2 * k X H j) := by
  let e (a c : Fin n) : Int := if Ne (X a c) (H a c) then 1 else 0
  have ht (c : Fin n) : Dvd.dvd (4 : Int)
      (X i c * X j c - H i c * H j c + 2 * e i c + 2 * e j c) := by
    rcases hx i c with hi | hi <;> rcases hx j c with hj | hj <;>
      rcases hh i c with hi' | hi' <;> rcases hh j c with hj' | hj' <;>
      simp [e, hi, hj, hi', hj']
  have hsum := dvd_sum (s := (univ : Finset (Fin n))) (fun c _ => ht c)
  simp only [sum_add_distrib, sum_sub_distrib, <- mul_sum] at hsum
  simpa only [rowDot, count_as_sum, e] using hsum

private theorem Partners.pair_count {p : Equiv.Perm (Fin n)} (hp : Partners X p)
    (hx : IsSign X) (hh : IsHadamard H) (hd : d X H = (n:Int)) (i : Fin n) :
    k X H i + k X H (p i) = 2 := by
  have hb (j : Fin n) : 2 <= k X H j + k X H (p j) := by
    have ha := hp.abs_defect j
    rw [defect_eq, ite_eq_right (hp.ne j), sub_zero] at ha
    have he := abs_rowDot_le hx hh (hp.ne j)
    omega
  have hpos (j : Fin n) : 0 <= k X H j + k X H (p j) - 2 := by have := hb j; omega
  have hs : (univ.sum fun j => k X H j + k X H (p j) - 2) = 0 := by
    simp only [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp p (k X H), sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    change d X H + d X H - (n:Int)*2 = 0
    omega
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).mp hs i (mem_univ i)
  omega

private theorem Partners.same_parity {p : Equiv.Perm (Fin n)} (hp : Partners X p)
    (hx : IsSign X) (hh : IsHadamard H) (i j : Fin n) :
    k X H i % 2 = k X H j % 2 := by
  by_cases he : i = j
  . rw [he]
  have hd := dot_parity hx hh.1 i j
  rw [hh.rowDot_eq, ite_eq_right he, sub_zero] at hd
  have hv : Dvd.dvd (4 : Int) (rowDot X i j) := by
    by_cases hm : j = p i
    . subst j
      have ha := hp.abs_defect i
      rw [defect_eq, ite_eq_right (hp.ne i), sub_zero] at ha
      rcases (abs_eq (by decide : (0:Int) <= 4)).mp ha with ha | ha <;> simp [ha]
    have ha := hp.other i j hm
    rw [defect_eq, ite_eq_right he, sub_zero] at ha
    simp [ha]
  omega

private theorem Partners.count_profile {p : Equiv.Perm (Fin n)} (hp : Partners X p)
    (hx : IsSign X) (hh : IsHadamard H) (hn : 0 < n) (hd : d X H = (n:Int)) :
    Or (forall i, k X H i = 1) (forall i, Or (k X H i = 0) (k X H i = 2)) := by
  let a : Fin n := Fin.mk 0 hn
  by_cases h : k X H a % 2 = 1
  . left
    intro i
    have hpar := hp.same_parity hx hh i a
    have hcnt := hp.pair_count hx hh hd i
    have h0 := k_nonneg X H i
    have h1 := k_nonneg X H (p i)
    omega
  right
  intro i
  have hpar := hp.same_parity hx hh i a
  have hcnt := hp.pair_count hx hh hd i
  have h0 := k_nonneg X H i
  have h1 := k_nonneg X H (p i)
  omega

private theorem two_edits {i b : Fin n} (he : k X H i = 2) (hb : Ne (X i b) (H i b)) :
    Exists fun a => And (Ne a b) (changed X H i = {a, b}) := by
  have hc : (changed X H i).card = 2 := by
    exact_mod_cast (show ((changed X H i).card : Int) = 2 from he)
  have hm := (mem_changed_iff X H i b).mpr hb
  cases card_eq_two.mp hc with | intro a ha
  cases ha with | intro c hc
  have hb' : Or (b = a) (b = c) := by simpa [hc.2] using hm
  rcases hb' with h | h
  . subst b
    exact Exists.intro c (And.intro hc.1.symm (hc.2.trans (pair_comm _ _)))
  subst b
  exact Exists.intro a hc

private theorem Partners.column_relation {p : Equiv.Perm (Fin n)} (hp : Partners X p)
    (hx : IsSign X) (hh : IsHadamard H) {i u a b : Fin n}
    (hab : Ne a b) (he : changed X H i = {a, b}) (hu : k X H u = 0)
    (hui : Ne i u) :
    -(X i a * X i b) * X u a = if u = p i then -X u b else X u b := by
  have ht := dot_change hx hh.1 (unchanged_row hu) (i := i)
  rw [hh.rowDot_eq i u, ite_eq_right hui, sub_zero, he,
    sum_insert (by simpa using hab), sum_singleton] at ht
  by_cases hm : u = p i
  . rw [ite_eq_left hm]
    have ha := hp.abs_defect i
    rw [<- hm, defect_eq, ite_eq_right hui, sub_zero, ht] at ha
    rcases hx i a with e | e <;> rcases hx i b with f | f <;>
      rcases hx u a with g | g <;> rcases hx u b with h | h <;> simp [e, f, g, h] at ha <;> simp [e, f, g, h]
  rw [ite_eq_right hm]
  have ha := hp.other i u hm
  rw [defect_eq, ite_eq_right hui, sub_zero, ht] at ha
  rcases hx i a with e | e <;> rcases hx i b with f | f <;>
    rcases hx u a with g | g <;> rcases hx u b with h | h <;> simp [e, f, g, h] at ha <;> simp [e, f, g, h]

private theorem three_col_norm (hh : IsHadamard H) {a b c : Fin n}
    (hab : Ne a b) (hac : Ne a c) (hbc : Ne b c)
    {s t : Int} (hs : s^2 = 1) (ht : t^2 = 1) :
    (univ.sum fun u => (s * H u a + H u b + t * H u c)^2) = 3*(n:Int) := by
  have he (u : Fin n) : (s * H u a + H u b + t * H u c)^2 =
      s^2*(H u a * H u a) + (H u b * H u b) + t^2*(H u c * H u c) +
        (2*s)*(H u a * H u b) + (2*t)*(H u b * H u c) + (2*s*t)*(H u a * H u c) := by
    ring
  simp only [he, sum_add_distrib, <- mul_sum]
  change s^2 * rowDot H.transpose a a + rowDot H.transpose b b +
    t^2 * rowDot H.transpose c c + 2*s * rowDot H.transpose a b +
    2*t * rowDot H.transpose b c + 2*s*t * rowDot H.transpose a c = _
  rw [hs, ht]
  simp [hh.transpose.rowDot_eq, hab, hac, hbc]
  ring

private theorem not_both_even (hx : IsSign X) (hh : IsHadamard H) (hn : 12 <= n)
    (hd : d X H = (n:Int)) {p q : Equiv.Perm (Fin n)}
    (hr : Partners X p) (hc : Partners X.transpose q)
    (er : forall i, Or (k X H i = 0) (k X H i = 2))
    (ec : forall b, Or (k X.transpose H.transpose b = 0) (k X.transpose H.transpose b = 2)) :
    False := by
  classical
  let U : Finset (Fin n) := univ.filter fun u => k X H u = 0
  have hU (u : Fin n) : Iff (Membership.mem U u) (k X H u = 0) := by simp [U]
  have hcount (u : Fin n) : k X H u = if Membership.mem (compl U) u then 2 else 0 := by
    rcases er u with h | h
    . simp [hU, h]
    . simp [hU, h]
  have hcard : 2*(U.card:Int) = (n:Int) := by
    have hsum : d X H = 2*((compl U).card:Int) := by
      simp only [d, hcount, sum_ite_mem_eq, sum_const, nsmul_eq_mul]
      ring
    have htotal := card_add_card_compl U
    rw [Fintype.card_fin] at htotal
    omega
  let b0 : Fin n := Fin.mk 0 (by omega)
  have hex : Exists fun b => k X.transpose H.transpose b = 2 := by
    have h := hc.pair_count hx.transpose hh.transpose
      (by rw [distance_transpose, hd]) b0
    rcases ec b0 with he | he
    . exact Exists.intro (q b0) (by omega)
    exact Exists.intro b0 he
  cases hex with | intro b hb
  have htwo : (changed X.transpose H.transpose b).card = 2 := by
    exact_mod_cast (show ((changed X.transpose H.transpose b).card:Int) = 2 from hb)
  cases card_eq_two.mp htwo with | intro i hi
  cases hi with | intro j hj
  obtain hij := hj.1
  have hbi : Ne (X i b) (H i b) := (mem_changed_iff X.transpose H.transpose b i).mp
    (by simp [hj.2])
  have hbj : Ne (X j b) (H j b) := (mem_changed_iff X.transpose H.transpose b j).mp
    (by simp [hj.2])
  have hi0 : Ne (k X H i) 0 := fun h => hbi (unchanged_row h b)
  have hj0 : Ne (k X H j) 0 := fun h => hbj (unchanged_row h b)
  have hi2 := (er i).resolve_left hi0
  have hj2 := (er j).resolve_left hj0
  cases two_edits hi2 hbi with | intro a ha
  cases two_edits hj2 hbj with | intro c hc'
  have hpU : Membership.mem U (p i) := (hU _).mpr (by have := hr.pair_count hx hh hd i; omega)
  have hqU : Membership.mem U (p j) := (hU _).mpr (by have := hr.pair_count hx hh hd j; omega)
  have hpq : Ne (p i) (p j) := fun h => hij (p.injective h)
  let s := -(X i a * X i b)
  let t := -(X j c * X j b)
  have rsa (u : Fin n) (hu : Membership.mem U u) :
      s * X u a = if u = p i then -X u b else X u b :=
    hr.column_relation hx hh ha.1 ha.2 ((hU _).mp hu)
      (fun h => hi0 (by rw [h]; exact (hU _).mp hu))
  have rtc (u : Fin n) (hu : Membership.mem U u) :
      t * X u c = if u = p j then -X u b else X u b :=
    hr.column_relation hx hh hc'.1 hc'.2 ((hU _).mp hu)
      (fun h => hj0 (by rw [h]; exact (hU _).mp hu))
  have xne (u d : Fin n) : Ne (X u d) 0 := by rcases hx u d with h | h <;> omega
  have hac : Ne a c := by
    intro h
    have hextra : Exists fun u => And (Membership.mem U u) (And (Ne u (p i)) (Ne u (p j))) := by
      by_contra hn'
      have hle : U.card <= ({p i, p j} : Finset (Fin n)).card := by
        apply card_le_card
        intro u hu
        by_cases hu' : u = p i
        . simp [hu']
        by_cases hu'' : u = p j
        . simp [hu'']
        exact False.elim (hn' (Exists.intro u (And.intro hu (And.intro hu' hu''))))
      simp [hpq] at hle
      omega
    cases hextra with | intro u hu
    have e := rsa u hu.1
    have f := rtc u hu.1
    rw [ite_eq_right hu.2.1, h] at e
    rw [ite_eq_right hu.2.2] at f
    have hst : s = t := by
      apply sub_eq_zero.mp
      refine (mul_eq_zero.mp ?_).resolve_right (xne u c)
      rw [sub_mul, e, f, sub_self]
    have e' := rsa (p i) hpU
    have f' := rtc (p i) hpU
    rw [ite_eq_left rfl, h, hst] at e'
    rw [ite_eq_right hpq] at f'
    have hnz := xne (p i) b
    omega
  have hs : s^2 = 1 := by rcases hx i a with e | e <;> rcases hx i b with f | f <;> simp [s, e, f]
  have ht : t^2 = 1 := by rcases hx j c with e | e <;> rcases hx j b with f | f <;> simp [t, e, f]
  let w (u : Fin n) := (s * H u a + H u b + t * H u c)^2
  have hnorm : univ.sum w = 3*(n:Int) := three_col_norm hh ha.1 hac hc'.1.symm hs ht
  have hw (u : Fin n) (hu : Membership.mem U u) :
      w u = 9 - (if u = p i then 8 else 0) - (if u = p j then 8 else 0) := by
    simp only [w, <- unchanged_row ((hU _).mp hu), rsa u hu, rtc u hu]
    by_cases hi' : u = p i <;> by_cases hj' : u = p j
    . exact False.elim (hpq (hi'.symm.trans hj'))
    all_goals rcases hx u b with e | e <;> simp only [e] <;> simp [hi', hj', hij, hij.symm]
  have hl : U.sum w = 9*(U.card:Int)-16 := by
    rw [sum_congr rfl hw]
    simp [sum_sub_distrib, hpU, hqU]
    ring
  have hle : U.sum w <= univ.sum w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => sq_nonneg _)
  rw [hl, hnorm] at hle
  omega

/-- Some axis of a repair at distance n has exactly one edit on every line. -/
theorem one_edit_axis (hx : IsSign X) (hh : IsHadamard H) (hn : 12 <= n)
    (hd : d X H = (n:Int)) (hr : Perfect X) (hc : Perfect X.transpose) :
    Or (forall i, k X H i = 1) (forall j, k X.transpose H.transpose j = 1) := by
  cases exists_partners hr with | intro p hp
  cases exists_partners hc with | intro q hq
  rcases hp.count_profile hx hh (by omega) hd with h | h
  . exact Or.inl h
  rcases hq.count_profile hx.transpose hh.transpose (by omega)
      (by rw [distance_transpose, hd]) with h' | h'
  . exact Or.inr h'
  exact False.elim (not_both_even hx hh hn hd hp hq h h')

end NearMiss.Levels.Peak
