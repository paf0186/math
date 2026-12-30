module

public import Levels.MixedParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict improvement and exact repair at the mixed boundary. -/
@[expose] public section

namespace Levels.Mixed

open NearMiss NearMiss.Cutoff Finset

variable {n : Nat} {X : Mat n} {i k a b c d : Fin n} {t : Finset (Fin n)}

private def offSpecial (t : Finset (Fin n)) (c d : Fin n) : Finset (Fin n) :=
  min ({c,d} : Finset (Fin n)) (compl t)

private theorem offSpecial_le : (offSpecial t c d).card <= 2 := by
  calc
    _ <= ({c,d} : Finset (Fin n)).card := card_le_card inter_subset_left
    _ <= _ := by by_cases h : c = d <;> simp [h]

private theorem offSpecial_sub : offSpecial t c d <= compl t := inter_subset_right

private theorem special_sum (v : Int) :
    ((compl t).sum (fun j => if (Membership.mem (offSpecial t c d) j) then v else 0)) = (offSpecial t c d).card * v := by
  rw [sum_ite_mem, inter_eq_right.mpr offSpecial_sub, sum_const, nsmul_eq_mul]

private theorem small_score (hx : IsSign X) (h4 : (Dvd.dvd 4 n))
    (hs : PairShape X ({i,k} : Finset (Fin n)) a b) (hik : (Ne i k))
    (ht : PairShape X.transpose t c d) {j : Fin n} (hj : (Membership.mem (compl t) j)) :
    |scaled X i j| <= if (Membership.mem (offSpecial t c d) j) then 2 else 1 := by
  have h := abs_score_le hx i j
  rw [<- hs.scaled_eq hx hik h4, abs_mul, ht.row_abs_off (mem_compl.mp hj)] at h
  norm_num at h
  by_cases hs' : (Or (j = c) (j = d)) <;>
    (simp [hs'] at h; simp [offSpecial, hj, hs']) <;> omega

private theorem off_point (y : Int) (g : Prop) [Decidable g]
    (hy : |y| <= if g then 2 else 1) :
    (And (|y| <= y % 2 + (if g then 2 else 0)) (y^2 <= y % 2 + (if g then 4 else 0))) := by
  by_cases hg : g
  . simp only [ite_eq_left hg] at hy
    simp only [ite_eq_left hg]
    have hh := abs_le.mp hy
    rcases (show (Or (y = -2) (Or (y = -1) (Or (y = 0) (Or (y = 1) (y = 2))))) by omega)
      with h | h | h | h | h <;> rw [h] <;> decide
  . simp only [ite_eq_right hg] at hy
    simp only [ite_eq_right hg]
    have hh := abs_le.mp hy
    rcases (show (Or (y = -1) (Or (y = 0) (y = 1))) by omega)
      with h | h | h <;> rw [h] <;> decide

private theorem bound_off (hx : IsSign X) (h4 : (Dvd.dvd 4 n))
    (hs : PairShape X ({i,k} : Finset (Fin n)) a b) (hik : (Ne i k))
    (ht : PairShape X.transpose t c d) :
    (And (((compl t).sum (fun j => scaled X i j)) <= ((compl t).sum (fun j => scaled X i j % 2)) + 2 * (offSpecial t c d).card) (((compl t).sum (fun j => scaled X i j ^ 2)) <= ((compl t).sum (fun j => scaled X i j % 2)) + 4 * (offSpecial t c d).card)) := by
  constructor
  . have h := sum_le_sum (s := (compl t)) (fun j hj => (le_abs_self _).trans
      (off_point _ _ (small_score hx h4 hs hik ht hj)).1)
    rw [sum_add_distrib, special_sum, mul_comm _ (2 : Int)] at h
    exact h
  . have h := sum_le_sum (s := (compl t)) (fun j hj =>
      (off_point _ _ (small_score hx h4 hs hik ht hj)).2)
    rw [sum_add_distrib, special_sum, mul_comm _ (4 : Int)] at h
    exact h

private theorem lower_major (hx : IsSign X) (h4 : (Dvd.dvd 4 n))
    (hs : PairShape X ({i,k} : Finset (Fin n)) a b) (hik : (Ne i k))
    (ha : (Not (Membership.mem ({i,k} : Finset (Fin n)) a))) :
    4 * (n : Int) * ((n : Int) - 2) - 32 <= 16 * (univ.sum (fun j => scaled X i j ^ 2)) := by
  have h := hs.second hx hik h4
  have hnot : (Not (Or (i = a) (i = b))) := by
    rintro (rfl | rfl)
    . exact ha (by simp)
    . exact ha (hs.same.mpr (by simp))
  rw [hs.row_energy (by simp), ite_eq_right hnot, add_zero] at h
  have hw := hs.inner hik
  rw [ite_eq_right ha, abs_eq_zero] at hw
  rw [hw, mul_zero, zero_mul, add_zero] at h
  linarith [hs.within_lower]

private theorem lower_minor (hx : IsSign X) (h4 : (Dvd.dvd 4 n))
    (hs : PairShape X ({i,k} : Finset (Fin n)) a b) (hik : (Ne i k))
    (ha : (Membership.mem ({i,k} : Finset (Fin n)) a)) :
    4 * (n : Int) * ((n : Int) - 2) + 16 * (n : Int) -
      32 * ((n : Int) - 2) <= 16 * (univ.sum (fun j => scaled X i j ^ 2)) := by
  have h := hs.second hx hik h4
  have hmem : (Or (i = a) (i = b)) := by
    rcases hs.edge_iff hik ha with e | e
    . exact Or.inl e.1
    . exact Or.inr e.1
  rw [hs.row_energy (by simp), ite_eq_left hmem, hs.within_minor ha, add_zero] at h
  have hsum := sum_le_sum (s := (compl ({i,k} : Finset (Fin n))))
    (fun j hj => mul_le_mul_of_nonneg_left (hs.minor_product hik ha hj) (by decide : (0:Int) <= 2))
  simp only [show (2 : Int) * -16 = -32 by decide, sum_const, nsmul_eq_mul,
    card_compl_pair hs.card, <- mul_sum] at hsum
  linarith

private theorem homogeneous_improves (hx : IsSign X) (h4 : (Dvd.dvd 4 n)) (hn : 12 <= n)
    (he : E X = 16 * (n : Int)) (hh : homogeneous X.transpose)
    (hs : PairShape X ({i,k} : Finset (Fin n)) a b) (hik : (Ne i k)) :
    (Exists fun j => (n : Int) <= score X i j) := by
  let y := scaled X i
  have he' : E X.transpose = 16 * (n : Int) := (E_transpose hx).trans he
  rw [E_defect hx.transpose] at he'
  have habs : (univ.sum (fun j => |y j|)) <= (n : Int) := by
    have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ =>
      (mul_le_mul_of_nonneg_left (abs_score_le hx i j) (by decide : (0:Int) <= 4)).trans
        (row_abs hh j))
    simp_rw [<- hs.scaled_eq hx hik h4, abs_mul, show |(4:Int)| = 4 by decide,
      <- mul_assoc, show (4:Int) * 4 = 16 by decide, <- mul_sum, he'] at h
    exact le_of_mul_le_mul_left h (by decide)
  have hfirst := hs.first hx hik h4
  by_cases ha : (Membership.mem ({i,k} : Finset (Fin n)) a)
  . rw [ite_eq_left ha] at hfirst
    have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => le_abs_self (y j))
    change (univ.sum (fun j => y j)) = _ at hfirst
    omega
  by_contra! hno
  rw [ite_eq_right ha, add_zero] at hfirst
  have hdef : (univ.sum (fun j => (|y j| - y j))) <= 2 := by
    rw [sum_sub_distrib]
    change (univ.sum (fun j => y j)) = _ at hfirst
    omega
  let M := (n : Int) / 4 - 1
  have h4' : (Dvd.dvd (4 : Int) (n : Int)) := by exact_mod_cast h4
  have hm : (n : Int) = 4 * (M + 1) := by dsimp [M]; omega
  have hnM : 2 <= M := by omega
  have hsq : (univ.sum (fun j => y j ^ 2)) <= M * n := by
    calc
      _ <= (univ.sum (fun j => M * |y j|)) := by
        apply sum_le_sum
        intro j _
        have hd := (single_le_sum (f := fun j => |y j| - y j)
          (fun l _ => sub_nonneg.mpr (le_abs_self (y l))) (mem_univ j)).trans hdef
        have hcap := hno j
        rw [<- hs.scaled_eq hx hik h4] at hcap
        change 4 * y j < _ at hcap
        have hu : |y j| <= M := by rcases abs_choice (y j) with e | e <;> omega
        nlinarith [sq_abs (y j), mul_nonneg (abs_nonneg (y j)) (sub_nonneg.mpr hu)]
      _ <= _ := by rw [<- mul_sum]; exact mul_le_mul_of_nonneg_left habs (by omega)
  have hlo := lower_major hx h4 hs hik ha
  change 4 * (n : Int) * ((n : Int) - 2) - 32 <= 16 * (univ.sum (fun j => y j ^ 2)) at hlo
  rw [hm] at hlo hsq
  nlinarith

private theorem bound_inside {y : Fin n -> Int} {M : Int}
    (ht : t.card = 2) (hcap : (forall j, y j <= M)) (hsum : 0 <= (t.sum (fun j => y j))) :
    (t.sum (fun j => y j ^ 2)) <= 2 * M^2 := by
  have witness := card_eq_two.mp ht
  cases witness
  rename_i p witness
  cases witness
  rename_i q witness
  cases witness
  rename_i hpq set_eq
  subst t
  rw [sum_pair hpq] at hsum
  rw [sum_pair hpq]
  have hp := hcap p
  have hq := hcap q
  have hp' : -M <= y p := by omega
  have hq' : -M <= y q := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 <= y p + M by omega),
    mul_nonneg (sub_nonneg.mpr hq) (show 0 <= y q + M by omega)]

private theorem sum_mod_le (t : Finset (Fin n)) (y : Fin n -> Int) :
    (t.sum (fun j => y j % 2)) <= t.card := by
  simpa [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := t) (g := fun _ => (1 : Int)) (fun j _ => by omega))

private theorem pair_large (hx : IsSign X) (h4 : (Dvd.dvd 4 n)) (hn : 12 <= n)
    (hs : PairShape X ({i,k} : Finset (Fin n)) a b) (hik : (Ne i k))
    (ht : PairShape X.transpose t c d) (hp : Partition X.transpose t)
    (hcase : (Or (Not (Membership.mem ({i,k} : Finset (Fin n)) a)) (16 <= n)))
    (hno : (forall j, score X i j < (n : Int))) : False := by
  let M := (n : Int) / 4 - 1
  let y := scaled X i
  have h4' : (Dvd.dvd (4 : Int) (n : Int)) := by exact_mod_cast h4
  have hnM : (n : Int) = 4 * (M+1) := by dsimp [M]; omega
  have hm : 2 <= M := by omega
  have hcap (j : Fin n) : y j <= M := by
    have h := hno j
    rw [<- hs.scaled_eq hx hik h4] at h
    change 4 * y j < _ at h
    omega
  have hfirst := hs.first hx hik h4
  have hodd := hs.odd_bound hx hik h4 hp ht.card hn
  have hmod := (sum_mod_le t y).trans (show (t.card : Int) <= 2 by simp [ht.card])
  have hF : ((offSpecial t c d).card : Int) <= 2 := by exact_mod_cast offSpecial_le (t := t) (c := c) (d := d)
  have hoff := bound_off hx h4 hs hik ht
  change (univ.sum (fun j => y j)) = _ at hfirst
  rw [<- sum_add_sum_compl t] at hfirst
  have hnon : 0 <= (t.sum (fun j => y j)) := by
    have hlin := hoff.1
    change ((compl t).sum (fun j => y j)) <= ((compl t).sum (fun j => y j % 2)) + _ at hlin
    change 2 * ((compl t).sum (fun j => y j % 2)) <= _ + 2 * (t.sum (fun j => y j % 2)) at hodd
    by_cases ha : (Membership.mem ({i,k} : Finset (Fin n)) a) <;> simp [ha] at hfirst hodd <;> omega
  have hsq := bound_inside ht.card hcap hnon
  have hsqo := hoff.2
  change ((compl t).sum (fun j => y j^2)) <= ((compl t).sum (fun j => y j % 2)) + _ at hsqo
  change 2 * ((compl t).sum (fun j => y j % 2)) <= _ + 2 * (t.sum (fun j => y j % 2)) at hodd
  by_cases ha : (Membership.mem ({i,k} : Finset (Fin n)) a)
  . have hn16 := hcase.resolve_left (by simp [ha])
    have hm3 : 3 <= M := by omega
    have hlo := lower_minor hx h4 hs hik ha
    change _ <= 16 * (univ.sum (fun j => y j ^ 2)) at hlo
    rw [<- sum_add_sum_compl t, hnM] at hlo
    simp only [ite_eq_left ha, hnM] at hodd
    nlinarith [sq_nonneg (M-3)]
  . have hlo := lower_major hx h4 hs hik ha
    change _ <= 16 * (univ.sum (fun j => y j ^ 2)) at hlo
    rw [<- sum_add_sum_compl t, hnM] at hlo
    simp only [ite_eq_right ha, hnM] at hodd
    nlinarith [sq_nonneg (M-2)]

private theorem eq_of_sum_eq {u : Finset (Fin n)} {f g : Fin n -> Int}
    (hle : (forall j, Membership.mem u j -> f j <= g j)) (heq : u.sum f = u.sum g) {j : Fin n} (hj : (Membership.mem u j)) :
    f j = g j := by
  have hz : (u.sum (fun l => (g l - f l))) = 0 := by rw [sum_sub_distrib, heq, sub_self]
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun l hl => sub_nonneg.mpr (hle l hl))).mp hz j hj)).symm

private theorem pair_twelve_row (hx : IsSign X) (h4 : (Dvd.dvd 4 n)) (hn : n = 12)
    (hs : PairShape X ({i,k} : Finset (Fin n)) a b) (hik : (Ne i k))
    (ht : PairShape X.transpose t c d) (hp : Partition X.transpose t)
    (ha : (Membership.mem ({i,k} : Finset (Fin n)) a)) (hno : (forall j, score X i j < (n : Int))) :
    let y := scaled X i
    (And (forall j, 0 <= y j) (And (forall j, Membership.mem t j -> y j = 2) (And (forall j, Membership.mem (offSpecial t c d) j -> y j = 2) (And ((offSpecial t c d).card = 2) ((univ.sum (fun j => y j ^ 2)) = 22))))) := by
  let y := scaled X i
  let F := offSpecial t c d
  let I := (t.sum (fun j => y j % 2))
  let O := ((compl t).sum (fun j => y j % 2))
  have h12 : (n : Int) = 12 := by exact_mod_cast hn
  have hcap (j : Fin n) : y j <= 2 := by
    have h := hno j
    rw [<- hs.scaled_eq hx hik h4, h12] at h
    change 4 * y j < _ at h
    omega
  have hp' := hs.odd_bound hx hik h4 hp ht.card (by omega)
  rw [h12, ite_eq_left ha] at hp'
  change 2 * O <= 12 + 4 - 4 + 2 * I at hp'
  have hFle : (F.card : Int) <= 2 := by exact_mod_cast offSpecial_le (t := t) (c := c) (d := d)
  have hfirst := hs.first hx hik h4
  rw [h12, ite_eq_left ha] at hfirst
  change (univ.sum (fun j => y j)) = 12 - 2 + 4 at hfirst
  rw [<- sum_add_sum_compl t] at hfirst
  have hupin (j : Fin n) (_ : (Membership.mem t j)) : y j <= 2 - y j % 2 := by have := hcap j; omega
  have hsum_in : (t.sum (fun j => (2 - y j % 2))) = 4 - I := by
    rw [sum_sub_distrib, sum_const, ht.card, nsmul_eq_mul]
    rfl
  have hupout (j : Fin n) (hj : (Membership.mem (compl t) j)) : y j <= y j % 2 + if (Membership.mem F j) then 2 else 0 :=
    (le_abs_self _).trans (off_point _ _ (small_score hx h4 hs hik ht hj)).1
  have hsum_out : ((compl t).sum (fun j => (y j % 2 + if (Membership.mem F j) then 2 else 0))) = O + 2 * F.card := by
    rw [sum_add_distrib, special_sum]
    change O + (F.card : Int) * 2 = _
    ring
  have hLin := sum_le_sum hupin
  have hLout := sum_le_sum hupout
  rw [hsum_in] at hLin
  rw [hsum_out] at hLout
  have hFc : F.card = 2 := by omega
  have hin (j : Fin n) (hj : (Membership.mem t j)) : y j = 2 - y j % 2 :=
    eq_of_sum_eq hupin ((show (t.sum (fun j => y j)) = 4 - I by omega).trans hsum_in.symm) hj
  have hout (j : Fin n) (hj : (Membership.mem (compl t) j)) : y j = y j % 2 + if (Membership.mem F j) then 2 else 0 :=
    eq_of_sum_eq hupout ((show ((compl t).sum (fun j => y j)) = O + 2 * F.card by omega).trans hsum_out.symm) hj
  have hnon (j : Fin n) : 0 <= y j := by
    by_cases hj : (Membership.mem t j)
    . have h := hin j hj
      omega
    . have h := hout j (mem_compl.mpr hj)
      split at h <;> omega
  have hF2 (j : Fin n) (hj : (Membership.mem F j)) : y j = 2 := by
    have h := hout j (offSpecial_sub hj)
    rw [ite_eq_left hj] at h
    have := hcap j
    omega
  have hquad_in : (t.sum (fun j => y j ^ 2)) = 8 - 3 * I := by
    have point (j : Fin n) (hj : (Membership.mem t j)) : y j ^ 2 = 4 - 3 * (y j % 2) := by
      have h := hin j hj
      rcases (show (Or (y j = 1) (y j = 2)) by omega) with e | e <;> rw [e] <;> decide
    rw [sum_congr rfl point, sum_sub_distrib, <- mul_sum, sum_const, ht.card, nsmul_eq_mul]
    rfl
  have hquad_out := (bound_off hx h4 hs hik ht).2
  change ((compl t).sum (fun j => y j ^ 2)) <= O + 4 * F.card at hquad_out
  rw [hFc] at hquad_out
  have hlo := lower_minor hx h4 hs hik ha
  rw [h12] at hlo
  change _ <= 16 * (univ.sum (fun j => y j ^ 2)) at hlo
  rw [<- sum_add_sum_compl t] at hlo
  have hnI : 0 <= I := sum_nonneg fun j _ => Int.emod_nonneg _ (by decide)
  have hIz : I = 0 := by omega
  have ht2 (j : Fin n) (hj : (Membership.mem t j)) : y j = 2 := by
    have hpj := single_le_sum (f := fun j => y j % 2)
      (fun l _ => Int.emod_nonneg _ (by decide)) hj
    change y j % 2 <= I at hpj
    have h := hin j hj
    omega
  refine And.intro hnon (And.intro ht2 (And.intro hF2 (And.intro hFc ?_)))
  change (univ.sum (fun j => y j ^ 2)) = 22
  rw [<- sum_add_sum_compl t]
  omega

private theorem pair_twelve (hx : IsSign X) (h4 : (Dvd.dvd 4 n)) (hn : n = 12)
    (hs : PairShape X ({i,k} : Finset (Fin n)) a b) (hik : (Ne i k))
    (ht : PairShape X.transpose t c d) (hp : Partition X.transpose t)
    (ha : (Membership.mem ({i,k} : Finset (Fin n)) a))
    (hno : (forall p j, score X p j < (n : Int))) : False := by
  have h12 : (n : Int) = 12 := by exact_mod_cast hn
  have hs' : PairShape X ({k,i} : Finset (Fin n)) a b := by
    simpa only [pair_comm k i] using hs
  have ha' : (Membership.mem ({k,i} : Finset (Fin n)) a) := by simpa only [pair_comm k i] using ha
  have witness := pair_twelve_row hx h4 hn hs hik ht hp ha (hno i)
  cases witness
  rename_i hi0 witness
  cases witness
  rename_i hit witness
  cases witness
  rename_i hiF witness
  cases witness
  rename_i hFc hi2
  have witness := pair_twelve_row hx h4 hn hs' hik.symm ht hp ha' (hno k)
  cases witness
  rename_i hk0 witness
  cases witness
  rename_i hkt witness
  cases witness
  rename_i hkF witness
  cases witness
  rename_i _unusedLeft3 _unusedRight3
  have hw := hs.inner hik
  rw [ite_eq_left ha] at hw
  have witness : (Exists fun (e : Int) => (And (Or (e = 1) (e = -1)) (defect X i k = 4 * e))) := by
    rcases (abs_eq (by decide : (0:Int) <= 4)).mp hw with h | h
    . exact Exists.intro 1 (And.intro (Or.inl rfl) (by omega))
    . exact Exists.intro (-1) (And.intro (Or.inr rfl) (by omega))
  cases witness
  rename_i e witness
  cases witness
  rename_i he hw'
  let S := (compl ({i,k} : Finset (Fin n)))
  have hcardS : (S.card : Int) = 10 := by rw [card_compl_pair hs.card, h12]; decide
  have hmem : (Or (i = a) (i = b)) := by
    rcases hs.edge_iff hik ha with h | h
    . exact Or.inl h.1
    . exact Or.inr h.1
  have hsecond := hs.second hx hik h4
  rw [hi2, hs.row_energy (by simp), ite_eq_left hmem, hs.within_minor ha, h12] at hsecond
  have hz : (S.sum (fun l => (defect X i k * (defect X i l * defect X k l) + 16))) = 0 := by
    rw [sum_add_distrib, <- mul_sum, sum_const, nsmul_eq_mul, hcardS]
    change 16 * (22 : Int) = 12 * (4 * (12 - 2) + 16) + 2 * _ *
      (S.sum (fun l => defect X i l * defect X k l)) + 0 at hsecond
    linarith
  have hcancel (l : Fin n) (hl : (Membership.mem S l)) : defect X k l = -e * defect X i l := by
    have h := (sum_eq_zero_iff_of_nonneg
      (fun j hj => show 0 <= defect X i k * (defect X i j * defect X k j) + 16
        by linarith [hs.minor_product hik ha hj])).mp hz l hl
    rw [hw'] at h
    rcases he with rfl | rfl <;> rcases (hs.cross_pm hl).1 with u | u <;>
      rcases (hs.cross_pm hl).2 with v | v <;> simp [u,v] <;> norm_num [u,v] at h
  have hagree (j : Fin n) (hj : X i j * X k j = e) :
      scaled X i j + scaled X k j = 2 := by
    have hu : X i j = e * X k j := by
      rcases hx k j with h | h <;> (rw [h] at hj; rw [h]) <;> linarith
    have hsum : (S.sum (fun l => (X i j * (defect X i l * X l j) +
        X k j * (defect X k l * X l j)))) = 0 := by
      apply sum_eq_zero
      intro l hl
      rw [hcancel l hl, hu]
      ring
    rw [sum_add_distrib, <- mul_sum, <- mul_sum] at hsum
    have hass (p q : Fin n) : X p j * (defect X p q * X q j) =
        (X p j * X q j) * defect X p q := by ring
    have hzi := hs.scaled_eq hx hik h4 j
    have hzk := hs'.scaled_eq hx hik.symm h4 j
    rw [PairShape.row_formula hx hik j, mul_add, hass, hj] at hzi
    rw [PairShape.row_formula hx hik.symm j, mul_add, hass, mul_comm (X k j) (X i j),
      hj, defect_comm X k i, pair_comm k i] at hzk
    rw [hw'] at hzi hzk
    change X i j * (S.sum (fun l => defect X i l * X l j)) +
      X k j * (S.sum (fun l => defect X k l * X l j)) = 0 at hsum
    rcases he with rfl | rfl <;> linarith
  have hpoint (j : Fin n) :
      2 * agree X i k e j + (if (Membership.mem t j) then 4 else 0) +
        (if (Membership.mem (offSpecial t c d) j) then 4 else 0) <= scaled X i j + scaled X k j := by
    have hne (h : scaled X i j + scaled X k j = 4) : (Ne (X i j * X k j) e) := by
      intro hj
      linarith [hagree j hj]
    by_cases hj : (Membership.mem t j)
    . have hnF : (Not (Membership.mem (offSpecial t c d) j)) := fun h => (mem_compl.mp (offSpecial_sub h)) hj
      have hi := hit j hj
      have hk := hkt j hj
      simp [agree, hj, hnF, hne (by omega), hi, hk]
    by_cases hjF : (Membership.mem (offSpecial t c d) j)
    . have hi := hiF j hjF
      have hk := hkF j hjF
      simp [agree, hj, hjF, hne (by omega), hi, hk]
    . simp only [ite_eq_right hj, ite_eq_right hjF, add_zero, agree]
      split
      . rename_i h
        rw [hagree j h]
        decide
      . linarith [hi0 j, hk0 j]
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => hpoint j)
  simp only [sum_add_distrib] at hsum
  rw [<- mul_sum, agree_sum hx hik he, hw',
    sum_ite_mem_eq, sum_ite_mem_eq, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ht.card, hFc, hs.first hx hik h4, hs'.first hx hik.symm h4, ite_eq_left ha,
    ite_eq_left ha', h12] at hsum
  rcases he with rfl | rfl <;> norm_num at hsum

private theorem oriented (hx : IsSign X) (h4 : (Dvd.dvd 4 n)) (hn : 12 <= n)
    (he : E X = 16 * (n : Int)) (hm : (Not (homogeneous X))) :
    (Exists fun i => Exists fun j => (And ((n : Int) <= score X i j) (Dvd.dvd 4 (score X i j)))) := by
  have witness := partition_exists hx h4
  cases witness
  rename_i s hs
  have hsc := (boundary_card hx h4 hn he hs).resolve_left (fun h => hm (hs.empty h))
  have witness := boundary_shape hx he hs hsc
  cases witness
  rename_i a witness
  cases witness
  rename_i b hab
  have witness := card_eq_two.mp hsc
  cases witness
  rename_i i witness
  cases witness
  rename_i k witness
  cases witness
  rename_i hik set_eq
  subst s
  have package (j : Fin n) (hj : (n : Int) <= score X i j) :
      (Exists fun i => Exists fun j => (And ((n : Int) <= score X i j) (Dvd.dvd 4 (score X i j)))) :=
    Exists.intro i (Exists.intro j
      (And.intro hj (Exists.intro (scaled X i j) (hab.scaled_eq hx hik h4 j).symm)))
  by_cases hh : homogeneous X.transpose
  . have witness := homogeneous_improves hx h4 hn he hh hab hik
    cases witness
    rename_i j hj
    exact package j hj
  have witness := partition_exists hx.transpose h4
  cases witness
  rename_i t ht
  have het : E X.transpose = 16 * (n : Int) := (E_transpose hx).trans he
  have htc := (boundary_card hx.transpose h4 hn het ht).resolve_left (fun h => hh (ht.empty h))
  have witness := boundary_shape hx.transpose het ht htc
  cases witness
  rename_i c witness
  cases witness
  rename_i d hcd
  by_cases hcase : (Or (Not (Membership.mem ({i,k} : Finset (Fin n)) a)) (16 <= n))
  . by_contra! hno
    have hcap (j : Fin n) : score X i j < (n : Int) := by
      by_contra! h
      exact (hno i j h) (Exists.intro (scaled X i j) (hab.scaled_eq hx hik h4 j).symm)
    exact pair_large hx h4 hn hab hik hcd ht hcase hcap
  . push Not at hcase
    have h12 : n = 12 := by omega
    have hweak : (Exists fun p => Exists fun j => (n : Int) <= score X p j) := by
      by_contra! hno
      exact pair_twelve hx h4 h12 hab hik hcd ht hcase.1 hno
    have witness := hweak
    cases witness
    rename_i p witness
    cases witness
    rename_i j hpj
    have hp : (Membership.mem ({i,k} : Finset (Fin n)) p) := by
      by_contra h
      have hz := abs_score_le hx.transpose j p
      rw [Matrix.transpose_transpose, hab.row_abs_off h, score_transpose] at hz
      have ht := le_abs_self (score X p j)
      split at hz <;> omega
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with h | h <;> subst p
    . exact package j hpj
    . have hab' : PairShape X ({k,i} : Finset (Fin n)) a b := by
        simpa only [pair_comm k i] using hab
      exact Exists.intro k (Exists.intro j
        (And.intro hpj (Exists.intro (scaled X k j) (hab'.scaled_eq hx hik.symm h4 j).symm)))

end Levels.Mixed

namespace Levels

open NearMiss NearMiss.Cutoff

/-- At Gram error 16 times the order, a sign matrix of order divisible by
four and at least twelve with mixed parity on either axis is exactly two
entries from a Hadamard matrix. -/
theorem mixed_boundary {n : Nat} {X : Mat n} (hx : IsSign X) (hn : 12 <= n)
    (h4 : Dvd.dvd 4 n) (he : E X = 16 * (n : Int))
    (hm : Not (And (homogeneous X) (homogeneous X.transpose))) :
    Exists fun H => And (IsHadamard H) (d X H = 2) := by
  have hstep : (Exists fun i => Exists fun j => (And ((n : Int) <= score X i j) (Dvd.dvd 4 (score X i j)))) := by
    by_cases hr : homogeneous X
    . have hc : (Not (homogeneous X.transpose)) := fun h => hm (And.intro hr h)
      have witness :=
        Mixed.oriented hx.transpose h4 hn ((E_transpose hx).trans he) hc
      cases witness
      rename_i j witness
      cases witness
      rename_i i witness
      cases witness
      rename_i hge hdiv
      rw [score_transpose] at hge hdiv
      exact Exists.intro i (Exists.intro j (And.intro hge hdiv))
    . exact Mixed.oriented hx h4 hn he hr
  have witness := hstep
  cases witness
  rename_i i witness
  cases witness
  rename_i j witness
  cases witness
  rename_i hge hdiv
  let Y := Cutoff.flip X i j
  have hy : IsSign Y := flip_sign hx i j
  have hb := mark_flip X hx i j
  change E Y = _ at hb
  have hn4 : (Dvd.dvd (4 : Int) (n : Int)) := by exact_mod_cast h4
  have hpos : 0 < E Y := by have := E_nonneg hy; omega
  have hlt : E Y < 16 * (n : Int) := by omega
  have witness := threshold hy hn h4
    (by rwa [<- E_eq_gramError hy]) (by rwa [<- E_eq_gramError hy])
  cases witness
  rename_i H hH
  have hd : d Y H = 1 := by
    rcases hH.2.2.2.1 with l | l
    . exact l.2.1
    . rw [<- E_eq_gramError hy] at l
      omega
  have hdist := triangle X Y H
  rw [show d X Y = 1 from dist_flip hx i j, hd] at hdist
  refine Exists.intro H (And.intro hH.1 ?_)
  have lob := d_nonneg X H
  have up := (Sharp.bounds hx hH.1).2
  rcases (show (Or (d X H = 0) (Or (d X H = 1) (d X H = 2))) by omega) with h | h | h
  . rw [h, he] at up
    omega
  . rw [h, he] at up
    omega
  . exact h

end Levels
