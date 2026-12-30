module

public import Levels.Hall
public import NearMiss.Sharp
import Mathlib.Tactic

/-! Distance bounds for a positive rank two Gram defect. -/

public section

namespace Levels

open Finset NearMiss NearMiss.Cutoff

variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)}

private theorem k_as_sum (X H : Mat n) (i : Fin n) :
    k X H i = univ.sum fun j => if Ne (X i j) (H i j) then (1 : Int) else 0 :=
  (sum_boole _ _).symm

private theorem d_transpose (X H : Mat n) : d X.transpose H.transpose = d X H := by
  have hd (Y Z : Mat n) :
      d Y Z = univ.sum (fun i => univ.sum fun j => if Ne (Y i j) (Z i j) then (1 : Int) else 0) := by
    unfold d
    apply sum_congr rfl
    intro i _
    exact k_as_sum Y Z i
  rw [hd X.transpose H.transpose, hd X H]
  exact sum_comm

private theorem cut_dot (hr : forall i j, defect X i j = base R i j)
    (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) : rowDot X i j = 2 := by
  have hij : Ne i j := fun eq => hj (Eq.mp (congrArg (fun x => Membership.mem R x) eq) hi)
  simpa [defect_eq, base, hi, hj, hij] using hr i j

private theorem edit_column_of_one (h : k X H i = 1) :
    Exists fun c => changed X H i = {c} := by
  apply card_eq_one.mp
  exact_mod_cast (show ((changed X H i).card : Int) = 1 from h)

private theorem edit_none (h : k X H i = 0) (c : Fin n) : X i c = H i c := by
  have hz : (changed X H i).card = 0 := by
    exact_mod_cast (show ((changed X H i).card : Int) = 0 from h)
  have hc : Not (Membership.mem (changed X H i) c) := by simp [card_eq_zero.mp hz]
  simpa [changed] using hc

private theorem edit_row_profile (hx : IsSign X) (hh : IsHadamard H)
    (hn : 12 <= n) (hc : R.card = 4) (hr : forall i j, defect X i j = base R i j)
    (hd : d X H <= 4) (i : Fin n) : k X H i = if Membership.mem R i then 1 else 0 := by
  have hp : forall i, Membership.mem R i -> 1 <= k X H i := by
    intro a ha
    by_contra! h
    have hz : k X H a = 0 := by have := k_nonneg X H a; omega
    have hl : forall b, Membership.mem (compl R) b -> 1 <= k X H b := by
      intro b hb
      have hb' := mem_compl.mp hb
      have hab : Ne a b := fun eq => hb' (Eq.mp (congrArg (fun x => Membership.mem R x) eq) ha)
      have hu := abs_rowDot_le hx hh hab
      rw [cut_dot hr ha hb', abs_of_nonneg (by decide : (0 : Int) <= 2), hz] at hu
      omega
    have hs : ((compl R).card : Int) <= d X H := by
      calc
        ((compl R).card : Int) = (compl R).sum (fun _ => (1 : Int)) := by simp
        _ <= (compl R).sum (k X H) := sum_le_sum hl
        _ <= d X H := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ =>
          k_nonneg X H b
    have hn' := card_add_card_compl R
    simp only [hc, Fintype.card_fin] at hn'
    omega
  let excess (a : Fin n) : Int := k X H a - (if Membership.mem R a then 1 else 0)
  have hnonneg (a : Fin n) : 0 <= excess a := by
    by_cases ha : Membership.mem R a
    . simpa [excess, ha, sub_nonneg] using hp a ha
    . simpa [excess, ha] using k_nonneg X H a
  have hsum : univ.sum excess = d X H - 4 := by
    simp [excess, sum_sub_distrib, hc, d]
  have hle : excess i <= d X H - 4 := by
    rw [<- hsum]
    exact single_le_sum (fun a _ => hnonneg a) (mem_univ i)
  have hz := hnonneg i
  dsimp [excess] at hle hz
  omega

private theorem dot_of_one_edit (hx : IsSign X) (hh : IsHadamard H) {i j c : Fin n}
    (he : changed X H i = {c}) (hj : k X H j = 0) (hij : Ne i j) :
    rowDot X i j = 2 * (X i c * X j c) := by
  have hs (a : Fin n) : X i a * X j a - H i a * H j a =
      if a = c then 2 * (X i c * X j c) else 0 := by
    have hn : Iff (Ne (X i a) (H i a)) (a = c) := by
      simpa [changed] using (show Iff (Membership.mem (changed X H i) a) (Membership.mem ({c} : Finset _) a) by rw [he])
    rw [<- edit_none hj a]
    by_cases ha : a = c
    . subst a
      have hne := hn.mpr rfl
      rcases hx i c with h | h <;> rcases hh.1 i c with h' | h' <;>
        simp_all <;> ring
    . have hsame : X i a = H i a := by simpa [ha] using hn
      simp [ha, hsame]
  calc
    rowDot X i j = rowDot X i j - rowDot H i j := by simp [hh.rowDot_eq, hij]
    _ = univ.sum (fun a => X i a * X j a - H i a * H j a) := by simp [rowDot, sum_sub_distrib]
    _ = _ := by simp_rw [hs]; simp

/-- Both cuts are needed to exclude distances at most four. -/
theorem PositiveHallDefect.four_lt_distance (h : PositiveHallDefect X R C)
    (hh : IsHadamard H) : 4 < d X H := by
  by_contra! hd
  have hr := edit_row_profile h.sign hh h.order_ge h.row_card h.row_defect hd
  have hc := edit_row_profile h.sign.transpose hh.transpose h.order_ge h.col_card h.col_defect
    (by simpa only [d_transpose] using hd)
  have hconstant (c : Fin n) (hc' : Membership.mem C c) :
      Exists fun z : Int => And (Or (z = 1) (z = -1)) (forall j, Not (Membership.mem R j) -> X j c = z) := by
    have hone : k X.transpose H.transpose c = 1 := by simp [hc, hc']
    obtain hi := edit_column_of_one hone
    let i := hi.choose
    have hi : changed X.transpose H.transpose c = {i} := hi.choose_spec
    have hne : Ne (X i c) (H i c) := by
      have hm : Membership.mem (changed X.transpose H.transpose c) i := by simp [hi]
      exact (mem_filter.mp hm).2
    have hi' : Membership.mem R i := by
      by_contra hi'
      exact hne (edit_none (by simp [hr, hi']) c)
    have hri : k X H i = 1 := by simp [hr, hi']
    obtain hc'' := edit_column_of_one hri
    let c' := hc''.choose
    have hc'' : changed X H i = {c'} := hc''.choose_spec
    have he : c = c' := by
      have hm : Membership.mem (changed X H i) c := by simp [changed, hne]
      simpa [hc''] using hm
    rw [<- he] at hc''
    refine Exists.intro (X i c) (And.intro (h.sign i c) ?_)
    intro j hj
    have hij : Ne i j := fun eq => hj (Eq.mp (congrArg (fun x => Membership.mem R x) eq) hi')
    have hz : k X H j = 0 := by simp [hr, hj]
    have hp := dot_of_one_edit h.sign hh hc'' hz hij
    rw [cut_dot h.row_defect hi' hj] at hp
    rcases h.sign i c with hs | hs <;> rcases h.sign j c with hs' | hs' <;>
      simp_all
  have htwo : 1 < C.card := by simp [h.col_card]
  have ht := one_lt_card.mp htwo
  cases ht with
  | intro c ht =>
  obtain hc' := ht.1
  cases ht.2 with
  | intro e ht =>
  obtain he := ht.1
  obtain hce := ht.2
  cases hconstant c hc' with
  | intro a ht =>
  obtain ha := ht.1
  obtain ha' := ht.2
  cases hconstant e he with
  | intro b ht =>
  obtain hb := ht.1
  obtain hb' := ht.2
  have hac : |a * b| = 1 := by rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  have hm (i : Fin n) : |X i c * X i e| <= 1 := by
    rcases h.sign i c with h1 | h1 <;> rcases h.sign i e with h2 | h2 <;> simp [h1, h2]
  have hu : |R.sum (fun i => X i c * X i e)| <= 4 :=
    (abs_sum_le_sum_abs _ _).trans (by simpa [h.row_card] using sum_le_sum (fun i (_ : Membership.mem R i) => hm i))
  have hzero : rowDot X.transpose c e = 0 := by
    simpa [defect_eq, hce, hc', he, base] using h.col_defect c e
  unfold rowDot at hzero
  simp only [Matrix.transpose_apply] at hzero
  rw [<- sum_add_sum_compl R] at hzero
  have hsum : ((compl R).sum (fun i => X i c * X i e)) = ((compl R).card : Int) * (a * b) := by
    calc
      _ = (compl R).sum (fun _ => a * b) := sum_congr rfl (fun i hi => by
        rw [ha' i (mem_compl.mp hi), hb' i (mem_compl.mp hi)])
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hsum, add_eq_zero_iff_eq_neg] at hzero
  rw [hzero, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), hac, mul_one] at hu
  have hcard := card_add_card_compl R
  rw [h.row_card, Fintype.card_fin] at hcard
  have := h.order_ge
  omega

theorem PositiveHallDefect.distance_lower (h : PositiveHallDefect X R C)
    (hh : IsHadamard H) : (n : Int) - 4 <= d X H := by
  have hs := h.four_lt_distance hh
  have hb := (Sharp.bounds h.sign hh).1
  rw [Hall.energy h] at hb
  by_contra! hl
  have hp := mul_pos (show 0 < d X H - 4 by omega)
    (show 0 < (n : Int) - 4 - d X H by omega)
  nlinarith only [hp, hb]

private theorem edit_parity_dot (hx : IsSign X) (hh : IsSign H) (i j : Fin n) :
    Dvd.dvd (4 : Int) (rowDot X i j - rowDot H i j + 2 * k X H i + 2 * k X H j) := by
  let edit (i a : Fin n) : Int := if Ne (X i a) (H i a) then 1 else 0
  have ht (a : Fin n) : Dvd.dvd (4 : Int)
      (X i a * X j a - H i a * H j a + 2 * edit i a + 2 * edit j a) := by
    rcases hx i a with hi | hi <;> rcases hx j a with hj | hj <;>
      rcases hh i a with hi' | hi' <;> rcases hh j a with hj' | hj' <;>
      simp [edit, hi, hj, hi', hj']
  have hsum := dvd_sum (s := (univ : Finset (Fin n))) (fun a _ => ht a)
  simp only [sum_add_distrib, sum_sub_distrib, <- mul_sum] at hsum
  simpa only [rowDot, k_as_sum, edit] using hsum

/-- Every repair uses an odd number of edits in each row of one part
and an even number in each row of the other part. -/
theorem PositiveHallDefect.odd_part (h : PositiveHallDefect X R C) (hh : IsHadamard H) :
    Exists fun U : Finset (Fin n) => And (Or (U = R) (U = compl R))
      (forall i, k X H i % 2 = if Membership.mem U i then 1 else 0) := by
  let a : Fin n := Fin.mk 0 (lt_of_lt_of_le (by decide : 0 < 12) h.order_ge)
  have hp (i j : Fin n) : (k X H i + k X H j) % 2 =
      if Iff (Membership.mem R i) (Membership.mem R j) then 0 else 1 := by
    by_cases hij : i = j
    . subst j
      simp
      omega
    . have hc := h.row_defect i j
      have ht := edit_parity_dot h.sign hh.1 i j
      rw [hh.rowDot_eq, ite_eq_right hij, sub_zero] at ht
      rw [Cutoff.defect_eq, ite_eq_right hij, sub_zero] at hc
      rw [hc] at ht
      by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j <;>
        simp [hi, hj] at ht <;> simp [hi, hj] <;> omega
  have hcases : Or (k X H a % 2 = (if Membership.mem R a then 1 else 0))
      (k X H a % 2 = (if Membership.mem (compl R) a then 1 else 0)) := by
    by_cases ha : Membership.mem R a <;> simp [ha] <;> omega
  rcases hcases with hR | hC
  . refine Exists.intro R (And.intro (Or.inl rfl) ?_)
    intro i
    have hi := hp i a
    by_cases ha : Membership.mem R a <;> by_cases hb : Membership.mem R i <;>
      simp [ha, hb] at hi hR <;> simp [hb] <;> omega
  . refine Exists.intro (compl R) (And.intro (Or.inr rfl) ?_)
    intro i
    have hi := hp i a
    by_cases ha : Membership.mem R a <;> by_cases hb : Membership.mem R i <;>
      simp [ha, hb] at hi hC <;> simp [hb] <;> omega

theorem PositiveHallDefect.distance_even (h : PositiveHallDefect X R C) (hh : IsHadamard H) :
    Dvd.dvd (2 : Int) (d X H) := by
  cases h.odd_part hh with
  | intro U hU =>
    have hc : Dvd.dvd (2 : Int) (U.card : Int) := by
      rcases hU.1 with hu | hu
      . simp [hu, h.row_card]
      . have hcompl := card_add_card_compl R
        rw [h.row_card, Fintype.card_fin] at hcompl
        have hmod := h.order_mod
        rw [hu]
        omega
    have hs (i : Fin n) : Dvd.dvd (2 : Int)
        (k X H i - if Membership.mem U i then 1 else 0) := by
      have ht := hU.2 i
      by_cases hi : Membership.mem U i <;> simp [hi] at ht <;> simp [hi] <;> omega
    have ht := dvd_sum (s := (univ : Finset (Fin n))) (fun i _ => hs i)
    rw [sum_sub_distrib, sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_one] at ht
    change Dvd.dvd (2 : Int) (d X H - (U.card : Int)) at ht
    omega

section OrderTwelve

variable {X H : Mat 12} {R C : Finset (Fin 12)}

/-- The large rows with a specified sign in a column. -/
@[expose]
def largeRowsOfSign (X : Mat 12) (R : Finset (Fin 12)) (c : Fin 12) (z : Int) :
    Finset (Fin 12) :=
  (compl R).filter (fun i => X i c = z)

/-- The column data of the order twelve Hall form. -/
structure TwelveColumnData (X : Mat 12) (R C : Finset (Fin 12)) : Prop where
  small_pos : forall c, Exists fun i => And (Membership.mem R i) (X i c = 1)
  small_neg : forall c, Exists fun i => And (Membership.mem R i) (X i c = -1)
  large_pos : forall c, (largeRowsOfSign X R c 1).card = if Membership.mem C c then 6 else 5
  large_neg : forall c, (largeRowsOfSign X R c (-1)).card = if Membership.mem C c then 2 else 3
  disjoint_neg : forall c e, Membership.mem C c -> Membership.mem C e -> Ne c e ->
    Disjoint (largeRowsOfSign X R c (-1)) (largeRowsOfSign X R e (-1))

private theorem eq_of_sum_bound {f g : Fin 12 -> Int} (hle : forall i, g i <= f i)
    (hsum : univ.sum f <= univ.sum g) (i : Fin 12) : f i = g i := by
  have h := single_le_sum (f := fun j => f j - g j)
    (fun j _ => sub_nonneg.mpr (hle j)) (mem_univ i)
  rw [sum_sub_distrib] at h
  linarith [hle i]

private theorem positive_of_odd {z : Int} (hn : 0 <= z) (hp : z % 2 = 1) : 1 <= z := by omega

/-- At order twelve the column counts exclude the bottom of the
general distance interval. -/
theorem TwelveColumnData.distance_lower (hs : TwelveColumnData X R C)
    (h : PositiveHallDefect X R C) (hh : IsHadamard H) : 10 <= d X H := by
  by_contra! hshort
  have hd : d X H = 8 := by
    have hl := h.distance_lower hh
    have he := h.distance_even hh
    omega
  have hcard : (compl R).card = 8 := by
    have hc := card_add_card_compl R
    simp [h.row_card] at hc
    omega
  cases h.odd_part hh with
  | intro U hU =>
    rcases hU.1 with hu | hu
    . have hpar := hU.2
      rw [hu] at hpar
      have hlo (i : Fin 12) (hi : Membership.mem R i) : 1 <= k X H i :=
        positive_of_odd (k_nonneg X H i) (by simp [hpar, hi])
      let L := (compl R).filter fun i => 0 < k X H i
      have hl (i : Fin 12) (hi : Membership.mem L i) : 2 <= k X H i := by
        have hp := (mem_filter.mp hi)
        have he := hpar i
        simp [mem_compl.mp hp.1] at he
        omega
      have hdis : Disjoint R L := disjoint_left.mpr fun _ hi hj =>
        mem_compl.mp (mem_filter.mp hj).1 hi
      have hsum : R.sum (k X H) + L.sum (k X H) <= d X H := by
        rw [<- sum_union hdis]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => k_nonneg X H i)
      have hrs : 4 <= R.sum (k X H) := by
        simpa [h.row_card] using sum_le_sum (s := R) (fun i hi => hlo i hi)
      have hls : (2 : Int) * L.card <= L.sum (k X H) := by
        simpa [mul_comm] using sum_le_sum (s := L) (fun i hi => hl i hi)
      have hLc : L.card <= 2 := by omega
      have hsingle (i : Fin 12) (hi : Membership.mem R i) (hki : k X H i = 1) :
          Exists fun c => And (Membership.mem C c) (And (X i c = 1)
            (And (changed X H i = {c}) (largeRowsOfSign X R c (-1) = L))) := by
        cases edit_column_of_one hki with
        | intro c hc =>
          have hagree (j : Fin 12) (hj : Not (Membership.mem R j))
              (hL : Not (Membership.mem L j)) : X j c = X i c := by
            have hj0 : k X H j = 0 := by
              have hn := k_nonneg X H j
              by_contra hne
              exact hL (mem_filter.mpr (And.intro (mem_compl.mpr hj) (by omega)))
            have hij : Ne i j := fun he => hj (Eq.mp (congrArg (Membership.mem R) he) hi)
            have hp := dot_of_one_edit h.sign hh hc hj0 hij
            rw [cut_dot h.row_defect hi hj] at hp
            rcases h.sign i c with he | he <;> rcases h.sign j c with he' | he'
            all_goals (rw [he, he'] at hp; omega)
          have hsub (z : Int) (hz : Ne z (X i c)) :
              largeRowsOfSign X R c z <= L := by
            intro j hj
            have hmem := mem_filter.mp hj
            by_contra hL
            exact hz (hmem.2.symm.trans (hagree j (mem_compl.mp hmem.1) hL))
          have hpos : X i c = 1 := by
            rcases h.sign i c with he | he
            . exact he
            . have hp := card_le_card (hsub 1 (by rw [he]; decide))
              rw [hs.large_pos] at hp
              split at hp <;> omega
          have hsubset : largeRowsOfSign X R c (-1) <= L := hsub _ (by rw [hpos]; decide)
          have hneg := card_le_card hsubset
          rw [hs.large_neg] at hneg
          have hC : Membership.mem C c := by
            by_contra hC
            simp [hC] at hneg
            omega
          have heq : largeRowsOfSign X R c (-1) = L := by
            apply eq_of_subset_of_card_le hsubset
            rw [hs.large_neg]
            simpa [hC] using hLc
          exact Exists.intro c (And.intro hC (And.intro hpos (And.intro hc heq)))
      have hex : Exists fun i => And (Membership.mem R i) (k X H i = 1) := by
        by_contra! hno
        have hthree (i : Fin 12) (hi : Membership.mem R i) : 3 <= k X H i := by
          have hp := hpar i
          simp [hi] at hp
          have := hno i hi
          have := hlo i hi
          omega
        have ht : (12 : Int) <= R.sum (k X H) := by
          simpa [h.row_card] using sum_le_sum (s := R) (fun i hi => hthree i hi)
        have hnonneg : 0 <= L.sum (k X H) := sum_nonneg fun i _ => k_nonneg X H i
        omega
      cases hex with
      | intro a ha =>
        cases hsingle a ha.1 ha.2 with
        | intro c hc =>
          have htwo : L.card = 2 := by
            rw [<- hc.2.2.2, hs.large_neg]
            simp [hc.1]
          have hall (i : Fin 12) (hi : Membership.mem R i) : k X H i = 1 := by
            have hg (j : Fin 12) :
                ((if Membership.mem R j then 1 else 0) +
                (if Membership.mem L j then 2 else 0) : Int) <= k X H j := by
              by_cases hj : Membership.mem R j <;> by_cases hjL : Membership.mem L j
              . exact (disjoint_left.mp hdis hj hjL).elim
              . simpa [hj, hjL] using hlo j hj
              . simpa [hj, hjL] using hl j hjL
              . simpa [hj, hjL] using k_nonneg X H j
            have hp := eq_of_sum_bound hg (i := i) (by
              have hf : univ.sum (k X H) = 8 := hd
              simp [sum_add_distrib, h.row_card, htwo, hf])
            have hn : Not (Membership.mem L i) := fun hL => disjoint_left.mp hdis hi hL
            simpa [hi, hn] using hp
          cases hs.small_neg c with
          | intro i hi =>
            cases hsingle i hi.1 (hall i hi.1) with
            | intro e he =>
              have hce : c = e := by
                by_contra hne
                have hh := hs.disjoint_neg c e hc.1 he.1 hne
                rw [hc.2.2.2, he.2.2.2, disjoint_self] at hh
                simp [hh] at htwo
              rw [<- hce, hi.2] at he
              omega
    . have hpar := hU.2
      rw [hu] at hpar
      have hg (i : Fin 12) :
          (if Membership.mem (compl R) i then (1 : Int) else 0) <= k X H i := by
        by_cases hi : Membership.mem (compl R) i
        . simpa [hi] using positive_of_odd (k_nonneg X H i) (by simp [hpar, hi])
        . simpa [hi] using k_nonneg X H i
      have hprofile (i : Fin 12) : k X H i = if Membership.mem (compl R) i then 1 else 0 :=
        eq_of_sum_bound hg (by
          rw [sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_one, hcard]
          exact hd.le) i
      have hne : (compl R).Nonempty := card_pos.mp (by omega)
      cases hne with
      | intro i hi =>
        cases edit_column_of_one (show k X H i = 1 by simp [hprofile, hi]) with
        | intro c hc =>
          have hagree (j : Fin 12) (hj : Membership.mem R j) : X j c = X i c := by
            have hij : Ne i j := fun he =>
              mem_compl.mp hi (Eq.mp (congrArg (Membership.mem R) he.symm) hj)
            have hzero : k X H j = 0 := by simp [hprofile, hj]
            have hp := dot_of_one_edit h.sign hh hc hzero hij
            rw [rowDot_comm X i j, cut_dot h.row_defect hj (mem_compl.mp hi)] at hp
            rcases h.sign i c with he | he <;> rcases h.sign j c with he' | he'
            all_goals (rw [he, he'] at hp; omega)
          cases hs.small_pos c with
          | intro j hj =>
            cases hs.small_neg c with
            | intro k hk =>
              have hpos := hagree j hj.1
              have hneg := hagree k hk.1
              omega

end OrderTwelve

end Levels
