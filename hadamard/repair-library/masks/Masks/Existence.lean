import Masks.Count
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A counting argument in the Boolean lattice of the prescribed square. -/

namespace Masks
open Finset
open scoped Classical
noncomputable section

variable {n r d : Nat} {H Y : Mat n} {R C : Finset (Fin n)} {S T M : Mask n}

theorem delta_eq_zero_iff : delta H Y = 0 <-> H = Y := by
  constructor
  . intro h
    ext i j
    have he := congrArg (fun X : Mat n => X i j) h
    simp only [delta_apply, Matrix.zero_apply] at he
    linarith
  . rintro rfl
    ext
    simp

theorem card_cells_pos {D : Mat n} : 0 < (cells D).card <-> Ne D 0 := by
  rw [card_pos]
  constructor
  . intro h e
    subst D
    simp [cells] at h
  . intro h
    by_contra he
    apply h
    ext i j
    by_contra hn
    exact he (Exists.intro (i,j) (mem_cells.mpr hn))

def supports (R C : Finset (Fin n)) (d : Nat) : Finset (Mask n) :=
  (R.product C).powerset.filter fun T =>
    exists D, IsDifference R C d D /\ cells D = T

theorem support_spec (h : Membership.mem (supports R C d) T) :
    T <= R.product C /\ T.card = d := by
  cases (mem_filter.mp h).2
  rename_i D hd
  rw [<- hd.2]
  exact And.intro hd.1.2.1 hd.1.1

theorem count_supports (hb : SparseRows) (hn : 0 < n)
    (hr : R.card = r) (hc : C.card = r) (d : Nat) :
    (supports R C d).card <= (2 * n^2 + 1) ^ (2 * (r * d / n)) := by
  choose f hf using fun i : supports R C d => (mem_filter.mp i.property).2
  have hi : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rw [<- (hf i).2, <- (hf j).2, h]
  simpa using count_differences hb hn hr hc f hi (fun i => (hf i).1)

/-- Pay for the union over the weights with one more letter. -/
theorem weight_bound (hb : SparseRows) (hn : 0 < n) (hr : R.card = r)
    (hc : C.card = r) (hd : 0 < d)
    (hlog : 3 * (r : Real) * Real.log (2 * (n : Real)^2 + 1) <= n * Real.log 2) :
    (2 * n^2 + 1) * (supports R C d).card <= 2 ^ d := by
  by_cases hh : (supports R C d).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hh, card_empty, mul_zero]
    exact Nat.zero_le _
  cases hh
  rename_i T hT
  cases (mem_filter.mp hT).2
  rename_i D hD
  cases record_exists hb hn hr hc hD.1
  rename_i w hw
  let t := r * d / n
  have ht : 0 < t := hw.pos (card_cells_pos.mp (by rw [hD.1.1]; exact hd))
  have ht' : (1 : Real) <= t := by exact_mod_cast ht
  have htn : (t : Real) * n <= r * d := by exact_mod_cast Nat.div_mul_le_self (r*d) n
  let A : Real := 2 * (n : Real)^2 + 1
  have ha : 0 <= Real.log A := Real.log_nonneg (by unfold A; nlinarith)
  have hle : (2 * (t : Real) + 1) * Real.log A <= d * Real.log 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n : Real) by positivity)
    calc
      _ <= (n : Real) * (3 * t * Real.log A) := by gcongr; linarith
      _ = (t : Real) * n * (3 * Real.log A) := by ring
      _ <= (r : Real) * d * (3 * Real.log A) := by gcongr
      _ = (d : Real) * (3 * r * Real.log A) := by ring
      _ <= (d : Real) * (n * Real.log 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have he : A ^ (2*t + 1) <= (2 : Real)^d := by
    apply (Real.log_le_log_iff (by unfold A; positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    exact hle
  apply le_trans (Nat.mul_le_mul_left _ (count_supports hb hn hr hc d))
  rw [mul_comm, <- pow_succ]
  unfold A at he
  exact_mod_cast he

def extensions (S T : Mask n) : Finset (Mask n) :=
  (SDiff.sdiff S T).powerset.image fun U => max U T

theorem mem_extensions (hs : M <= S) (ht : T <= M) :
    Membership.mem (extensions S T) M := by
  refine mem_image.mpr (Exists.intro (SDiff.sdiff M T) (And.intro ?_ ?_))
  . apply mem_powerset.mpr
    intro p hp
    have e := mem_sdiff.mp hp
    exact mem_sdiff.mpr (And.intro (hs e.1) e.2)
  . exact sdiff_union_of_subset ht

def badAt (R C : Finset (Fin n)) (d : Nat) :=
  (supports R C d).biUnion (extensions (R.product C))

def bad (R C : Finset (Fin n)) :=
  (Icc 1 (n^2)).biUnion (badAt R C)

theorem safe_of_not_bad (hs : M <= R.product C)
    (h : Not (Membership.mem (bad R C) M)) : Safe M := by
  intro H Y hH hY hM
  by_contra hne
  let D := delta H Y
  have hd : 0 < (cells D).card := card_cells_pos.mpr (mt delta_eq_zero_iff.mp hne)
  have hmax : (cells D).card <= n^2 := by
    simpa [Cell, sq] using (cells D).card_le_univ
  apply h
  refine mem_biUnion.mpr (Exists.intro (cells D).card
    (And.intro (mem_Icc.mpr (And.intro hd hmax)) ?_))
  refine mem_biUnion.mpr (Exists.intro (cells D) (And.intro ?_ (mem_extensions hs hM)))
  have hsub : cells D <= R.product C := le_trans hM hs
  refine mem_filter.mpr (And.intro (mem_powerset.mpr hsub) (Exists.intro D ?_))
  exact And.intro (And.intro rfl (And.intro hsub
    (Exists.intro H (Exists.intro Y (And.intro hH (And.intro hY rfl)))))) rfl

theorem card_badAt (hb : SparseRows) (hn : 0 < n) (hr : R.card = r)
    (hc : C.card = r) (hd : 0 < d)
    (hlog : 3 * (r : Real) * Real.log (2 * (n : Real)^2 + 1) <= n * Real.log 2) :
    (2 * n^2 + 1) * (badAt R C d).card <= 2 ^ (R.product C).card := by
  by_cases hh : (supports R C d).Nonempty
  case neg => simp [badAt, not_nonempty_iff_eq_empty.mp hh]
  have hle : d <= (R.product C).card := by
    cases hh
    rename_i T h
    rw [<- (support_spec h).2]
    exact card_le_card (support_spec h).1
  have hcount : (badAt R C d).card <=
      (supports R C d).card * 2 ^ ((R.product C).card - d) := by
    refine le_trans card_biUnion_le ?_
    conv_rhs => rw [<- Nat.nsmul_eq_mul, <- sum_const]
    apply sum_le_sum
    intro T hT
    apply le_trans card_image_le
    rw [card_powerset, card_sdiff_of_subset (support_spec hT).1, (support_spec hT).2]
  apply le_trans (Nat.mul_le_mul_left _ hcount)
  rw [<- mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ (weight_bound hb hn hr hc hd hlog))
  rw [<- pow_add, Nat.add_sub_of_le hle]

theorem few_bad (hb : SparseRows) (hn : 0 < n) (hr : R.card = r)
    (hc : C.card = r)
    (hlog : 3 * (r : Real) * Real.log (2 * (n : Real)^2 + 1) <= n * Real.log 2) :
    2 * (bad R C).card < (R.product C).powerset.card := by
  have hbound : (2 * n^2 + 1) * (bad R C).card <=
      n^2 * (R.product C).powerset.card := by
    apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
    rw [mul_sum, card_powerset]
    have eq : (Icc 1 (n^2)).card = n^2 := by simp [Nat.card_Icc]
    conv_rhs => lhs; rw [<- eq]
    conv_rhs => rw [<- Nat.nsmul_eq_mul, <- sum_const]
    exact sum_le_sum fun d hd => card_badAt hb hn hr hc (mem_Icc.mp hd).1 hlog
  have hp : 0 < (R.product C).powerset.card := by rw [card_powerset]; positivity
  by_contra! h
  nlinarith [Nat.mul_le_mul_left (n^2) h]


theorem complementary_safe (hb : SparseRows) (hn : 0 < n) (hr : R.card = r)
    (hc : C.card = r)
    (hlog : 3 * (r : Real) * Real.log (2 * (n : Real)^2 + 1) <= n * Real.log 2) :
    exists M, M <= R.product C /\ Safe M /\ Safe (SDiff.sdiff (R.product C) M) := by
  let S := R.product C
  let B := bad R C
  let U := max B (B.image (SDiff.sdiff S))
  have hlt : U.card < S.powerset.card := by
    refine lt_of_le_of_lt ?_ (few_bad hb hn hr hc hlog)
    rw [two_mul]
    exact le_trans (card_union_le _ _) (Nat.add_le_add_left card_image_le _)
  have hnsub : Not (S.powerset <= U) := fun h => (not_le.mpr hlt) (card_le_card h)
  cases Finset.not_subset.mp hnsub
  rename_i M hm
  have ms := mem_powerset.mp hm.1
  have hm1 : Not (Membership.mem B M) := fun h => hm.2 (mem_union.mpr (Or.inl h))
  have hm2 : Not (Membership.mem B (SDiff.sdiff S M)) := by
    intro h
    apply hm.2
    exact mem_union.mpr (Or.inr (mem_image.mpr (Exists.intro (SDiff.sdiff S M)
      (And.intro h (Finset.sdiff_sdiff_eq_self ms)))))
  exact Exists.intro M (And.intro ms (And.intro (safe_of_not_bad ms hm1)
    (safe_of_not_bad sdiff_subset hm2)))

theorem half_square (hb : SparseRows) (hn : 0 < n) (hr : r <= n)
    (hlog : 3 * (r : Real) * Real.log (2 * (n : Real)^2 + 1) <= n * Real.log 2) :
    exists M : Mask n, Safe M /\ r^2 <= 2 * M.card := by
  cases exists_subset_card_eq (show r <= (univ : Finset (Fin n)).card by simpa)
  rename_i R hr'
  cases complementary_safe hb hn hr'.2 hr'.2 hlog
  rename_i M hm
  have eq := card_sdiff_add_card_eq_card hm.1
  have hsq : (R.product R).card = r^2 := (card_product R R).trans (by rw [hr'.2, sq])
  rw [hsq] at eq
  by_cases big : r^2 <= 2 * M.card
  . exact Exists.intro M (And.intro hm.2.1 big)
  . exact Exists.intro _ (And.intro hm.2.2 (by omega))

theorem safe_singleton (hb : SparseRows) (hn : 1 < n) :
    exists M : Mask n, Safe M /\ M.card = 1 := by
  let i : Fin n := Fin.mk 0 (by omega)
  let R : Finset (Fin n) := {i}
  have hr : R.card = 1 := card_singleton i
  have he : (R.product R).card = 1 := (card_product R R).trans (by rw [hr, one_mul])
  refine Exists.intro (R.product R) (And.intro ?_ he)
  intro H Y hH hY hs
  by_contra hne
  have hd : 0 < (cells (delta H Y)).card := card_cells_pos.mpr (mt delta_eq_zero_iff.mp hne)
  have hu := card_le_card hs
  rw [he] at hu
  have hd' : IsDifference R R 1 (delta H Y) :=
    And.intro (by omega) (And.intro hs (Exists.intro H (Exists.intro Y
      (And.intro hH (And.intro hY rfl)))))
  cases record_exists hb (by omega) hr hr hd'
  rename_i w hw
  have ht := hw.pos (mt delta_eq_zero_iff.mp hne)
  rw [one_mul, Nat.div_eq_of_lt hn] at ht
  exact (Nat.lt_irrefl _) ht

theorem lower_bound (hb : SparseRows) (hn : 2 <= n) :
    exists M : Mask n, Safe M /\ (n : Real)^2 / (4608 * (Real.log n)^2) <= M.card := by
  have hn' : (2 : Real) <= n := by exact_mod_cast hn
  have hn0 : 0 < (n : Real) := by linarith
  have hlog2 : (1 : Real) / 2 <= Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : Real) < 2 by norm_num)
    linarith
  have hl : (1 : Real) / 2 <= Real.log n :=
    le_trans hlog2 (Real.log_le_log (by norm_num) hn')
  have hl0 : 0 < Real.log n := by linarith
  let z := (n : Real) / (24 * Real.log n)
  have hz : 0 < z := by unfold z; positivity
  have eq : (n : Real)^2 / (4608 * (Real.log n)^2) = z^2 / 8 := by
    unfold z
    field_simp
    ring
  rw [eq]
  by_cases hsmall : z < 2
  . cases safe_singleton hb hn
    rename_i M hM
    refine Exists.intro M (And.intro hM.1 ?_)
    rw [hM.2, Nat.cast_one]
    nlinarith
  let r := Nat.floor z
  have hr : (r : Real) <= z := Nat.floor_le hz.le
  have hr' : z < (r : Real) + 1 := Nat.lt_floor_add_one z
  have hrn : r <= n := by
    have h : (r : Real) <= n := by
      apply le_trans hr
      unfold z
      field_simp
      nlinarith
    exact_mod_cast h
  have hlogA : Real.log (2 * (n : Real)^2 + 1) <= 4 * Real.log n := by
    have h : 2 * (n : Real)^2 + 1 <= (n : Real)^4 := by
      have h2 : 4 <= (n : Real)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (n : Real))]
    simpa [Real.log_pow] using Real.log_le_log (by positivity) h
  have hrz : (r : Real) * (24 * Real.log n) <= n := by
    unfold z at hr
    field_simp at hr
    linarith
  have hlog : 3 * (r : Real) * Real.log (2 * (n : Real)^2 + 1) <= n * Real.log 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlogA (show (0 : Real) <= r by positivity),
      mul_le_mul_of_nonneg_left hlog2 hn0.le]
  cases half_square hb (by omega) hrn hlog
  rename_i M hM
  refine Exists.intro M (And.intro hM.1 ?_)
  have hsize : (r : Real)^2 <= 2 * (M.card : Real) := by exact_mod_cast hM.2
  have hle : z <= 2 * r := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 <= 2 * (r : Real) + z by positivity)]

end
end Masks
