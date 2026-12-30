module

public import Levels.Twelve
public import Mathlib.LinearAlgebra.Matrix.Rank
import Levels.Completion.Axis
import Levels.EditBound
import Levels.Parts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The endpoint with a four-row positive cut. -/

@[expose] public section

namespace NearMiss.Levels.OneCut
open Cutoff Finset Matrix
open Completion (signed_defect)
variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)}

private theorem compl_card (hn : n = 4 + 4 * q) (hR : R.card = 4) :
    ((compl R).card : Int) = 4 * (q : Int) := by
  have h := card_add_card_compl R
  rw [Fintype.card_fin, hR] at h
  omega

private theorem sign_sum_full {alpha : Type*} (S : Finset alpha) (f : alpha -> Int)
    (hf : forall i, Membership.mem S i -> f i = 1 \/ f i = -1)
    (hs : S.sum f = #S) : forall i, Membership.mem S i -> f i = 1 := by
  have h : (S.sum fun i => 1 - f i) = 0 := by simp [sum_sub_distrib, hs]
  have h' := (sum_eq_zero_iff_of_nonneg (fun i hi => by rcases hf i hi with hi|hi <;>
    simp [hi])).mp h
  intro i hi
  have := h' i hi
  omega

private theorem sum_column_const (C : Finset (Fin n)) (f : Fin n -> Int) (v : Int)
    (hf : forall i, f i = if Membership.mem C i then v else 0) :
    (univ.sum (fun i => f i)) = (C.card : Int)*v := by
  simp [hf]

private theorem atDistance_signed (X : Mat n) (a b : Fin n -> Bool) (t : Int) :
    atDistance (signed X a b) t <-> atDistance X t := by
  change (Membership.mem (distances (signed X a b)) t /\ _) <-> (Membership.mem (distances X) t /\ _)
  unfold minDist
  rw [sign_distances]

private theorem column_mod (hx : IsSign X) (i j : Fin n) :
    Dvd.dvd 4 (rowDot X.transpose i j - univ.sum (fun a => X a i) -
      univ.sum (fun a => X a j) + (n : Int)) := by
  have hh : Dvd.dvd 4 (univ.sum fun a => X a i * X a j - X a i - X a j + 1) := by
    apply dvd_sum
    intro a _
    rcases hx a i with h|h <;> rcases hx a j with h'|h' <;> rw [h, h'] <;> decide
  simpa only [rowDot, Matrix.transpose_apply, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hh

/-- A positive cut with a small part of four rows. -/
structure Cut (X : Mat n) (R : Finset (Fin n)) : Prop where
  card : R.card = 4
  entries : forall i j, defect X i j = base R i j

/-- Rank of the row Gram defect over the rationals. -/
noncomputable def defectRank (X : Mat n) : Nat :=
  ((defect X).map (fun x : Int => (x : Rat))).rank

private theorem tight_entries (hx : IsSign X) (hp : Partition X R) (hR : R.card = 4)
    (he : E X = 32 * ((n : Int) - 4)) : forall i j, |defect X i j| = base R i j := by
  let f (i j : Fin n) := defect X i j ^ 2 - base R i j ^ 2
  have hf (i j : Fin n) : 0 <= f i j := by
    have hd := hp.dots i j
    have hb : base R i j = 0 \/ base R i j = 2 := by unfold base; split <;> simp
    unfold f
    rcases hb with hb|hb
    . rw [hb]; simpa using sq_nonneg (defect X i j)
    have hd' : defect X i j <= -2 \/ 2 <= defect X i j := by omega
    rw [hb]; rcases hd' with hd'|hd' <;> nlinarith
  have hz : (univ.sum (fun i => univ.sum (fun j => f i j))) = 0 := by
    simp only [f, sum_sub_distrib, <- E_defect hx, cut_mass, he, hR]
    push_cast
    ring
  intro i j
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg (s := univ) (fun j _ => hf i j))).mp hz i (mem_univ i)
  have h' := (sum_eq_zero_iff_of_nonneg (fun j _ => hf i j)).mp h j (mem_univ j)
  unfold f at h'
  rw [<- sq_abs] at h'
  have hb : 0 <= base R i j := by unfold base; split <;> decide
  nlinarith [abs_nonneg (defect X i j)]

private theorem cross_minor (hr : defectRank X = 2)
    (hz : forall i j, |defect X i j| = base R i j)
    {i0 i1 j0 j1 : Fin n} (hi0 : Membership.mem R i0) (hi1 : Membership.mem R i1)
    (hj0 : Not (Membership.mem R j0)) (hj1 : Not (Membership.mem R j1)) :
    defect X i0 j0 * defect X i1 j1 = defect X i0 j1 * defect X i1 j0 := by
  -- A two-by-two cross minor appears twice in the corresponding defect determinant.
  let A := (defect X).map (fun x : Int => (x : Rat))
  let e : Fin 4 -> Fin n := ![i0, i1, j0, j1]
  let u : Rat := defect X i0 j0
  let v : Rat := defect X i0 j1
  let w : Rat := defect X i1 j0
  let z : Rat := defect X i1 j1
  have same (i j : Fin n) (h : Membership.mem R i <-> Membership.mem R j) : defect X i j = 0 :=
    abs_eq_zero.mp (by simpa [base, h] using hz i j)
  have hm : A.submatrix e e = !![0, 0, u, v; 0, 0, w, z; u, w, 0, 0; v, z, 0, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [A, e, u, v, w, z, defect_comm X j0 i0,
        defect_comm X j0 i1, defect_comm X j1 i0, defect_comm X j1 i1, *]
  have hd : (A.submatrix e e).det = 0 := by
    by_contra h
    have ha := rank_submatrix_le_of_finite_width A e e
    rw [rank_of_det_ne_zero h, Fintype.card_fin, show A.rank = 2 from hr] at ha
    omega
  have hs : (A.submatrix e e).det = (u*z - v*w)^2 := by
    rw [hm, det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    simp [det_fin_three, Fin.succAbove, Fin.lt_def]
    ring
  have h : u*z - v*w = 0 := by rw [hs, pow_two, mul_eq_zero] at hd; exact hd.elim id id
  have h := sub_eq_zero.mp h
  dsimp [u, v, w, z] at h
  exact_mod_cast h

/-- Tightness of the parity bound and rank two give a positive cut after row signing. -/
theorem of_partition (hx : IsSign X) (hp : Partition X R) (hR : R.card = 4)
    (he : E X = 32 * ((n : Int) - 4)) (hr : defectRank X = 2) :
    Exists fun a : Fin n -> Bool => Cut (signed X a (fun _ => false)) R := by
  classical
  have hz := tight_entries hx hp hR he
  have hT : 0 < (compl R).card := by
    have h := card_add_card_compl R
    have hs := hp.small
    rw [Fintype.card_fin, hR] at h
    omega
  cases card_pos.mp (show 0 < R.card by omega)
  rename_i i0 hi0
  cases card_pos.mp hT
  rename_i j0 hj0
  have hj0 := mem_compl.mp hj0
  have cross (i j : Fin n) (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) :
      defect X i j = 2 \/ defect X i j = -2 :=
    (abs_eq (by decide : (0 : Int) <= 2)).mp (by simpa [base, hi, hj] using hz i j)
  let a (i : Fin n) : Bool :=
    if Membership.mem R i then decide (defect X i j0 < 0)
    else decide (defect X i0 i * defect X i0 j0 < 0)
  have pos (i j : Fin n) (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) :
      defect (signed X a (fun _ => false)) i j = 2 := by
    have hm := cross_minor hr hz hi0 hi hj0 hj
    rw [signed_defect]
    rcases cross i0 j0 hi0 hj0 with h0|h0 <;>
      rcases cross i j0 hi hj0 with h1|h1 <;>
      rcases cross i0 j hi0 hj with h2|h2 <;>
      rw [h0, h1, h2] at hm <;>
      simp [a, hi, hj, h0, h1, h2] <;> omega
  refine Exists.intro a (Cut.mk hR (fun i j => ?_))
  by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j
  . have h : defect X i j = 0 := by simpa [base, hi, hj] using hz i j
    simp [signed_defect, base, hi, hj, h]
  . simpa [base, hi, hj] using pos i j hi hj
  . rw [defect_comm]
    simpa [base, hi, hj] using pos j i hj hi
  . have h : defect X i j = 0 := by simpa [base, hi, hj] using hz i j
    simp [signed_defect, base, hi, hj, h]

private theorem Cut.dot (h : Cut X R) (i j : Fin n) :
    rowDot X i j = (if i = j then (n : Int) else 0) + base R i j := by
  simpa [defect_eq, sub_eq_iff_eq_add, add_comm] using h.entries i j

private theorem Cut.energy (hx : IsSign X) (h : Cut X R) :
    E X = 32 * ((n : Int) - 4) := by
  rw [E_defect hx]
  simpa only [h.entries, h.card, Nat.cast_ofNat, show (8 : Int) * 4 = 32 by decide]
    using cut_mass R

/-- Flip precisely the signs in the given row by column rectangle. -/
def rectangle (X : Mat n) (R C : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j => if Membership.mem R i /\ Membership.mem C j then -X i j else X i j

private theorem rectangle_d (hx : IsSign X) (R C : Finset (Fin n)) :
    d X (rectangle X R C) = (R.card : Int) * C.card := by
  rw [d_sum]
  simp only [rectangle, Matrix.of_apply]
  have h (i c : Fin n) :
      Ne (X i c) (if Membership.mem R i /\ Membership.mem C c then -X i c else X i c) <->
        Membership.mem R i /\ Membership.mem C c := by
    by_cases hc : Membership.mem R i /\ Membership.mem C c
    . rcases hx i c with h|h <;> simp [hc, h]
    . simp [hc]
  simp_rw [h]
  have hs (i : Fin n) :
      univ.sum (fun (c : Fin n) => if Membership.mem R i /\ Membership.mem C c then (1 : Int) else 0) =
        if Membership.mem R i then (C.card : Int) else 0 := by
    by_cases hi : Membership.mem R i <;> simp [hi]
  simp [hs]

private theorem rectangle_sign (hx : IsSign X) (R C : Finset (Fin n)) :
    IsSign (rectangle X R C) := by
  intro i j
  by_cases h : Membership.mem R i /\ Membership.mem C j <;>
    rcases hx i j with h'|h' <;> simp [rectangle, h, h']

private theorem rectangle_repair (hx : IsSign X) (h : Cut X R)
    (hc : forall i, Membership.mem R i -> forall j, Not (Membership.mem R j) ->
      C.sum (fun c => X i c * X j c) = 1) :
    IsHadamard (rectangle X R C) := by
  let H := rectangle X R C
  have hh := rectangle_sign hx R C
  have same (i j : Fin n) (he : Membership.mem R i <-> Membership.mem R j) : rowDot H i j = rowDot X i j := by
    apply sum_congr rfl
    intro c _
    by_cases hi : Membership.mem R i
    . simp [H, rectangle, hi, he.mp hi]; split <;> ring
    . have hj : Not (Membership.mem R j) := fun hj => hi (he.mpr hj)
      simp [H, rectangle, hi, hj]
  have cross (i j : Fin n) (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) : rowDot H i j = 0 := by
    have hne : Ne i j := by rintro rfl; exact hj hi
    have hd := h.dot i j
    simp [base, hi, hj, hne] at hd
    have hp (c : Fin n) : H i c * H j c =
        X i c * X j c - 2 * (if Membership.mem C c then X i c * X j c else 0) := by
      by_cases hm : Membership.mem C c
      . simp [H, rectangle, hi, hj, hm]; ring
      . simp [H, rectangle, hi, hj, hm]
    simp only [rowDot, hp, sum_sub_distrib, <- mul_sum, sum_ite_mem_eq]
    change rowDot X i j - 2 * (C.sum (fun c => X i c * X j c)) = 0
    rw [hd, hc i hi j hj]
    decide
  refine And.intro hh ?_
  ext i j
  rw [<- rowDot_eq_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j
  . rw [same i j (by simp [hi, hj]), h.dot]
    simp [base, hi, hj]
  . have he : Ne i j := by rintro rfl; exact hj hi
    change rowDot H i j = _
    simp [cross i j hi hj, he]
  . have he : Ne i j := by rintro rfl; exact hi hj
    change rowDot H i j = _
    simp [rowDot_comm H i j, cross j i hj hi, he]
  . rw [same i j (by simp [hi, hj]), h.dot]
    simp [base, hi, hj]

private theorem all_small_edit (hn : n = 4 + 4*q) (hq : 2 <= q)
    (hx : IsSign X) (h : Cut X R) (hh : IsHadamard H) (hd : d X H <= 4) :
    forall i, Membership.mem R i -> 1 <= k X H i := by
  intro i hi
  by_contra! hki
  have hki' : k X H i = 0 := by have := k_nonneg X H i; omega
  have ht (j : Fin n) (hj : Membership.mem (compl R) j) : 1 <= k X H j := by
    have hj := mem_compl.mp hj
    have hne : Ne i j := by rintro rfl; exact hj hi
    have hb := abs_rowDot_le hx hh hne
    rw [h.dot] at hb
    simp [base, hi, hj, hne, hki'] at hb
    omega
  have hs : (((compl R)).card : Int) <= d X H := by
    calc
      _ = ((compl R).sum (fun j => (1 : Int))) := by simp
      _ <= ((compl R).sum (fun j => k X H j)) := sum_le_sum ht
      _ <= _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => k_nonneg X H i)
  rw [compl_card hn h.card] at hs
  omega

private theorem distance_ge_four (hn : n = 4 + 4*q) (hq : 2 <= q)
    (hx : IsSign X) (h : Cut X R) (hh : IsHadamard H) : 4 <= d X H := by
  by_contra! hd
  have ht := all_small_edit hn hq hx h hh hd.le
  have hs : (R.sum (fun i => (1 : Int))) <= d X H :=
    (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => k_nonneg X H i))
  simp [h.card] at hs
  omega

private def colSum (X : Mat n) (S : Finset (Fin n)) (j : Fin n) : Int :=
  S.sum (fun i => X i j)

private theorem mul_colSum (D X : Mat n) (S : Finset (Fin n)) (i : Fin n) :
    (mulVec D (colSum X S)) i = S.sum ((D * X.transpose) i) := by
  simp only [mulVec, dotProduct, colSum, mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
  exact sum_comm

private theorem colSum_dot (X : Mat n) (S : Finset (Fin n)) (f : Fin n -> Int) :
    dotProduct (colSum X S) f = S.sum (mulVec X f) := by
  simp only [mulVec, dotProduct, colSum, sum_mul]
  exact sum_comm

private theorem sum_cut (R S : Finset (Fin n)) (i : Fin n)
    (h : forall j, Membership.mem S j -> (Membership.mem R j <-> Not (Membership.mem R i))) :
    S.sum (base R i) = 2 * (S.card : Int) := by
  calc
    _ = S.sum (fun _ => (2 : Int)) := by
      apply sum_congr rfl
      intro j hj
      by_cases hi : Membership.mem R i <;> simp [base, hi, h j hj]
    _ = _ := by simp [mul_comm]

private theorem base_small_sum (R : Finset (Fin n)) (i : Fin n) :
    R.sum (base R i) = if Membership.mem R i then 0 else 2 * (R.card : Int) := by
  by_cases hi : Membership.mem R i
  . rw [ite_eq_left hi]
    exact sum_eq_zero fun j hj => by simp [base, hi, hj]
  . rw [ite_eq_right hi]
    exact sum_cut R R i (fun j hj => by simp [hi, hj])

private theorem base_large_sum (R : Finset (Fin n)) (i : Fin n) :
    (compl R).sum (base R i) = if Membership.mem R i then 2 * ((compl R).card : Int) else 0 := by
  by_cases hi : Membership.mem R i
  . rw [ite_eq_left hi]
    exact sum_cut R (compl R) i (fun j hj => by simp [hi, mem_compl.mp hj])
  . rw [ite_eq_right hi]
    exact sum_eq_zero fun j hj => by simp [base, hi, mem_compl.mp hj]

private theorem row_small (h : Cut X R) (i : Fin n) :
    (mulVec X (colSum X R)) i = if Membership.mem R i then (n : Int) else 8 := by
  rw [mul_colSum]
  simp only [<- rowDot_eq_mul, h.dot, sum_add_distrib, base_small_sum, h.card]
  by_cases hi : Membership.mem R i <;> simp [hi]

private theorem row_large (hn : n = 4 + 4*q) (h : Cut X R) (i : Fin n) :
    (mulVec X (colSum X (compl R))) i = if Membership.mem R i then 8 * (q : Int) else (n : Int) := by
  rw [mul_colSum]
  simp only [<- rowDot_eq_mul, h.dot, sum_add_distrib, base_large_sum, compl_card hn h.card]
  by_cases hi : Membership.mem R i
  . simp [hi]; ring
  . simp [hi]

private theorem mul_defect_colSum (X : Mat n) (S : Finset (Fin n)) (j : Fin n) :
    (mulVec (defect X.transpose) (colSum X S)) j =
      univ.sum (fun i => X i j * S.sum (defect X i)) := by
  rw [mul_colSum, intertwine X.transpose, Matrix.transpose_transpose]
  change (S.sum (fun x => univ.sum (fun i => X i j * defect X i x))) = _
  simp_rw [mul_sum]
  exact sum_comm

private theorem col_defect_small (h : Cut X R) :
    mulVec (defect X.transpose) (colSum X R) = HSMul.hSMul (8 : Int) (colSum X (compl R)) := by
  funext j
  simp only [mul_defect_colSum, h.entries, base_small_sum, h.card]
  rw [<- sum_add_sum_compl R]
  rw [sum_eq_zero (s := R) (fun i hi => by simp [hi]), zero_add]
  simp only [Pi.smul_apply, smul_eq_mul, colSum, mul_sum]
  exact sum_congr rfl (fun i hi => by simp [mem_compl.mp hi, mul_comm])

private theorem col_defect_large (hn : n = 4 + 4*q) (h : Cut X R) :
    mulVec (defect X.transpose) (colSum X (compl R)) = HSMul.hSMul (8 * (q : Int)) (colSum X R) := by
  funext j
  simp only [mul_defect_colSum, h.entries, base_large_sum, compl_card hn h.card]
  rw [<- sum_add_sum_compl R]
  rw [sum_eq_zero (s := (compl R)) (fun i hi => by simp [mem_compl.mp hi]), add_zero]
  simp only [Pi.smul_apply, smul_eq_mul, colSum, mul_sum]
  exact sum_congr rfl (fun i hi => by simp [hi]; ring)

private theorem sum2_scale (c : Int) (f : Fin n -> Fin n -> Int) :
    univ.sum (fun i => univ.sum (fun j => c * f i j)) =
      c * univ.sum (fun i => univ.sum (fun j => f i j)) := by
  simp only [mul_sum]

private theorem sum2_prod (f g : Fin n -> Int) :
    univ.sum (fun i => univ.sum (fun j => f i * g j)) =
      univ.sum f * univ.sum g := by
  rw [sum_mul]
  simp_rw [mul_sum]

private theorem outer_defect (B : Mat n) (u v : Fin n -> Int) (t Q : Int)
    (hB : forall i j, B i j = B j i)
    (he : (univ.sum (fun i => univ.sum (fun j => B i j ^ 2))) = 128*Q)
    (hu : dotProduct u u = 16*t^2) (hv : dotProduct v v = 16*Q*t^2) (huv : dotProduct u v = 0)
    (hBu : mulVec B u = HSMul.hSMul (8 : Int) v) :
    forall i j, 2*t^2*B i j = u i * v j + v i * u j := by
  -- The squared Frobenius norm of the difference vanishes.
  let f (i j : Fin n) := (2*t^2*B i j - u i * v j - v i * u j)^2
  have hmix : (univ.sum (fun i => univ.sum (fun j => B i j * (v i * u j)))) = 8 * (dotProduct v v) := by
    calc
      _ = univ.sum (fun i => v i * (mulVec B u) i) := by
        apply sum_congr rfl
        intro i _
        simp only [mulVec, dotProduct, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        simp only [hBu, Pi.smul_apply, smul_eq_mul, dotProduct, mul_sum]
        exact sum_congr rfl fun i _ => by ring
  have hmix' : (univ.sum (fun i => univ.sum (fun j => B i j * (u i * v j)))) = 8 * (dotProduct v v) := by
    rw [<- hmix, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hB j i]; ring
  have hf (i j : Fin n) : f i j =
      4*t^4*(B i j ^ 2) - 4*t^2*(B i j * (u i * v j)) - 4*t^2*(B i j * (v i * u j)) +
      u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2 + 2*((u i * v i) * (u j * v j)) := by
    dsimp [f]; ring
  have hsum : (univ.sum (fun i => univ.sum (fun j => f i j))) = 0 := by
    have huu : (univ.sum (fun i => u i ^ 2)) = 16*t^2 := by simpa [dotProduct, pow_two] using hu
    have hvv : (univ.sum (fun i => v i ^ 2)) = 16*Q*t^2 := by simpa [dotProduct, pow_two] using hv
    simp only [hf, sum_add_distrib, sum_sub_distrib, sum2_scale, he, hmix, hmix',
      sum2_prod, huu, hvv, hv, show (univ.sum (fun i => u i * v i)) = 0 from huv]
    ring
  intro i j
  have hrow := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ =>
    sum_nonneg (s := univ) (fun j _ => sq_nonneg _))).mp hsum i (mem_univ i)
  have hzero := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ =>
    sq_nonneg _)).mp hrow j (mem_univ j)
  change (2*t^2*B i j - u i * v j - v i * u j)^2 = 0 at hzero
  rw [pow_two, mul_eq_zero] at hzero
  omega

private structure ColumnData (X : Mat n) (R : Finset (Fin n)) (q : Nat) where
  s : Fin n -> Int
  l : Fin n -> Int
  small : forall j, colSum X R j = s j + l j
  large : forall j, colSum X (compl R) j = (q : Int) * s j + l j
  disjoint : forall j, s j = 0 \/ l j = 0
  mul_s : forall i, (mulVec X s) i = 4
  mul_l : forall i, (mulVec X l) i = if Membership.mem R i then 4 * (q : Int) else 4
  norm_s : (univ.sum (fun j => s j ^ 2)) = 16
  norm_l : (univ.sum (fun j => l j ^ 2)) = 16 * (q : Int)
  col_defect : forall i j, 2 * defect X.transpose i j = s i * l j + l i * s j

private noncomputable def columnData (hn : n = 4 + 4*q) (hq : 2 <= q)
    (hx : IsSign X) (h : Cut X R) : ColumnData X R q := by
  classical
  let Q : Int := q
  let t : Int := Q - 1
  have ht : Ne t 0 := by dsimp [t, Q]; omega
  have hn' : (n : Int) = 4 + 4*Q := by dsimp [Q]; exact_mod_cast hn
  let a := colSum X R
  let b := colSum X (compl R)
  let u := b - a
  let v := HSMul.hSMul Q a - b
  have aa : dotProduct a a = 4*(n : Int) := by
    rw [colSum_dot]
    exact (sum_congr rfl (fun i hi => (row_small h i).trans (ite_eq_left hi))).trans (by
      simp [h.card])
  have bb : dotProduct b b = 4*Q*(n : Int) := by
    rw [colSum_dot]
    exact (sum_congr rfl (fun i hi => (row_large hn h i).trans (ite_eq_right (mem_compl.mp hi)))).trans (by
      simp [compl_card hn h.card, Q])
  have ab : dotProduct a b = 32*Q := by
    rw [colSum_dot]
    exact (sum_congr rfl (fun i hi => (row_large hn h i).trans (ite_eq_left hi))).trans (by
      simp [h.card, Q]; ring)
  have ba : dotProduct b a = 32*Q := (dotProduct_comm b a).trans ab
  have hu : dotProduct u u = 16*t^2 := by
    simp only [u, sub_dotProduct, dotProduct_sub, aa, bb, ab, ba, hn', t]
    ring
  have hv : dotProduct v v = 16*Q*t^2 := by
    simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, aa, bb, ab, ba, hn', t]
    ring
  have huv : dotProduct u v = 0 := by
    simp only [u, v, sub_dotProduct, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, aa, bb, ab, ba, hn']
    ring
  have hb : mulVec (defect X.transpose) u = HSMul.hSMul (8 : Int) v := by
    rw [show u = b - a from rfl, mulVec_sub, col_defect_small h, col_defect_large hn h]
    ext j
    simp [v, a, b, Q, Pi.smul_apply]
    ring
  have he : (univ.sum (fun i => univ.sum (fun j => defect X.transpose i j ^ 2))) = 128*Q := by
    rw [<- E_defect hx.transpose, E_transpose hx, h.energy hx, hn']
    ring
  have hout := outer_defect (defect X.transpose) u v t Q (defect_comm X.transpose) he hu hv huv hb
  have hd (j : Fin n) : u j = 0 \/ v j = 0 := by
    have hz := hout j j
    rw [defect_self hx.transpose] at hz
    apply mul_eq_zero.mp
    nlinarith only [hz]
  have huv' (j : Fin n) : u j + v j = t * a j := by
    simp [u, v, t]
    ring
  let s (j : Fin n) := if u j = 0 then 0 else a j
  let l (j : Fin n) := if u j = 0 then a j else 0
  have hsa (j : Fin n) : s j + l j = a j := by by_cases h : u j = 0 <;> simp [s, l, h]
  have hs : u = HSMul.hSMul t s := by
    funext j
    by_cases h : u j = 0
    . simp [s, h]
    . have hz := (hd j).resolve_left h
      simpa [s, h, hz, Pi.smul_apply, smul_eq_mul] using huv' j
  have hl : v = HSMul.hSMul t l := by
    funext j
    by_cases h : u j = 0
    . simpa [l, h, Pi.smul_apply, smul_eq_mul] using huv' j
    . simp [l, h, (hd j).resolve_left h]
  have hscale (w w' : Fin n -> Int) (hww : w = HSMul.hSMul t w') (N : Int)
      (hw : dotProduct w w = t^2*N) : (univ.sum (fun j => w' j ^ 2)) = N := by
    rw [hww, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hw
    have hz : t^2 * (dotProduct w' w') = t^2*N := by linear_combination hw
    have hz := (mul_right_inj' (pow_ne_zero 2 ht)).mp hz
    simpa [dotProduct, pow_two] using hz
  refine ColumnData.mk s l (fun j => (hsa j).symm) ?_ ?_ ?_ ?_
    (hscale u s hs 16 (by rw [hu]; ring))
    (hscale v l hl (16*Q) (by rw [hv]; ring)) ?_
  . intro j
    have he := congrFun hs j
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
    change b j = Q*s j + l j
    linear_combination he - hsa j
  . intro j
    by_cases h : u j = 0 <;> simp [s, l, h]
  . intro i
    have he : (mulVec X u) i = t*4 := by
      simp only [u, mulVec_sub, Pi.sub_apply, a, b, row_small h, row_large hn h i, hn', t]
      by_cases hi : Membership.mem R i <;> simp [hi, Q] <;> ring
    rw [hs, mulVec_smul, Pi.smul_apply, smul_eq_mul] at he
    exact (mul_right_inj' ht).mp he
  . intro i
    have he : (mulVec X v) i = t * (if Membership.mem R i then 4*Q else 4) := by
      simp only [v, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        a, b, row_small h, row_large hn h i, hn', t]
      by_cases hi : Membership.mem R i <;> simp [hi, Q] <;> ring
    rw [hl, mulVec_smul, Pi.smul_apply, smul_eq_mul] at he
    exact (mul_right_inj' ht).mp he
  . intro i j
    have he := hout i j
    rw [hs, hl] at he
    simp only [Pi.smul_apply, smul_eq_mul] at he
    apply (mul_right_inj' (pow_ne_zero 2 ht)).mp
    linear_combination he

private theorem score_small (h : Cut X R) (hi : Membership.mem R i) (c : Fin n) :
    score X i c = X i c * (2*colSum X (compl R) c) := by
  rw [score, Matrix.mul_apply, <- sum_add_sum_compl R]
  simp only [h.entries]
  rw [sum_eq_zero (s := R) (fun j hj => by simp [base, hi, hj]), zero_add]
  simp only [colSum, mul_sum]
  exact sum_congr rfl fun j hj => by simp [base, hi, mem_compl.mp hj]

private theorem distance_ge_large (hn : n = 4 + 4*q) (hq : 2 <= q) (hx : IsSign X)
    (h : Cut X R) (hb : forall c, |colSum X (compl R) c| < 4*(q : Int))
    (hh : IsHadamard H) : (n : Int) - 4 <= d X H := by
  have hfour := distance_ge_four hn hq hx h hh
  have h' : 4 < d X H := by
    by_contra! hd
    have he := all_small_edit hn hq hx h hh hd
    have hone : Exists fun i => Membership.mem R i /\ k X H i = 1 := by
      by_contra! ha
      have ht (i : Fin n) (hi : Membership.mem R i) : 2 <= k X H i := by
        have := he i hi
        have := ha i hi
        omega
      have ht' : (R.sum (fun i => (2 : Int))) <= d X H :=
        (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => k_nonneg X H i))
      simp [h.card] at ht'
      omega
    cases hone
    rename_i i hi
    cases hi
    rename_i hi hk
    cases one_edit_bound hx hh hk
    rename_i c hc
    rw [score_small h hi] at hc
    have hb' := abs_lt.mp (hb c)
    rcases hx i c with hs|hs <;> rw [hs] at hc <;> omega
  by_contra! hd
  have hu := (Sharp.bounds hx hh).1
  rw [h.energy hx] at hu
  nlinarith [mul_pos (show 0 < d X H - 4 by omega)
    (show 0 < (n : Int) - 4 - d X H by omega)]

private theorem normalized_classify (hn : n = 4 + 4*q) (hq : 2 <= q) (hx : IsSign X)
    (h : Cut X R) (ha : forall c, 0 <= colSum X R c) :
    ((Exists fun c => IsHadamard (rectangle X R {c})) /\ atDistance X 4) \/
    (q % 2 = 1 /\ (Exists fun C => C.card = q /\ IsHadamard (rectangle X R C)) /\
      atDistance X ((n : Int) - 4)) \/
    (q % 2 = 0 /\ Exists fun C => _root_.Levels.PositiveHallDefect X R C) := by
  classical
  let D := columnData hn hq hx h
  have vals (j : Fin n) :
      (D.s j = 0 \/ D.s j = 2 \/ D.s j = 4) /\ (D.l j = 0 \/ D.l j = 2 \/ D.l j = 4) := by
    have hv := Tight.small_four hx.transpose h.card j
    change colSum X R j = 0 \/ |colSum X R j| = 2 \/ |colSum X R j| = 4 at hv
    rw [abs_of_nonneg (ha j)] at hv
    have hsum := D.small j
    rcases D.disjoint j with hh|hh <;> omega
  by_cases hs : Exists fun c => D.s c = 4
  . cases hs
    rename_i c hc
    have hsum := sum_erase_add univ (fun j => D.s j ^ 2) (mem_univ c)
    rw [D.norm_s, hc] at hsum
    have hz : ((univ.erase c).sum (fun j => D.s j ^ 2)) = 0 := by linarith
    have hz' (j : Fin n) (hj : Ne j c) : D.s j = 0 := by
      have h := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (D.s j))).mp hz j
        (mem_erase.mpr (And.intro hj (mem_univ j)))
      rw [pow_two, mul_eq_zero] at h
      exact h.elim id id
    have hcol (i : Fin n) : X i c = 1 := by
      have he := D.mul_s i
      change (univ.sum (fun j => X i j * D.s j)) = 4 at he
      rw [sum_eq_single c (fun j _ hj => by rw [hz' j hj, mul_zero])
        (fun h => False.elim (h (mem_univ c))), hc] at he
      omega
    have hh : IsHadamard (rectangle X R {c}) :=
      rectangle_repair hx h (fun i _ j _ => by simp [hcol])
    exact Or.inl (And.intro (Exists.intro c hh) (distance_of_witness hh
      (by simp [rectangle_d hx, h.card]) (fun _ => distance_ge_four hn hq hx h)))
  let S := univ.filter (fun j => Ne (D.s j) 0)
  have sv (j : Fin n) : D.s j = if Membership.mem S j then 2 else 0 := by
    rcases (vals j).1 with hj|hj|hj
    . simp [S, hj]
    . simp [S, hj]
    . exact False.elim (hs (Exists.intro j hj))
  have lvS (j : Fin n) (hj : Membership.mem S j) : D.l j = 0 := by
    have hj' : Ne (D.s j) 0 := (mem_filter.mp hj).2
    exact (D.disjoint j).resolve_left hj'
  have hS : S.card = 4 := by
    have he := sum_column_const S (fun j => D.s j ^ 2) 4
      (fun j => by by_cases hj : Membership.mem S j <;> simp [sv j, hj])
    rw [D.norm_s] at he
    omega
  cases card_pos.mp (show 0 < S.card by omega)
  rename_i c hc
  have col (j : Fin n) : (univ.sum (fun i => X i j)) = ((q : Int) + 1)*D.s j + 2*D.l j := by
    rw [<- sum_add_sum_compl R]
    change colSum X R j + colSum X (compl R) j = _
    rw [D.small, D.large]
    ring
  -- Comparing a column in S with one outside S forces the latter sum modulo four.
  have lm (j : Fin n) (hj : Not (Membership.mem S j)) : Dvd.dvd 4 (D.l j - 2*((q : Int)+1)) := by
    have hne : Ne c j := by rintro rfl; exact hj hc
    have hd := D.col_defect c j
    have hmod := column_mod hx c j
    have hc' : D.s c = 2 := by simp [sv c, hc]
    have hj' : D.s j = 0 := by simp [sv j, hj]
    rw [hc', lvS c hc, hj', defect_eq] at hd
    rw [col c, col j, hc', lvS c hc, hj'] at hmod
    simp only [hne, ite_false, sub_zero, mul_zero, add_zero, zero_add] at hd hmod
    rcases (vals j).2 with he|he|he <;> (rw [he] at hd hmod; rw [he]; omega)
  by_cases hq' : q % 2 = 0
  . have lv (j : Fin n) (hj : Not (Membership.mem S j)) : D.l j = 2 := by
      have hm := lm j hj
      rcases (vals j).2 with h'|h'|h' <;> omega
    refine Or.inr (Or.inr (And.intro hq' (Exists.intro S
      (_root_.Levels.PositiveHallDefect.mk hx (by omega) (by omega) h.card hS h.entries ?_))))
    intro i j
    have hd := D.col_defect i j
    by_cases hi : Membership.mem S i <;> by_cases hj : Membership.mem S j
    . simp [sv i, sv j, hi, hj, lvS i hi, lvS j hj] at hd
      simp [hi, hj, hd]
    . simp [sv i, sv j, hi, hj, lvS i hi, lv j hj] at hd
      simp [hi, hj]; omega
    . simp [sv i, sv j, hi, hj, lv i hi, lvS j hj] at hd
      simp [hi, hj]; omega
    . simp [sv i, sv j, hi, hj, lv i hi, lv j hj] at hd
      simp [hi, hj, hd]
  . have hodd : q % 2 = 1 := by omega
    have lv (j : Fin n) : D.l j = 0 \/ D.l j = 4 := by
      by_cases hj : Membership.mem S j
      . exact Or.inl (lvS j hj)
      . have hm := lm j hj
        rcases (vals j).2 with h'|h'|h' <;> omega
    let C := univ.filter (fun j => D.l j = 4)
    have lv' (j : Fin n) : D.l j = if Membership.mem C j then 4 else 0 := by
      rcases lv j with h'|h' <;> simp [C, h']
    have hC : C.card = q := by
      have he := sum_column_const C (fun j => D.l j ^ 2) 16
        (fun j => by by_cases hj : Membership.mem C j <;> simp [lv' j, hj])
      rw [D.norm_l] at he
      omega
    have ha4 (c : Fin n) (hc : Membership.mem C c) : colSum X R c = 4 := by
      have hl : D.l c = 4 := (mem_filter.mp hc).2
      rw [D.small, (D.disjoint c).resolve_right (by omega), hl, zero_add]
    have hpos (i : Fin n) (hi : Membership.mem R i) (c : Fin n) (hc : Membership.mem C c) : X i c = 1 :=
      sign_sum_full R (fun j => X j c) (fun i _ => hx i c) (by simpa [h.card, colSum] using ha4 c hc) i hi
    have hsum (j : Fin n) (hj : Not (Membership.mem R j)) : (C.sum (fun c => X j c)) = 1 := by
      have he := D.mul_l j
      change (univ.sum (fun c => X j c * D.l c)) = _ at he
      rw [ite_eq_right hj] at he
      simp only [lv', mul_ite, mul_zero, sum_ite_mem_eq, <- sum_mul] at he
      omega
    have hh : IsHadamard (rectangle X R C) := by
      apply rectangle_repair hx h
      intro i hi j hj
      calc
        _ = C.sum (fun c => X j c) := sum_congr rfl (fun c hc => by rw [hpos i hi c hc, one_mul])
        _ = 1 := hsum j hj
    have hb (c : Fin n) : |colSum X (compl R) c| < 4*(q : Int) := by
      rw [D.large, abs_lt]
      by_cases hc : Membership.mem S c
      . simp [sv c, hc, lvS c hc]; omega
      . simp [sv c, hc]; rcases lv c with h'|h' <;> omega
    have hd : d X (rectangle X R C) = (n : Int) - 4 := by
      rw [rectangle_d hx R C, h.card, hC]
      omega
    exact Or.inr (Or.inl (And.intro hodd (And.intro (Exists.intro C (And.intro hC hh))
      (distance_of_witness hh hd.le (fun _ => distance_ge_large hn hq hx h hb)))))

private theorem rectangle_signed (X : Mat n) (a b : Fin n -> Bool) (R C : Finset (Fin n)) :
    rectangle (signed X a b) R C = signed (rectangle X R C) a b := by
  ext i j
  by_cases h : Membership.mem R i /\ Membership.mem C j <;>
    by_cases h' : a i = b j <;> simp [rectangle, signed, h, h']

private theorem undo_rectangle (X : Mat n) (a b : Fin n -> Bool) (R C : Finset (Fin n))
    (hh : IsHadamard (rectangle (signed X a b) R C)) : IsHadamard (rectangle X R C) := by
  rw [rectangle_signed] at hh
  simpa only [sign_twice] using sign_hadamard a b hh

private theorem hall_atDistance (a b : Fin n -> Bool)
    (hh : _root_.Levels.PositiveHallDefect (signed X a b) R C) :
    (n = 12 /\ atDistance X 10) \/
      (20 <= n /\ (atDistance X n \/ atDistance X ((n : Int) + 2))) := by
  have he : X.submatrix (Equiv.refl _) (Equiv.refl _) = X := by ext i j; rfl
  exact Twelve.hall_levels a b (Equiv.refl _) (Equiv.refl _) (by rwa [he])

/-- A positive row cut yields a single-column repair, an odd rectangle, or the Hall case. -/
theorem classify (hn : n = 4 + 4*q) (hq : 2 <= q) (hx : IsSign X) (h : Cut X R) :
    ((Exists fun c => IsHadamard (rectangle X R {c})) /\ atDistance X 4) \/
    (q % 2 = 1 /\ (Exists fun C => C.card = q /\ IsHadamard (rectangle X R C)) /\
      atDistance X ((n : Int) - 4)) \/
    (q % 2 = 0 /\ Exists fun b : Fin n -> Bool => Exists fun C : Finset (Fin n) =>
      _root_.Levels.PositiveHallDefect (signed X (fun _ => false) b) R C /\
      _root_.Levels.Hall.FromOrrick (signed X (fun _ => false) b) R C /\
      ((n = 12 /\ atDistance X 10) \/
       (20 <= n /\ (atDistance X n \/ atDistance X ((n : Int) + 2))))) := by
  let b (j : Fin n) := decide (colSum X R j < 0)
  let a : Fin n -> Bool := fun _ => false
  let Y := signed X a b
  have hY := sign_ok a b hx
  have hy : Cut Y R := Cut.mk h.card (fun i j => by simp [Y, signed_defect, a, h.entries])
  have ha (j : Fin n) : 0 <= colSum Y R j := by
    by_cases hj : colSum X R j < 0
    . have hb : b j = true := by simp [b, hj]
      have he : colSum Y R j = -colSum X R j := by
        simp [colSum, Y, signed, a, hb, sum_neg_distrib]
      omega
    . have hb : b j = false := by simp [b, hj]
      have he : colSum Y R j = colSum X R j := by
        simp [colSum, Y, signed, a, hb]
      omega
  rcases normalized_classify hn hq hY hy ha with h4|hodd|heven
  . cases h4.1
    rename_i c hc
    exact Or.inl (And.intro (Exists.intro c (undo_rectangle X a b R {c} hc))
      ((atDistance_signed X a b 4).mp h4.2))
  . cases hodd.2.1
    rename_i C hc
    exact Or.inr (Or.inl (And.intro hodd.1
      (And.intro (Exists.intro C (And.intro hc.1 (undo_rectangle X a b R C hc.2)))
        ((atDistance_signed X a b _).mp hodd.2.2))))
  . cases heven.2
    rename_i C hH
    exact Or.inr (Or.inr (And.intro heven.1 (Exists.intro b (Exists.intro C
      (And.intro hH (And.intro (_root_.Levels.Hall.to_orrick hH) (hall_atDistance a b hH)))))))

/-- The repairs and distance bounds also hold in the original row signing. -/
theorem classify_signed (hn : n = 4 + 4*q) (hq : 2 <= q) (hx : IsSign X) (a : Fin n -> Bool)
    (h : Cut (signed X a (fun _ => false)) R) :
    ((Exists fun c => IsHadamard (rectangle X R {c})) /\ atDistance X 4) \/
    (q % 2 = 1 /\ (Exists fun C => C.card = q /\ IsHadamard (rectangle X R C)) /\
      atDistance X ((n : Int) - 4)) \/
    (q % 2 = 0 /\ Exists fun b : Fin n -> Bool => Exists fun C : Finset (Fin n) =>
      _root_.Levels.PositiveHallDefect (signed X a b) R C /\
      _root_.Levels.Hall.FromOrrick (signed X a b) R C /\
      ((n = 12 /\ atDistance X 10) \/
       (20 <= n /\ (atDistance X n \/ atDistance X ((n : Int) + 2))))) := by
  have hx' := sign_ok a (fun _ => false) hx
  rcases classify hn hq hx' h with h4|hodd|heven
  . cases h4.1
    rename_i c hc
    exact Or.inl (And.intro (Exists.intro c (undo_rectangle X a (fun _ => false) R {c} hc))
      ((atDistance_signed X a (fun _ => false) 4).mp h4.2))
  . cases hodd.2.1
    rename_i C hc
    exact Or.inr (Or.inl (And.intro hodd.1 (And.intro
      (Exists.intro C (And.intro hc.1 (undo_rectangle X a (fun _ => false) R C hc.2)))
      ((atDistance_signed X a (fun _ => false) _).mp hodd.2.2))))
  . cases heven.2
    rename_i b hb
    cases hb
    rename_i C hc
    have hH := hc.1
    have heq : signed (signed X a (fun _ => false)) (fun _ => false) b = signed X a b := by
      ext i j
      cases ha : a i <;> cases hb : b j <;> simp [signed, ha, hb]
    rw [heq] at hH
    exact Or.inr (Or.inr (And.intro heven.1 (Exists.intro b (Exists.intro C
      (And.intro hH (And.intro (_root_.Levels.Hall.to_orrick hH) (hall_atDistance a b hH)))))))

private theorem shift_rank (A B : Matrix (Fin n) (Fin n) Rat) (z : Rat) (hz : Ne z 0) :
    (A*B - HSMul.hSMul z (1 : Matrix (Fin n) (Fin n) Rat)).rank = (B*A - HSMul.hSMul z (1 : Matrix (Fin n) (Fin n) Rat)).rank := by
  have hzi : Inv.inv z * z = 1 := by field_simp
  let a := A.mulVecLin
  let b := B.mulVecLin
  let M := a.comp b - HSMul.hSMul z LinearMap.id
  let N := b.comp a - HSMul.hSMul z LinearMap.id
  have hm (x : M.ker) : a (b x.val) = HSMul.hSMul z x.val :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)
  have hN (x : N.ker) : b (a x.val) = HSMul.hSMul z x.val :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)
  have ha (x : N.ker) : Membership.mem M.ker (a x.val) := by
    apply LinearMap.mem_ker.mpr
    change a (b (a x.val)) - HSMul.hSMul z (a x.val) = 0
    rw [hN, map_smul, sub_self]
  have hb (x : M.ker) : Membership.mem N.ker (b x.val) := by
    apply LinearMap.mem_ker.mpr
    change b (a (b x.val)) - HSMul.hSMul z (b x.val) = 0
    rw [hm, map_smul, sub_self]
  let e : LinearEquiv (RingHom.id Rat) N.ker M.ker :=
    { toFun := fun x => Subtype.mk (a x.val) (ha x)
      invFun := fun x => Subtype.mk (HSMul.hSMul (Inv.inv z) (b x.val)) (N.ker.smul_mem (Inv.inv z) (hb x))
      left_inv := fun x => Subtype.ext (by
        change HSMul.hSMul (Inv.inv z) (b (a x.val)) = x.val
        rw [hN, smul_smul, hzi, one_smul])
      right_inv := fun x => Subtype.ext (by
        change a (HSMul.hSMul (Inv.inv z) (b x.val)) = x.val
        rw [map_smul, hm, smul_smul, hzi, one_smul])
      map_add' := fun x y => Subtype.ext (map_add a x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul a c x.val) }
  have hl (P Q : Matrix (Fin n) (Fin n) Rat) : (P*Q - HSMul.hSMul z (1 : Matrix (Fin n) (Fin n) Rat)).mulVecLin =
      P.mulVecLin.comp Q.mulVecLin - HSMul.hSMul z LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp [Matrix.mulVec_mulVec]
  rw [<- finrank_range_mulVecLin, <- finrank_range_mulVecLin, hl, hl]
  change Module.finrank Rat M.range = Module.finrank Rat N.range
  have hM := M.finrank_range_add_finrank_ker
  have hN' := N.finrank_range_add_finrank_ker
  have he := e.finrank_eq
  omega

private theorem defect_cast (X : Mat n) : (defect X).map (fun x : Int => (x : Rat)) =
    (X.map (fun x : Int => (x : Rat))) * (X.transpose.map (fun x : Int => (x : Rat))) -
      HSMul.hSMul (n : Rat) (1 : Matrix (Fin n) (Fin n) Rat) := by
  ext i j
  simp only [defect, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Matrix.one_apply]
  split <;> simp

/-- The row and column Gram defects have the same rational rank. -/
theorem rank_transpose (X : Mat n) (hn : 0 < n) : defectRank X.transpose = defectRank X := by
  rw [defectRank, defectRank, defect_cast, defect_cast, Matrix.transpose_transpose]
  exact shift_rank _ _ n (by exact_mod_cast (show Ne n 0 by omega))

private theorem rowSum_weight (hx : IsSign X) (i : Fin n) :
    (univ.sum (fun j => X i j)) = (n : Int) - 2 * weight X i := by
  have hv (j : Fin n) : X i j = 1 - 2 * (if X i j = -1 then (1 : Int) else 0) := by
    rcases hx i j with h|h <;> simp [h]
  calc
    _ = univ.sum (fun j => 1 - 2 * (if X i j = -1 then (1 : Int) else 0)) := sum_congr rfl (fun j _ => hv j)
    _ = _ := by
      rw [sum_sub_distrib, <- mul_sum]
      simp [weight]

/-- The positive cut has rational rank two, and its four rows form a parity class. -/
theorem Cut.rank_and_parity (hn : n = 4 + 4*q) (hq : 2 <= q) (hx : IsSign X)
    (h : Cut X R) :
    And (defectRank X = 2)
      (Exists fun p : Int => forall i, Membership.mem R i <-> weight X i % 2 = p) := by
  have hR := h.card
  cases card_pos.mp (show 0 < R.card by omega) with | intro i hi
  have hT : 0 < (compl R).card := by
    have hc := compl_card hn hR
    omega
  cases card_pos.mp hT with | intro j hjT
  have hj := mem_compl.mp hjT
  refine And.intro ?_ (Exists.intro (weight X i % 2) ?_)
  . let D := (defect X).map (fun x : Int => (x : Rat))
    let small : Matrix (Fin 2) (Fin 2) Rat := !![0, 2; 2, 0]
    let part (a : Fin n) : Fin 2 := if Membership.mem R a then 0 else 1
    let rep : Fin 2 -> Fin n := ![i, j]
    have hD : D = small.submatrix part part := by
      ext a b
      by_cases ha : Membership.mem R a <;> by_cases hb : Membership.mem R b <;>
        simp [D, h.entries, base, small, part, ha, hb]
    have hrep (a : Fin 2) : part (rep a) = a := by
      fin_cases a <;> simp [part, rep, hi, hj]
    have hsmall : D.submatrix rep rep = small := by
      rw [hD]
      ext a b
      simp [Matrix.submatrix_apply, hrep]
    have hdet : Ne small.det 0 := by norm_num [small, Matrix.det_fin_two]
    have hrank : small.rank = 2 := by
      rw [rank_of_det_ne_zero hdet, Fintype.card_fin]
    change D.rank = 2
    apply le_antisymm
    . rw [hD]
      simpa only [hrank] using rank_submatrix_le_of_finite_width small part part
    simpa only [hsmall, hrank] using rank_submatrix_le_of_finite_width D rep rep
  intro a
  by_cases hia : i = a
  . subst a
    simp [hi]
  have hm := column_mod hx.transpose i a
  simp only [Matrix.transpose_transpose, Matrix.transpose_apply, rowSum_weight hx] at hm
  rw [h.dot i a] at hm
  by_cases ha : Membership.mem R a <;>
    simp [base, hi, ha, hia] at hm <;> simp [ha] <;> omega

private theorem parity_partition (hn : n = 4 + 4*q) (hq : 2 <= q) (hx : IsSign X)
    (hR : R.card = 4) (p : Int) (hp : forall i, Membership.mem R i <-> weight X i % 2 = p) :
    Partition X R := by
  cases card_pos.mp (show 0 < R.card by omega)
  rename_i i hi
  have hp' := (hp i).mp hi
  have hbit (j : Fin n) : weight X j % 2 = if Membership.mem R j then p else 1 - p := by
    by_cases hj : Membership.mem R j
    . simp [hj, (hp j).mp hj]
    . have he := (hp j).not.mp hj
      rw [ite_eq_right hj]
      omega
  refine Partition.mk (by omega) ?_ (fun i j => ?_)
  . have hd : Dvd.dvd 2 (univ.sum (fun j =>
        weight X j - (if Membership.mem R j then (1 : Int) else 0) - (1-p))) := by
      apply dvd_sum
      intro j _
      have hb := hbit j
      by_cases hj : Membership.mem R j <;> simp [hj] at hb <;> simp [hj] <;> omega
    simp only [sum_sub_distrib, sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_one,
      card_univ, Fintype.card_fin, hR] at hd
    change Dvd.dvd 2 (total X - 4 - ((n : Int) - (n : Int)*p)) at hd
    have hp'' : p = 0 \/ p = 1 := by omega
    rcases hp'' with rfl|rfl <;> simp at hd <;> omega
  . have hd := column_mod hx.transpose i j
    simp only [Matrix.transpose_transpose, Matrix.transpose_apply, rowSum_weight hx] at hd
    rw [defect_eq]
    by_cases hij : i = j
    . subst j
      simp [base, hx.rowDot_self]
    have hb := hbit i
    have hb' := hbit j
    by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j <;>
      simp [hi, hj] at hb hb' <;> simp [hi, hj, base, hij] <;> omega

/-- A parity class of size four on either axis gives a signed positive cut on that axis. -/
theorem of_minority_four (hn : n = 4 + 4*q) (hq : 2 <= q) (hx : IsSign X)
    (hR : R.card = 4) (he : E X = 32 * ((n : Int) - 4)) (hr : defectRank X = 2)
    (p : Int) (hp : (forall i, Membership.mem R i <-> weight X i % 2 = p) \/
      (forall j, Membership.mem R j <-> weight X.transpose j % 2 = p)) :
    (Exists fun a : Fin n -> Bool => Cut (signed X a (fun _ => false)) R) \/
    (Exists fun a : Fin n -> Bool => Cut (signed X.transpose a (fun _ => false)) R) := by
  rcases hp with hp|hp
  . exact Or.inl (of_partition hx (parity_partition hn hq hx hR p hp) hR he hr)
  . exact Or.inr (of_partition hx.transpose (parity_partition hn hq hx.transpose hR p hp) hR
      ((E_transpose hx).trans he) ((rank_transpose X (by omega)).trans hr))

end NearMiss.Levels.OneCut
