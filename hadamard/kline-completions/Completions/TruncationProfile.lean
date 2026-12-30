import Completions.GapSource
import Completions.CompletionDetails
import Completions.Ascii

namespace Completions

open scoped Completions.Ascii

open Filter Matrix PartialHad

/-- The row contribution to the off-diagonal Gram error. -/
def rowCost {n : Nat} (X : Matrix (Fin n) (Fin n) Int) (i : Fin n) : Int :=
  Finset.univ.sum fun j => if i = j then 0 else dotProduct (X i) (X j)^2

/-- The number of nonorthogonal partners of a row. -/
def rowPartners {n : Nat} (X : Matrix (Fin n) (Fin n) Int) (i : Fin n) : Nat :=
  (Finset.univ.filter fun j => i <> j /\ dotProduct (X i) (X j) <> 0).card

/-- Every individual row of a truncated Hadamard square satisfies the
profile bounds from Section 2 of the completion paper. -/
theorem truncated_row_profile {n r : Nat} (H : Matrix (Fin (n + r)) (Fin (n + r)) Int)
    (hs : IsSignMat H) (ho : orth H) (hc : orth H.transpose) :
    let X := H.submatrix (Fin.castAdd r) (Fin.castAdd r)
    forall i, (n : Int) * r - (r : Int)^3 <= rowCost X i /\
      rowCost X i <= (n : Int) * r /\
      (n : Int) * r - (r : Int)^3 <= (rowPartners X i : Int) * (r : Int)^2 := by
  let X := H.submatrix (Fin.castAdd r) (Fin.castAdd r)
  let B := H.submatrix (Fin.castAdd r) (Fin.natAdd n)
  let C := H.submatrix (Fin.natAdd n) (Fin.natAdd n)
  change forall i, (n : Int) * r - (r : Int)^3 <= rowCost X i /\
    rowCost X i <= (n : Int) * r /\
    (n : Int) * r - (r : Int)^3 <= (rowPartners X i : Int) * (r : Int)^2
  have hrows (i j : Fin n) (hij : i <> j) :
      dotProduct (X i) (X j) + dotProduct (B i) (B j) = 0 := by
    have hh := ho (i.castAdd r) (j.castAdd r) (fun h => hij (Fin.castAdd_inj.mp h))
    simpa [dotProduct, Fin.sum_univ_add, X, B] using hh
  have hcols : B.transpose * B + C.transpose * C = ((n : Int) + r) *s (1 : Matrix (Fin r) (Fin r) Int) := by
    ext i j
    have he :
        (B.transpose * B + C.transpose * C) i j =
          dotProduct (H.transpose (i.natAdd n)) (H.transpose (j.natAdd n)) := by
      simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_add, B, C]
    rw [he]
    by_cases hij : i = j
    next =>
      subst j
      have hsign : IsSignVec (H.transpose (i.natAdd n)) := fun k => hs k (i.natAdd n)
      rw [dot_self_sign_fin hsign]
      simp
    next =>
      have hb : i.natAdd n <> j.natAdd n := by
        intro h
        apply hij
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp [hc _ _ hb, Matrix.one_apply_ne hij]
  intro i
  exact corner_partner_bound X B C (fun i j => hs _ _) (fun i j => hs _ _) hrows hcols i

/-- The row and column costs are uniformly within any positive relative
error of nr, and each has at least n/r-r nonorthogonal partners. -/
theorem kolpakov_truncation_profiles (eps delta : Real) (he : 0 < eps) (hd : 0 < delta) :
    Filter.Eventually (fun n : Nat =>
      _root_.Exists fun r : Nat => 0 < r /\ (r : Real) <= Real.log n ^ eps /\
        _root_.Exists fun H : Matrix (Fin (n + r)) (Fin (n + r)) Int =>
          IsSignMat H /\ orth H /\ orth H.transpose /\
          let X := H.submatrix (Fin.castAdd r) (Fin.castAdd r)
          forall i,
            (1 - delta) * (n : Real) * r <= (rowCost X i : Real) /\
            (rowCost X i : Real) <= (n : Real) * r /\
            (n : Real) / r - r <= (rowPartners X i : Real) /\
            (1 - delta) * (n : Real) * r <= (rowCost X.transpose i : Real) /\
            (rowCost X.transpose i : Real) <= (n : Real) * r /\
            (n : Real) / r - r <= (rowPartners X.transpose i : Real)) atTop := by
  have hl := (isLittleO_log_rpow_rpow_atTop (eps + eps) (show (0 : Real) < 1 by norm_num)).bound hd
  have hcast := (tendsto_natCast_atTop_atTop (R := Real)).eventually hl
  filter_upwards [kolpakov_proved eps he, hcast, eventually_gt_atTop (1 : Nat)]
    with n hn hsmall hn1
  cases hn
  rename_i r rest
  cases rest
  rename_i hr rest
  cases rest
  rename_i hrbound horder
  cases int_hadamard horder
  rename_i H rest
  cases rest
  rename_i hs rest
  cases rest
  rename_i ho hc
  have hlpos := Real.log_pos (by exact_mod_cast hn1 : (1 : Real) < n)
  have hlog : (Real.log n ^ eps)^2 <= delta * (n : Real) := by
    simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg n : 0 <= (n : Real)),
      Real.rpow_add hlpos, <- sq] at hsmall
    exact (le_abs_self _).trans hsmall
  have hr0 : 0 < (r : Real) := by exact_mod_cast hr
  have hrsq := (square_mono hr0.le hrbound).trans hlog
  let X := H.submatrix (Fin.castAdd r) (Fin.castAdd r)
  have hreport (M : Matrix (Fin n) (Fin n) Int) (i : Fin n)
      (hlo : (n : Int) * r - (r : Int)^3 <= rowCost M i)
      (hup : rowCost M i <= (n : Int) * r)
      (hp : (n : Int) * r - (r : Int)^3 <= (rowPartners M i : Int) * (r : Int)^2) :
      (1 - delta) * (n : Real) * r <= (rowCost M i : Real) /\
        (rowCost M i : Real) <= (n : Real) * r /\
        (n : Real) / r - r <= (rowPartners M i : Real) := by
    have hl' : (n : Real) * r - (r : Real)^3 <= (rowCost M i : Real) := by exact_mod_cast hlo
    have hp' : (n : Real) * r - (r : Real)^3 <= (rowPartners M i : Real) * (r : Real)^2 := by
      exact_mod_cast hp
    refine ctor[?_, by exact_mod_cast hup, ?_]
    next =>
      nlinarith only [hl', mul_le_mul_of_nonneg_right hrsq hr0.le]
    next =>
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr0)
      have hid : ((n : Real) / (r : Real) - r) * (r : Real)^2 =
          (n : Real) * r - (r : Real)^3 := by field_simp
      rwa [hid]
  refine ctor[r, hr, hrbound, H, hs, ho, hc, fun i => ?_]
  cases truncated_row_profile H hs ho hc i
  rename_i ha rest
  cases rest
  rename_i hb hp
  cases truncated_row_profile H.transpose (fun i j => hs j i) hc (by simpa using ho) i
  rename_i ha' rest
  cases rest
  rename_i hb' hp'
  cases hreport X i ha hb hp
  rename_i hL rest
  cases rest
  rename_i hU hP
  exact ctor[hL, hU, hP, hreport X.transpose i ha' hb' hp']

end Completions
