import Masks.Basic
import Masks.Volume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Sparse bases of actual rows of Hadamard differences. -/

namespace Masks

noncomputable section

open Matrix
open scoped Classical

variable {n : Nat}

private abbrev E (n : Nat) := EuclideanSpace Real (Fin n)

private def column (D : Mat n) (j : Fin n) : E n := WithLp.toLp 2 (D.col j)

private def columnSpace (D : Mat n) : Submodule Real (E n) :=
  Submodule.span Real (Set.range (column D))

private theorem column_inner (H D : Mat n) (a b : Fin n) :
    inner Real (column H a) (column D b) =
      Finset.univ.sum (fun i => H i a * D i b) := by
  simp [PiLp.inner_apply, column, mul_comm]

private theorem hadamard_column_dot (H : Mat n) (hH : H.IsHadamard) (a b : Fin n) :
    Finset.univ.sum (fun i => H i a * H i b) = if a = b then (n : Real) else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
    congrArg (fun M : Mat n => M a b) hH.conjTranspose_mul

private def normalizedColumn (H : Mat n) (j : Fin n) : E n :=
  HSMul.hSMul (Inv.inv (Real.sqrt (n : Real))) (column H j)

private theorem normalizedColumn_orthonormal (H : Mat n) (hn : 0 < n) (hH : H.IsHadamard) :
    Orthonormal Real (normalizedColumn H) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [normalizedColumn, normalizedColumn, real_inner_smul_left, real_inner_smul_right,
    column_inner, hadamard_column_dot H hH]
  have hpos : 0 < (n : Real) := by exact_mod_cast hn
  have hs := Real.sq_sqrt hpos.le
  by_cases hab : a = b
  case pos =>
    rw [ite_eq_left hab, ite_eq_left hab]
    rw [<- mul_assoc, <- pow_two, inv_pow, hs]
    simp [hpos.ne']
  case neg => simp [hab]

private theorem normalizedColumn_coord_sq (H : Mat n) (hn : 0 < n) (hH : H.IsHadamard)
    (i j : Fin n) : (normalizedColumn H j i) ^ 2 = (1 : Real) / n := by
  have hpos : 0 < (n : Real) := by exact_mod_cast hn
  have hsign : H i j ^ 2 = 1 := by
    simpa [Unitary.mem_iff, pow_two] using hH.apply_mem i j
  change ((Inv.inv (Real.sqrt (n : Real))) * H i j) ^ 2 = _
  rw [mul_pow, hsign, mul_one, inv_pow, Real.sq_sqrt hpos.le, one_div]

/-- Every unchanged Hadamard column is orthogonal to all columns of the difference. -/
private theorem columnSpace_le_hadamard_span (H Y : Mat n) (C : Finset (Fin n))
    (hn : 0 < n) (hH : H.IsHadamard) (hY : Y.IsHadamard)
    (hSame : forall i j, Not (Membership.mem C j) -> H i j = Y i j) :
    columnSpace (delta H Y) <= Submodule.span Real (C.image (normalizedColumn H) : Set (E n)) := by
  classical
  let u := normalizedColumn H
  have hu : Orthonormal Real u := normalizedColumn_orthonormal H hn hH
  let b := OrthonormalBasis.mk hu
    (hu.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb : (b : Fin n -> E n) = u := OrthonormalBasis.coe_mk _ _
  rw [columnSpace, Submodule.span_le]
  rintro x hx
  cases hx with
  | intro j hj =>
    subst x
    rw [<- b.sum_repr' (column (delta H Y) j)]
    apply Submodule.sum_mem
    intro a ha
    by_cases hCa : Membership.mem C a
    case pos =>
      apply Submodule.smul_mem
      rw [hb]
      exact Submodule.subset_span (Finset.mem_image.mpr
        (Exists.intro a (And.intro hCa rfl)))
    case neg =>
      have hzero : inner Real (u a) (column (delta H Y) j) = 0 := by
        change inner Real (normalizedColumn H a) (column (delta H Y) j) = 0
        rw [normalizedColumn, real_inner_smul_left, column_inner]
        have hEntry (i : Fin n) : H i a * delta H Y i j =
            (H i a * H i j - Y i a * Y i j) / 2 := by
          simp only [delta, Matrix.of_apply, <- hSame i a hCa]
          ring
        simp_rw [hEntry]
        rw [<- Finset.sum_div, Finset.sum_sub_distrib, hadamard_column_dot H hH,
          hadamard_column_dot Y hY, sub_self, zero_div, mul_zero]
      have hInner : inner Real (b a) (column (delta H Y) j) = 0 := by
        rw [show b a = u a from congrFun hb a]
        exact hzero
      rw [hInner, zero_smul]
      exact Submodule.zero_mem _

private theorem projection_sq {U : Submodule Real (E n)} {k : Type*} [Fintype k]
    (b : OrthonormalBasis k Real U) (i : Fin n) :
    norm (U.orthogonalProjectionOnto (EuclideanSpace.single i 1)) ^ 2 =
      Finset.univ.sum (fun j => ((b j : E n) i) ^ 2) := by
  rw [<- b.sum_sq_inner_right]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, EuclideanSpace.inner_single_right]
  simp

private theorem column_projection_bound (H Y : Mat n) (C : Finset (Fin n))
    (hn : 0 < n) (hH : H.IsHadamard) (hY : Y.IsHadamard)
    (hSame : forall i j, Not (Membership.mem C j) -> H i j = Y i j)
    {k : Type*} [Fintype k] (b : OrthonormalBasis k Real (columnSpace (delta H Y)))
    (i : Fin n) :
    Finset.univ.sum (fun j => ((b j : E n) i) ^ 2) <= (C.card : Real) / n := by
  classical
  let U := columnSpace (delta H Y)
  let V := Submodule.span Real (C.image (normalizedColumn H) : Set (E n))
  have hUV : U <= V := columnSpace_le_hadamard_span H Y C hn hH hY hSame
  let bV : OrthonormalBasis C Real V :=
    OrthonormalBasis.span (normalizedColumn_orthonormal H hn hH) C
  let x : E n := EuclideanSpace.single i 1
  have hCompare : norm (U.orthogonalProjectionOnto x) <= norm (V.orthogonalProjectionOnto x) := by
    rw [<- Submodule.orthogonalProjectionOnto_starProjection_of_le hUV x]
    simpa only [Submodule.starProjection_apply, Submodule.norm_coe] using
      U.norm_orthogonalProjectionOnto_apply_le (V.starProjection x)
  have hSq : norm (U.orthogonalProjectionOnto x) ^ 2 <=
      norm (V.orthogonalProjectionOnto x) ^ 2 := by
    gcongr
  change norm (U.orthogonalProjectionOnto (EuclideanSpace.single i 1)) ^ 2 <=
    norm (V.orthogonalProjectionOnto (EuclideanSpace.single i 1)) ^ 2 at hSq
  rw [projection_sq b i, projection_sq bV i] at hSq
  refine hSq.trans_eq ?_
  calc
    _ = (Finset.univ : Finset C).sum (fun _ => (1 : Real) / n) := by
      apply Finset.sum_congr rfl
      intro j hj
      change ((OrthonormalBasis.span (normalizedColumn_orthonormal H hn hH) C j : E n) i) ^ 2 = _
      rw [OrthonormalBasis.span_apply]
      exact normalizedColumn_coord_sq H hn hH i j.val
    _ = _ := by simp [div_eq_mul_inv]

private theorem factor_of_col_span {m k l : Type*} [Fintype k]
    (A : Matrix m k Real) (D : Matrix m l Real)
    (h : Submodule.span Real (Set.range D.col) <= Submodule.span Real (Set.range A.col)) :
    exists F : Matrix k l Real, A * F = D := by
  have hCol (j : l) : Membership.mem (LinearMap.range A.mulVecLin) (D.col j) := by
    rw [Matrix.range_mulVecLin]
    exact h (Submodule.subset_span (Set.mem_range_self j))
  choose coeff hCoeff using hCol
  let F : Matrix k l Real := Matrix.of (fun i j => coeff j i)
  refine Exists.intro F ?_
  ext i j
  exact congrFun (hCoeff j) i

/-- A positive weight gives independent, spanning rows of `B`. The two column
space factorizations transfer independence and spanning to the same rows of `D`. -/
private theorem rowBasis_of_positive_weight {k : Type*} [Fintype k] [DecidableEq k]
    (D : Mat n) (B : Matrix (Fin n) k Real)
    (hSpan : Submodule.span Real (Set.range B.col) = Submodule.span Real (Set.range D.col))
    (I : Finset (Fin n)) (hI : I.card = Fintype.card k) (hp : 0 < volumeWeight B I) :
    RowBasis D I := by
  let e : Equiv I k := Fintype.equivOfCardEq ((Fintype.card_coe I).trans hI)
  let A : Matrix I I Real := B.submatrix Subtype.val e
  rw [volumeWeight_eq_sq B I e] at hp
  have hDet : Ne A.det 0 := by
    intro h
    change 0 < A.det ^ 2 at hp
    simp [h] at hp
  have hIndA := Matrix.linearIndependent_rows_of_det_ne_zero hDet
  have hIndB : LinearIndependent Real (fun i : I => B i.val) := by
    let f := LinearMap.funLeft Real Real (e : I -> k)
    exact LinearIndependent.of_comp f hIndA
  have hTop : Submodule.span Real (Set.range (fun i : I => B i.val)) = Top.top :=
    hIndB.span_eq_top_of_card_eq_finrank' (by simpa using hI)
  obtain hF := factor_of_col_span B D hSpan.ge
  obtain hG := factor_of_col_span D B hSpan.le
  cases hF with
  | intro F hF =>
    cases hG with
    | intro G hG =>
      have hRowF (i : Fin n) : F.vecMulLinear (B i) = D i :=
        congrArg (fun M : Mat n => M i) hF
      have hRowG (i : Fin n) : G.vecMulLinear (D i) = B i :=
        congrArg (fun M : Matrix (Fin n) k Real => M i) hG
      refine And.intro (LinearIndependent.of_comp G.vecMulLinear ?_) ?_
      case refine_1 => simpa only [Function.comp_def, hRowG] using hIndB
      case refine_2 =>
        intro i
        have hMem : Membership.mem (Submodule.span Real (Set.range (fun j : I => B j.val)))
            (B i) := by rw [hTop]; exact Submodule.mem_top
        have hMap := Submodule.mem_map_of_mem (f := F.vecMulLinear) hMem
        rw [Submodule.map_span, <- Set.range_comp, hRowF] at hMap
        simpa only [Function.comp_def, hRowF] using hMap

private theorem col_span_basis (D : Mat n) {k : Type*} [Fintype k]
    (b : OrthonormalBasis k Real (columnSpace D))
    (B : Matrix (Fin n) k Real) (hB : forall i j, B i j = (b j : E n) i) :
    Submodule.span Real (Set.range B.col) = Submodule.span Real (Set.range D.col) := by
  let e := WithLp.linearEquiv 2 Real (Fin n -> Real)
  let f := e.toLinearMap.comp (columnSpace D).subtype
  have hCols : B.col = Function.comp f b.toBasis := by
    funext j i
    exact hB i j
  rw [hCols, Set.range_comp, <- Submodule.map_span, b.toBasis.span_eq,
    Submodule.map_top, LinearMap.range_comp, Submodule.range_subtype, columnSpace,
    Submodule.map_span, <- Set.range_comp]
  rfl

private def rowCost (D : Mat n) (i : Fin n) : Nat :=
  ((cells D).filter (fun p => p.1 = i)).card

private theorem sum_rowCost (D : Mat n) (I : Finset (Fin n)) :
    I.sum (rowCost D) = (rowCells D I).card :=
  Finset.sum_card_fiberwise_eq_card_filter (cells D) I Prod.fst

/-- A difference supported on `R.product C` has a basis of actual rows with
at most `C.card / n` times the number of nonzero entries. -/
theorem sparseRows : SparseRows := by
  classical
  intro n H Y R C hn hH hY hSupport
  let D := delta H Y
  let b := stdOrthonormalBasis Real (columnSpace D)
  let B : Matrix (Fin n) _ Real := Matrix.of (fun i j => (b j : E n) i)
  have hGram : B.transpose * B = 1 := by
    ext a c
    have h := (orthonormal_iff_ite.mp b.orthonormal) a c
    simpa [B, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, Real.inner_apply,
      mul_comm] using h
  have hSame (i j : Fin n) (hj : Not (Membership.mem C j)) : H i j = Y i j := by
    by_contra hne
    have hCell : Membership.mem (cells D) (i, j) := by
      simpa [D, cells, delta, sub_eq_zero] using hne
    exact hj (Finset.mem_product.mp (hSupport hCell)).2
  have hBound (i : Fin n) : Finset.univ.sum (fun j => B i j ^ 2) <= (C.card : Real) / n :=
    column_projection_bound H Y C hn hH hY hSame b i
  obtain hI := exists_light_volume_basis B hGram (fun i => (rowCost D i : Real))
  cases hI with
  | intro I hI =>
    refine Exists.intro I (And.intro (rowBasis_of_positive_weight D B
      (col_span_basis D b B (fun _ _ => rfl)) I hI.1 hI.2.1) ?_)
    have hCost := hI.2.2.trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hBound i) (Nat.cast_nonneg _)))
    rw [<- Finset.sum_mul, <- Nat.cast_sum, <- Nat.cast_sum, sum_rowCost, sum_rowCost] at hCost
    have hAll : rowCells D Finset.univ = cells D := by simp [rowCells]
    rw [hAll] at hCost
    have hPos : 0 < (n : Real) := by exact_mod_cast hn
    have hFinal : (n : Real) * (rowCells D I).card <= (C.card : Real) * (cells D).card := by
      rw [<- mul_div_assoc] at hCost
      field_simp [hPos] at hCost
      simpa only [mul_comm] using hCost
    exact_mod_cast hFinal

end

end Masks
