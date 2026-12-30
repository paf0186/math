module

public import Levels.HallBlocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two positive Gram cuts force the Hall blocks. -/

@[expose] public section
namespace Levels.Hall

open Finset Matrix
open scoped BigOperators

variable {q : Nat}

private def smallSum (X : Square q) (j : Index q) : Int :=
  univ.sum fun i : Small => X (.inl i) j

private def largeSum (X : Square q) (j : Index q) : Int :=
  univ.sum fun i : Large q => X (.inr i) j

private theorem commute (X : Square q) (h : Grams X 2) :
    cross 2 * X = X * cross 2 := by
  have h' : target q 2 * X = X * target q 2 := by
    calc
      target q 2 * X = (X * X.transpose) * X := by rw [h.row]
      _ = X * (X.transpose * X) := Matrix.mul_assoc _ _ _
      _ = X * target q 2 := by rw [h.col]
  simp only [target, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h'
  exact add_left_cancel h'

private structure SumRelations (X : Square q) : Prop where
  largeSmall : forall i j : Small,
    largeSum X (.inl j) = largeSum X.transpose (.inl i)
  largeMixed : forall (i : Small) (j : Large q),
    largeSum X (.inr j) = smallSum X.transpose (.inl i)
  smallMixed : forall (i : Large q) (j : Small),
    smallSum X (.inl j) = largeSum X.transpose (.inr i)
  smallLarge : forall i j : Large q,
    smallSum X (.inr j) = smallSum X.transpose (.inr i)

private theorem sum_relations (X : Square q) (h : Grams X 2) : SumRelations X := by
  have h' (i j : Index q) := congrFun (congrFun (commute X h) i) j
  constructor <;> intro i j
  . specialize h' (.inl i) (.inl j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, cross, <- mul_sum,
      mul_comm _ (2 : Int)] at h'
    simpa [smallSum, largeSum] using h'
  . specialize h' (.inl i) (.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, cross, <- mul_sum,
      mul_comm _ (2 : Int)] at h'
    simpa [smallSum, largeSum] using h'
  . specialize h' (.inr i) (.inl j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, cross, <- mul_sum,
      mul_comm _ (2 : Int)] at h'
    simpa [smallSum, largeSum] using h'
  . specialize h' (.inr i) (.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, cross, <- mul_sum,
      mul_comm _ (2 : Int)] at h'
    simpa [smallSum, largeSum] using h'

private theorem sum_dot {a b : Type} [Fintype a] [Fintype b]
    (X : Square q) (f : a -> Index q) (g : b -> Index q) :
    univ.sum (fun k => univ.sum (fun i => X (f i) k) * univ.sum (fun j => X (g j) k)) =
      univ.sum (fun i => univ.sum (fun j => (X * X.transpose) (f i) (g j))) := by
  calc
    _ = univ.sum (fun k => univ.sum (fun i => univ.sum (fun j => X (f i) k * X (g j) k))) := by
      apply sum_congr rfl
      intro k _
      rw [sum_mul]
      simp only [mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact sum_comm

private theorem four_sums (f : Small -> Int) (hf : forall i, Or (f i = 1) (f i = -1)) :
    Or (univ.sum f = -4) (Or (univ.sum f = -2)
      (Or (univ.sum f = 0) (Or (univ.sum f = 2) (univ.sum f = 4)))) := by
  rw [Fin.sum_univ_four]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;>
    rcases hf 2 with h2 | h2 <;> rcases hf 3 with h3 | h3 <;>
    norm_num [h0, h1, h2, h3]

private structure NormalSums (X : Square q) : Prop where
  cornerRow : forall i : Small, smallSum X.transpose (.inl i) = 2
  cornerCol : forall j : Small, smallSum X (.inl j) = 2
  upperCol : forall j : Large q, smallSum X (.inr j) = 2
  lowerRow : forall i : Large q, smallSum X.transpose (.inr i) = 2
  upperRow : forall i : Small, largeSum X.transpose (.inl i) = 2 * (q : Int)
  lowerCol : forall j : Small, largeSum X (.inl j) = 2 * (q : Int)

private theorem normalize_sums (X : Square q) (hx : Signs X) (hg : Grams X 2)
    (hq : 2 <= q) :
    Exists fun s : Int => And (Or (s = 1) (s = -1)) (NormalSums (HSMul.hSMul s X)) := by
  let k : Large q := Fin.mk 0 (by omega)
  have hparts := sum_relations X hg
  have hLL := hparts.largeSmall
  have hLR := hparts.largeMixed
  have hRL := hparts.smallMixed
  have hRR := hparts.smallLarge
  let a := smallSum X (.inl 0)
  let b := smallSum X (.inr k)
  have hDrow (i : Large q) : largeSum X.transpose (.inr i) = a :=
    (hRL i 0).symm
  have hCornerCol (j : Small) : smallSum X (.inl j) = a :=
    (hRL k j).trans (hDrow k)
  have hCornerRow' (i : Small) : smallSum X.transpose (.inl i) =
      smallSum X.transpose (.inl 0) := (hLR i k).symm.trans (hLR 0 k)
  have hCornerRow0 : smallSum X.transpose (.inl 0) = a := by
    have h : univ.sum (fun i : Small => smallSum X.transpose (.inl i)) =
        univ.sum (fun j : Small => smallSum X (.inl j)) := sum_comm
    simp_rw [hCornerRow', hCornerCol, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    omega
  have hCornerRow (i : Small) : smallSum X.transpose (.inl i) = a :=
    (hCornerRow' i).trans hCornerRow0
  have hDcol (j : Large q) : largeSum X (.inr j) = a := (hLR 0 j).trans hCornerRow0
  have hLowerRow (i : Large q) : smallSum X.transpose (.inr i) = b :=
    (hRR i k).symm
  have hUpperCol (j : Large q) : smallSum X (.inr j) = b :=
    (hRR k j).trans (hLowerRow k)
  have hUpperRow' (i : Small) : largeSum X.transpose (.inl i) = largeSum X (.inl 0) :=
    (hLL i 0).symm
  have hUpperRow (i : Small) : largeSum X.transpose (.inl i) = (q : Int) * b := by
    have h : univ.sum (fun i : Small => largeSum X.transpose (.inl i)) =
        univ.sum (fun j : Large q => smallSum X (.inr j)) := sum_comm
    simp_rw [hUpperRow', hUpperCol, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    push_cast at h
    rw [hUpperRow' i]
    linarith
  have hLowerCol (j : Small) : largeSum X (.inl j) = (q : Int) * b :=
    (hLL 0 j).trans (hUpperRow 0)
  have hmix : a * b = 4 := by
    have h := sum_dot X (@Sum.inl Small (Large q)) (@Sum.inr Small (Large q))
    change univ.sum (fun k => smallSum X k * largeSum X k) = _ at h
    rw [Fintype.sum_sum_type] at h
    simp_rw [hCornerCol, hUpperCol, hLowerCol, hDcol, hg.row] at h
    have htarget (i : Small) (j : Large q) : target q 2 (.inl i) (.inr j) = 2 := by
      simp
    simp_rw [htarget, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    have hz : (q : Int) * (a * b - 4) = 0 := by linarith only [h]
    rcases mul_eq_zero.mp hz with hh | hh
    . omega
    . omega
  have ha := four_sums (fun i => X (.inl i) (.inl 0)) (fun i => hx _ _)
  have hb := four_sums (fun i => X (.inl i) (.inr k)) (fun i => hx _ _)
  change Or (a = -4) (Or (a = -2) (Or (a = 0) (Or (a = 2) (a = 4)))) at ha
  change Or (b = -4) (Or (b = -2) (Or (b = 0) (Or (b = 2) (b = 4)))) at hb
  have same : Or (And (a = 2) (b = 2)) (And (a = -2) (b = -2)) := by
    rcases hb with hb | hb | hb | hb | hb <;> rw [hb] at hmix <;>
      rcases ha with ha | ha | ha | ha | ha <;> omega
  have scale (s : Int) (hs : s * a = 2) (ht : s * b = 2) :
      NormalSums (HSMul.hSMul s X) := by
    have sm (j : Index q) : smallSum (HSMul.hSMul s X) j = s * smallSum X j := by
      simp [smallSum, mul_sum]
    have lm (j : Index q) : largeSum (HSMul.hSMul s X) j = s * largeSum X j := by
      simp [largeSum, mul_sum]
    have st (j : Index q) : smallSum (HSMul.hSMul s X).transpose j =
        s * smallSum X.transpose j := by
      simp only [smallSum, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
    have lt (j : Index q) : largeSum (HSMul.hSMul s X).transpose j =
        s * largeSum X.transpose j := by
      simp only [largeSum, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
    refine NormalSums.mk (fun i => by rw [st, hCornerRow, hs])
      (fun j => by rw [sm, hCornerCol, hs]) (fun j => by rw [sm, hUpperCol, ht])
      (fun i => by rw [st, hLowerRow, ht]) (fun i => ?_) (fun j => ?_)
    . rw [lt, hUpperRow, mul_left_comm, ht, mul_comm]
    . rw [lm, hLowerCol, mul_left_comm, ht, mul_comm]
  rcases same with h | h
  . exact Exists.intro 1 (And.intro (Or.inl rfl) (scale 1 (by simp [h.1]) (by simp [h.2])))
  . exact Exists.intro (-1)
      (And.intro (Or.inr rfl) (scale (-1) (by simp [h.1]) (by simp [h.2])))

private theorem template_of_sum (f : Small -> Int) (hf : forall i, Or (f i = 1) (f i = -1))
    (h : univ.sum f = 2) : Exists fun j : Small => forall i, f i = P i j := by
  rw [Fin.sum_univ_four] at h
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;>
    rcases hf 2 with h2 | h2 <;> rcases hf 3 with h3 | h3 <;>
    norm_num [h0, h1, h2, h3] at h
  . exact Exists.intro 3 (fun i => by fin_cases i <;> norm_num [P, h0, h1, h2, h3])
  . exact Exists.intro 2 (fun i => by fin_cases i <;> norm_num [P, h0, h1, h2, h3])
  . exact Exists.intro 1 (fun i => by fin_cases i <;> norm_num [P, h0, h1, h2, h3])
  . exact Exists.intro 0 (fun i => by fin_cases i <;> norm_num [P, h0, h1, h2, h3])

private theorem wing_balanced (f : Large q -> Small)
    (h : forall i, univ.sum (fun k => P i (f k)) = 2 * (q : Int)) : Balanced f := by
  intro i
  have hp (k : Large q) : P i (f k) = 1 - if f k = i then 2 else 0 := by
    by_cases hk : f k = i
    . simp [P, hk]
    . simp [P, hk, Ne.symm hk]
  specialize h i
  simp_rw [hp] at h
  rw [sum_sub_distrib, <- sum_filter] at h
  simp [field] at *
  omega

private theorem positive_fields (r c : Large q -> Small) (D : LargeSquare q)
    (h : Grams (positive r c D) 2) : FieldSums r c D := by
  have rows (r c : Large q -> Small) (D : LargeSquare q)
      (h : (positive r c D) * (positive r c D).transpose = target q 2) (j : Large q) :
      forall f, (field c f).sum (D j) = if f = r j then 2 else 0 := by
    let v : Small -> Int := fun f => (field c f).sum (D j)
    have hvec : P.mulVec v = fun i => 2 * P i (r j) := by
      funext i
      have hi := congrFun (congrFun h (.inl i)) (.inr j)
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at hi
      change univ.sum (fun k => P i k * P k (r j)) + univ.sum (fun k => P i (c k) * D j k) = _ at hi
      rw [p_mul_p, weighted_field_sum c (P i) (D j)] at hi
      rw [target_small_large] at hi
      change (if i = r j then 4 else 0) + univ.sum (fun k => P i k * v k) = 2 at hi
      change univ.sum (fun k => P i k * v k) = _
      by_cases hij : i = r j
      . rw [ite_eq_left hij] at hi
        rw [show P i (r j) = -1 by simp [P, hij]]
        omega
      . rw [ite_eq_right hij] at hi
        rw [show P i (r j) = 1 by simp [P, hij]]
        omega
    have hp : P * P = HSMul.hSMul (4 : Int) (1 : Matrix Small Small Int) := by
      ext i j
      rw [Matrix.mul_apply, p_mul_p]
      by_cases hij : i = j <;> simp [hij]
    let basis : Small -> Int := fun i => if i = r j then 2 else 0
    have hb : P.mulVec basis = P.mulVec v := by
      rw [hvec]
      funext i
      simp [Matrix.mulVec, dotProduct, basis, mul_comm]
    have hh := congrArg (fun v => P.mulVec v) hb
    simp only [Matrix.mulVec_mulVec, hp, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
    intro f
    have hf := congrFun hh f
    change (4 : Int) * basis f = 4 * v f at hf
    change v f = basis f
    omega
  refine And.intro (rows r c D h.row) ?_
  have htrans : (positive r c D).transpose = positive c r D.transpose := by
    rw [positive, positive, block_transpose, p_symmetric]
  have hc : positive c r D.transpose * (positive c r D.transpose).transpose = target q 2 := by
    rw [<- htrans, transpose_transpose]
    exact h.col
  exact rows c r D.transpose hc


theorem scale_sign_grams (X : Square q) (hx : Signs X) (hg : Grams X 2)
    {s : Int} (hs : Or (s = 1) (s = -1)) : And (Signs (HSMul.hSMul s X)) (Grams (HSMul.hSMul s X) 2) := by
  rcases hs with rfl | rfl
  . simpa using (And.intro hx hg)
  . simp only [neg_smul, one_smul]
    refine And.intro (fun i j => ?_) (Grams.mk ?_ ?_)
    . rcases hx i j with h | h <;> simp [h]
    . simpa [Matrix.transpose_neg] using hg.row
    . simpa [Matrix.transpose_neg] using hg.col

private theorem reindex_target (v : Int) (a : Equiv Small Small) (b : Equiv (Large q) (Large q)) :
    (target q v).submatrix (Equiv.sumCongr a b) (Equiv.sumCongr a b) = target q v := by
  ext (i | i) (j | j) <;>
    simp [target_apply, cross, Matrix.submatrix_apply, a.injective.eq_iff,
      b.injective.eq_iff]

private theorem permute_small_columns (X : Square q) (e : Equiv Small Small) (h : Grams X 2) :
    Grams (X.submatrix id (Equiv.sumCongr e (Equiv.refl (Large q)))) 2 := by
  let c := Equiv.sumCongr e (Equiv.refl (Large q))
  change Grams (X.submatrix (Equiv.refl (Index q)) c) 2
  constructor
  . rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h.row]
    rfl
  . rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h.col]
    exact reindex_target 2 e (Equiv.refl _)

/-- Data recovered from the two positive cuts in split coordinates. -/
structure NormalForm (X : Square q) where
  sign : Int
  columns : Equiv Small Small
  rowField : Large q -> Small
  colField : Large q -> Small
  largeBlock : LargeSquare q
  sign_spec : Or (sign = 1) (sign = -1)
  rows_balanced : Balanced rowField
  cols_balanced : Balanced colField
  block_signs : Signs largeBlock
  field_sums : FieldSums rowField colField largeBlock
  orrick_grams : Grams (orrick rowField colField largeBlock) 0
  positive_eq : (HSMul.hSMul sign X).submatrix id
    (Equiv.sumCongr columns (Equiv.refl (Large q))) = positive rowField colField largeBlock

/-- The two positive cuts force the positive Hall construction. The only
changes of labels here are a permutation of the four small columns and
a global sign, so the recovered large block is the original large block
multiplied by that sign. -/
theorem normal_form (X : Square q) (hx : Signs X) (hg : Grams X 2)
    (hq : 2 <= q) :
    Nonempty (NormalForm X) := by
  classical
  have hn := normalize_sums X hx hg hq
  let s := hn.choose
  have hs := hn.choose_spec.1
  have hsum := hn.choose_spec.2
  let Y := HSMul.hSMul s X
  have hy := (scale_sign_grams X hx hg hs).1
  have hyg := (scale_sign_grams X hx hg hs).2
  have hrow (i : Small) : Exists fun j : Small => forall k, Y (.inl i) (.inl k) = P k j :=
    template_of_sum _ (fun k => hy _ _) (hsum.cornerRow i)
  choose p hp using hrow
  have hcol (j : Small) : Exists fun i : Small => forall k, Y (.inl k) (.inl j) = P k i :=
    template_of_sum _ (fun k => hy _ _) (hsum.cornerCol j)
  have hp_inj : Function.Injective p := by
    intro i j hij
    let t := (hcol (p i)).choose
    have ht := (hcol (p i)).choose_spec
    have hi : i = t := by
      have h : P i t = -1 := calc
        _ = Y (.inl i) (.inl (p i)) := (ht i).symm
        _ = P (p i) (p i) := hp i (p i)
        _ = -1 := by simp [P]
      by_contra hne
      simp [P, hne] at h
    have hj : j = t := by
      have h : P j t = -1 := calc
        _ = Y (.inl j) (.inl (p i)) := (ht j).symm
        _ = P (p i) (p j) := hp j (p i)
        _ = -1 := by simp [P, hij]
      by_contra hne
      simp [P, hne] at h
    exact hi.trans hj.symm
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
  let Z := Y.submatrix id (Equiv.sumCongr e (Equiv.refl (Large q)))
  have hz : Signs Z := fun i j => hy _ _
  have hzg := permute_small_columns Y e hyg
  have hcorner (i j : Small) : Z (.inl i) (.inl j) = P i j := by
    change Y (.inl i) (.inl (p j)) = _
    rw [hp i]
    simp [P, hp_inj.eq_iff, eq_comm]
  have hUpper (j : Large q) : Exists fun t : Small => forall i, Z (.inl i) (.inr j) = P i t :=
    template_of_sum _ (fun i => hz _ _) (hsum.upperCol j)
  have hLower (i : Large q) : Exists fun t : Small => forall j, Z (.inr i) (.inl j) = P j t := by
    apply template_of_sum _ (fun j => hz _ _)
    change univ.sum (fun j => Y (.inr i) (.inl (e j))) = 2
    rw [e.sum_comp (fun j => Y (.inr i) (.inl j))]
    exact hsum.lowerRow i
  choose c hc using hUpper
  choose r hr using hLower
  let D : LargeSquare q := Matrix.of fun i j => Z (.inr i) (.inr j)
  have heq : Z = positive r c D := by
    ext (i | i) (j | j)
    . exact hcorner i j
    . exact hc j i
    . exact hr i j
    . rfl
  have hcb : Balanced c := by
    apply wing_balanced
    intro i
    simp_rw [<- hc]
    exact hsum.upperRow i
  have hrb : Balanced r := by
    apply wing_balanced
    intro i
    simp_rw [<- hr]
    exact hsum.lowerCol (e i)
  have hds : Signs D := fun i j => hz _ _
  have hpgrams : Grams (positive r c D) 2 := by
    rw [<- heq]
    exact hzg
  have hfields := positive_fields r c D hpgrams
  exact Nonempty.intro {
    sign := s
    columns := e
    rowField := r
    colField := c
    largeBlock := D
    sign_spec := hs
    rows_balanced := hrb
    cols_balanced := hcb
    block_signs := hds
    field_sums := hfields
    orrick_grams := (orrick_grams_iff r c D hrb hcb hfields).mpr hpgrams
    positive_eq := heq }

end Levels.Hall
