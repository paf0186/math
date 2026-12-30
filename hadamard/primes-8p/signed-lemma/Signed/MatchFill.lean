import Signed.MatchOrbit
import Signed.MatchPadding

/-! Fill the two column classes in each label orbit with the same
Hadamard matrix, as in Young 2612.10047, Section 2. The signed action
then implies the two identities of every rotation cell. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open Matrix Finset OddPart
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

omit [Fintype X] in
private theorem fiber_card {n w : Nat} {tau : Equiv.Perm X}
    (A : SignedPattern (2*n) tau (fun _ : I => fun _ => True))
    (hn : 0 < n) (hi : Fintype.card I = 2*n*w) (l : X) :
    Fintype.card {j // A.lab j = l} = w := by
  have hN : ((2*n : Nat) : Real) <> 0 := by exact_mod_cast (show 2*n <> 0 by omega)
  have col (j : I) : (univ.sum fun i => A.W i j ^ 2) = ((2*n : Nat) : Real) := by
    simpa [Matrix.mul_apply, pow_two] using
      congrArg (fun M : Matrix I I Real => M j j) (columnGram hN A.gram)
  have count : (univ.sum fun i => univ.sum fun j =>
      if A.lab j = l then A.W i j ^ 2 else 0) =
      ((2*n : Nat) : Real) * w := by simp [A.hits, hi]
  rw [Finset.sum_comm] at count
  have eval (j : I) : (univ.sum fun i => if A.lab j = l then A.W i j ^ 2 else 0) =
      if A.lab j = l then ((2*n : Nat) : Real) else 0 := by
    by_cases h : A.lab j = l <;> simp [h, col]
  simp_rw [eval] at count
  rw [<- Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm] at count
  rw [Fintype.card_subtype]
  exact_mod_cast (mul_right_inj' hN).mp count

private def labelHalf (tau : Equiv.Perm X) (x : X) : Prop :=
  Fintype.equivFin X x < Fintype.equivFin X (tau x)

omit [DecidableEq X] in
private theorem labelHalf_flip {tau : Equiv.Perm X} (free : Free tau) (x : X) :
    labelHalf tau (tau x) <-> Not (labelHalf tau x) := by
  unfold labelHalf
  rw [free.1, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left ((Fintype.equivFin X).injective.ne (free.2 x)))

private theorem real_sign {x : Real} (h : Membership.mem (unitary Real) x) : x = 1 \/ x = -1 := by
  have h' := sign_sq h
  have zero : (x - 1) * (x + 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp zero with h|h
  . exact Or.inl (sub_eq_zero.mp h)
  . exact Or.inr (eq_neg_of_add_eq_zero_left h)

omit [Fintype I] [DecidableEq I] in
private theorem rowHalf_flip {A : Rotation I} (i : I) :
    A.sign (A.perm i) = 1 <-> A.sign i <> 1 := by
  rcases real_sign (A.unit i) with h|h <;> norm_num [A.neg, h]

private theorem one_in_class {w : Nat} {u : Fin w -> Real}
    (entry : forall k, u k = 0 \/ Membership.mem (unitary Real) (u k)) (hs : (univ.sum fun k => u k ^ 2) = 1) :
    Exists fun k => Membership.mem (unitary Real) (u k) /\ forall j, j <> k -> u j = 0 := by
  choose k hk using Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have un : Membership.mem (unitary Real) (u k) := (entry k).resolve_left (fun h => hk.2 (by simp [h]))
  refine Exists.intro k (And.intro un ?_)
  have hs' := Finset.sum_erase_add (Finset.univ : Finset (Fin w)) (fun k => u k ^ 2)
    (Finset.mem_univ k)
  rw [hs, sign_sq un] at hs'
  have zero : ((univ.erase k).sum fun j => u j ^ 2) = 0 := by linarith only [hs']
  intro j hj
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)] at zero
  simpa using zero j (Finset.mem_erase.mpr (And.intro hj (Finset.mem_univ j)))

theorem Width.fillCells {n w : Nat} {tau : Equiv.Perm X} (W : Width n w tau)
    (free : Free tau) (hn : 0 < n) (hw : 0 < w) (labelCount : Fintype.card X = 2*n)
    (seed : H w) : Cells (n*w) := by
  choose I iFin iDec hWidth using W
  let A := Classical.choice hWidth.2
  have hI := hWidth.1
  choose S hS using seed
  let K := {l : X // labelHalf tau l}
  let L := Prod K Bool
  let label : Equiv L X := orbitPairs tau (labelHalf tau) (labelHalf_flip free)
  let C := Prod L (Fin w)
  let base (l : K) : Equiv (Fin w) {j // A.lab j = l.val} :=
    (Fintype.equivFinOfCardEq (fiber_card A hn hI l.val)).symm
  let lift (l : K) : Equiv {j // A.lab j = l.val} {j // A.lab j = tau l.val} :=
    A.col.perm.subtypeEquiv (fun j => by rw [A.labels, tau.injective.eq_iff])
  let fiber (l : L) : Equiv (Fin w) {j // A.lab j = label l} :=
    match l with
    | (x,false) => base x
    | (x,true) => (base x).trans (lift x)
  let columns : Equiv C I :=
    (Equiv.sigmaEquivProd L (Fin w)).symm.trans
      ((Equiv.sigmaCongr label fiber).trans (Equiv.sigmaFiberEquiv A.lab))
  have lab (l : L) (k : Fin w) : A.lab (columns (l,k)) = label l := (fiber l k).property
  have turn (l : K) (k : Fin w) : columns ((l,true),k) = A.col.perm (columns ((l,false),k)) := rfl
  let scalar (c : C) : Real := if c.1.2 then A.col.sign (columns ((c.1.1,false),c.2)) else 1
  have scalar_unit (c : C) : Membership.mem (unitary Real) (scalar c) := by
    unfold scalar
    split
    . exact A.col.unit _
    . exact one_mem _
  let V : Matrix I C Real := Matrix.of fun i c => scalar c * A.W i (columns c)
  have Vgram : V * V^T = ((2*n : Nat) : Real) .* (1 : Matrix I I Real) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [transpose_apply, V, of_apply]
    simp_rw [show forall c, scalar c * A.W i (columns c) * (scalar c * A.W j (columns c)) =
      A.W i (columns c) * A.W j (columns c) from fun c => by
        linear_combination (A.W i (columns c) * A.W j (columns c)) * sign_sq (scalar_unit c)]
    rw [Equiv.sum_comp columns (fun c : I => A.W i c * A.W j c)]
    simpa [Matrix.one_apply] using dot_of_gram A.gram i j
  have ihit (i : I) (l : L) : (univ.sum fun k : Fin w => V i (l,k) ^ 2) = 1 := by
    have h := A.hits i (label l)
    simp only [ite_true] at h
    rw [<- columns.sum_comp (fun j => if A.lab j = label l then A.W i j ^ 2 else 0),
      Fintype.sum_prod_type] at h
    simp_rw [lab, label.injective.eq_iff] at h
    rw [Finset.sum_eq_single l] at h
    . simpa [V, mul_pow, sign_sq, scalar_unit] using h
    . intro g _ hg
      simp [hg]
    . simp
  have Vunit (i : I) (c : C) : V i c = 0 \/ Membership.mem (unitary Real) (V i c) := by
    rcases A.entry i (columns c) with h|h
    . exact Or.inl (by simp [V,h])
    . exact Or.inr (mul_mem (scalar_unit c) h)
  have Vfalse (i : I) (l : K) (k : Fin w) :
      V (A.row.perm i) ((l,true),k) = A.row.sign i * V i ((l,false),k) := by
    simp only [V, of_apply, scalar, ite_true, Bool.false_eq_true, ite_false,
      one_mul, turn, A.rotate]
    linear_combination (A.row.sign i * A.W i (columns ((l,false),k))) *
      sign_sq (A.col.unit (columns ((l,false),k)))
  have Vtrue (i : I) (l : K) (k : Fin w) :
      V (A.row.perm i) ((l,false),k) = -(A.row.sign i * V i ((l,true),k)) := by
    have h := A.rotate i (columns ((l,true),k))
    rw [turn, A.col.inv, A.col.neg] at h
    simpa [V, scalar, turn, mul_assoc] using h
  let D : Matrix C C Real := Matrix.of fun a b => if a.1 = b.1 then S a.2 b.2 else 0
  have dotS (i j : Fin w) : (univ.sum fun k => S i k * S j k) = if i = j then (w : Real) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrArg (fun M : Matrix (Fin w) (Fin w) Real => M i j) hS.mul_conjTranspose
  have Dgram : D * D^T = (w : Real) .* (1 : Matrix C C Real) := by
    ext p q
    cases p
    cases q
    rename_i i a j b
    rw [Matrix.mul_apply]
    simp only [transpose_apply, D, of_apply]
    change (univ.sum fun c : Prod L (Fin w) =>
      (if i = c.1 then S a c.2 else 0) * (if j = c.1 then S b c.2 else 0)) = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    . by_cases h : i = j
      . subst j
        simp [dotS, Matrix.one_apply]
      . simp [h, Ne.symm h]
    . intro l _ hl
      simp [hl.symm]
    . simp
  let M := V * D
  have eval (i : I) (l : L) (j : Fin w) :
      M i (l,j) = (univ.sum fun k : Fin w => V i (l,k) * S k j) := by
    rw [show M = V * D from rfl, Matrix.mul_apply]
    simp only [D, of_apply]
    change (univ.sum fun c : Prod L (Fin w) => V i c * (if c.1 = l then S c.2 j else 0)) = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
    . simp
    . intro g _ hg
      simp [hg]
    . simp
  have unit (i : I) (l : L) (j : Fin w) : Membership.mem (unitary Real) (M i (l,j)) := by
    choose k hk using one_in_class (fun k => Vunit i (l,k)) (ihit i l)
    rw [eval, Finset.sum_eq_single k]
    . exact mul_mem hk.1 (hS.apply_mem k j)
    . intro a _ ha
      rw [hk.2 a ha, zero_mul]
    . simp
  have Mgram : M * M^T = ((2*n*w : Nat) : Real) .* (1 : Matrix I I Real) := by
    change (V * D) * (V * D)^T = _
    rw [transpose_mul, Matrix.mul_assoc, <- Matrix.mul_assoc D, Dgram, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Vgram, smul_smul]
    simp only [Nat.cast_mul, mul_comm (w : Real)]
  have rcard : Fintype.card {i : I // A.row.sign i = 1} = n*w := by
    have h := Fintype.card_congr (orbitPairs A.row.perm (fun i => A.row.sign i = 1) (rowHalf_flip (A := A.row)))
    rw [Fintype.card_prod, Fintype.card_bool, hI] at h
    linarith
  have lcard : Fintype.card K = n := by
    have h := Fintype.card_congr label
    rw [Fintype.card_prod, Fintype.card_bool, labelCount] at h
    omega
  let J := Prod (Fin (n*w)) Bool
  let rowRep := (Fintype.equivFinOfCardEq rcard).symm
  let rowIndex : Equiv J I :=
    (Equiv.prodCongr rowRep (Equiv.refl Bool)).trans
      (orbitPairs A.row.perm (fun i => A.row.sign i = 1) (rowHalf_flip (A := A.row)))
  let colRep : Equiv (Fin (n*w)) (Prod K (Fin w)) :=
    (Fintype.equivFinOfCardEq (by simp [lcard])).symm
  let colIndex : Equiv J C :=
    (Equiv.prodCongr colRep (Equiv.refl Bool)).trans
      ((Equiv.prodAssoc K (Fin w) Bool).trans
        ((Equiv.prodCongr (Equiv.refl K) (Equiv.prodComm (Fin w) Bool)).trans
          (Equiv.prodAssoc K Bool (Fin w)).symm))
  let result : Matrix J J Real := M.submatrix rowIndex colIndex
  refine Exists.intro result (And.intro (Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_) ?_)
  . intro i j
    exact unit (rowIndex i) (colIndex j).1 (colIndex j).2
  . ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, result, submatrix_apply]
    rw [Equiv.sum_comp colIndex (fun c : C => M (rowIndex i) c * M (rowIndex j) c)]
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.card_prod, mul_comm 2,
      rowIndex.injective.eq_iff, Nat.cast_mul, mul_assoc, mul_left_comm] using
      congrArg (fun N : Matrix I I Real => N (rowIndex i) (rowIndex j)) Mgram
  . apply IsRegular.of_ne_zero
    have hnw : 0 < n*w := Nat.mul_pos hn hw
    have hcard : Fintype.card J <> 0 := by simp [J, hnw.ne']
    exact_mod_cast hcard
  . intro i j
    have row0 : rowIndex (i,false) = (rowRep i).val := rfl
    have row1 : rowIndex (i,true) = A.row.perm (rowRep i).val := rfl
    have col (b : Bool) : colIndex (j,b) = (( (colRep j).1,b),(colRep j).2) := rfl
    have hrep : A.row.sign (rowRep i).val = 1 := (rowRep i).property
    simp only [result, submatrix_apply, row0, row1, col, eval, Vfalse, Vtrue, hrep,
      one_mul, neg_mul, Finset.sum_neg_distrib, and_self]

theorem fill : FillGoal := by
  intro X inst dec tau n r d k free odd labels hk hd fits width dy seed
  have hr : 0 < r := (Nat.mul_pos hd.pos (by unfold B; positivity)).trans_le fits
  have ans := (padToOrder free labels hd fits width dy).fillCells free odd.pos
    (by omega) labels seed
  rwa [show n*(4*r) = 4*n*r by ring] at ans

theorem Cells.positive_determinants {m : Nat} (h : Cells m) :
    Exists fun A : Matrix (Prod (Fin m) Bool) (Prod (Fin m) Bool) Real =>
      A.IsHadamard /\ forall i j,
        A (i,false) (j,false) * A (i,true) (j,true) -
          A (i,false) (j,true) * A (i,true) (j,false) = 2 := by
  choose A hA using h
  refine Exists.intro A (And.intro hA.1 ?_)
  intro i j
  rw [(hA.2 i j).1, (hA.2 i j).2]
  linear_combination sign_sq (hA.1.apply_mem (i,false) (j,false)) +
    sign_sq (hA.1.apply_mem (i,false) (j,true))

end Young.Eight.Rows.Signed
