import Signed.Basic

/-! Direct sums respect the label action. Two copies of an ordinary
pattern give a signed pattern, as in Young 2612.10047, Section 2. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open Matrix Finset OddPart
open scoped Classical

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

theorem sign_sq {a : Real} (h : Membership.mem (unitary Real) a) : a ^ 2 = 1 := by
  simpa [pow_two] using h.1

theorem sign_ne_zero {a : Real} (h : Membership.mem (unitary Real) a) : a <> 0 := by
  intro hz
  simpa [hz] using sign_sq h

theorem sign_neg {a : Real} (h : Membership.mem (unitary Real) a) : Membership.mem (unitary Real) (-a) := by
  exact And.intro (by simpa using h.1) (by simpa using h.2)

private def Rotation.sum (A : Rotation I) (B : Rotation J) : Rotation (Sum I J) where
  perm := Equiv.sumCongr A.perm B.perm
  sign := Sum.elim A.sign B.sign
  unit := fun i => Sum.rec A.unit B.unit i
  inv := by rintro (i|j); exact congrArg Sum.inl (A.inv i); exact congrArg Sum.inr (B.inv j)
  neg := by rintro (i|j); exact A.neg i; exact B.neg j

private def swapRotation (I : Type) : Rotation (Sum I I) where
  perm := Equiv.sumComm I I
  sign := Sum.elim (fun _ => 1) (fun _ => -1)
  unit := by rintro (i|i); exact one_mem _; exact sign_neg (one_mem _)
  inv := by rintro (i|i) <;> rfl
  neg := by rintro (i|i) <;> simp

private theorem direct_hits {A : Matrix I I Real} {B : Matrix J J Real}
    {a : I -> X} {b : J -> X} {f : I -> X -> Prop} {g : J -> X -> Prop}
    (ha : forall i x, (univ.sum fun j => if a j = x then A i j ^ 2 else 0) =
      if f i x then 1 else 0)
    (hb : forall i x, (univ.sum fun j => if b j = x then B i j ^ 2 else 0) =
      if g i x then 1 else 0)
    (i : Sum I J) (x : X) :
    (univ.sum fun j => if Sum.elim a b j = x then Aux.direct A B i j ^ 2 else 0) =
      if Sum.elim f g i x then 1 else 0 := by
  cases i with
  | inl i =>
    simp only [Fintype.sum_sum_type, Aux.direct, fromBlocks, Matrix.of_apply,
      Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, pow_two, zero_mul, ite_self, sum_const_zero, add_zero]
    have h := ha i x
    simp only [pow_two] at h
    convert h using 1 <;> rfl
  | inr i =>
    simp only [Fintype.sum_sum_type, Aux.direct, fromBlocks, Matrix.of_apply,
      Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, pow_two, zero_mul, ite_self, sum_const_zero, zero_add]
    have h := hb i x
    simp only [pow_two] at h
    convert h using 1 <;> rfl

variable [DecidableEq I] [DecidableEq J]

theorem dot_of_gram {V : Matrix I I Real} {w : Nat}
    (gram : V * V^T = (w : Real) .* (1 : Matrix I I Real)) (i j : I) :
    (univ.sum fun k => V i k * V j k) = if i = j then (w : Real) else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
    congrArg (fun M : Matrix I I Real => M i j) gram

def SignedPattern.directSum {n : Nat} {tau : Equiv.Perm X}
    {f : I -> X -> Prop} {g : J -> X -> Prop}
    (A : SignedPattern n tau f) (B : SignedPattern n tau g) :
    SignedPattern n tau (Sum.elim f g) where
  W := Aux.direct A.W B.W
  lab := Sum.elim A.lab B.lab
  gram := Aux.directGram A.gram B.gram
  entry := by rintro (i|i) (j|j) <;> simp [Aux.direct, A.entry, B.entry]
  hits := direct_hits A.hits B.hits
  row := A.row.sum B.row
  col := A.col.sum B.col
  labels := by rintro (j|j); exact A.labels j; exact B.labels j
  rotate := by
    rintro (i|i) (j|j)
    . exact A.rotate i j
    . simp [Rotation.sum, Aux.direct]
    . simp [Rotation.sum, Aux.direct]
    . exact B.rotate i j

def swapCopies {n : Nat} {tau : Equiv.Perm X} {f : I -> X -> Prop}
    (free : Free tau) (W : Matrix I I Real) (lab : I -> X)
    (gram : W * W^T = (n : Real) .* (1 : Matrix I I Real))
    (entry : forall i j, W i j = 0 \/ Membership.mem (unitary Real) (W i j))
    (hits : forall i x, (univ.sum fun j => if lab j = x then W i j ^ 2 else 0) =
      if f i x then 1 else 0) :
    SignedPattern n tau (Sum.elim f (fun i x => f i (tau x))) where
  W := Aux.direct W W
  lab := Sum.elim lab (fun j => tau (lab j))
  gram := Aux.directGram gram gram
  entry := by rintro (i|i) (j|j) <;> simp [Aux.direct, entry]
  hits := direct_hits hits (by
    intro i x
    have eq (j : I) : tau (lab j) = x <-> lab j = tau x := by
      constructor
      . intro h
        exact tau.injective (h.trans (free.1 x).symm)
      . intro h
        exact (congrArg tau h).trans (free.1 x)
    simp_rw [eq]
    exact hits i (tau x))
  row := swapRotation I
  col := swapRotation I
  labels := by rintro (j|j); rfl; exact (free.1 _).symm
  rotate := by
    rintro (i|i) (j|j) <;> simp [Aux.direct, swapRotation]

theorem addRows : AddGoal := by
  intro X inst tau n a b F G hA hB
  choose I iFin iDec f hf using hA
  choose J jFin jDec g hg using hB
  cases hf.2.2 with
  | intro A =>
    cases hg.2.2 with
    | intro B =>
      refine Exists.intro (Sum I J) (Exists.intro (inferInstance : Fintype (Sum I J))
        (Exists.intro (inferInstance : DecidableEq (Sum I J)) (Exists.intro (Sum.elim f g) ?_)))
      exact And.intro (by simp [hf.1, hg.1])
        (And.intro (by rw [defect_add, hf.2.1, hg.2.1]) (Nonempty.intro (A.directSum B)))

omit [DecidableEq X] [DecidableEq I] in
private theorem defect_relabel {f : I -> X -> Prop} {tau : Equiv.Perm X}
    (free : Free tau) : defect (fun i x => f i (tau x)) = relabel tau (defect f) := by
  have eq (p s : X -> Prop) : (fun x => p (tau x)) = s <-> p = (fun x => s (tau x)) := by
    constructor
    . intro h
      funext x
      simpa only [free.1] using congrFun h (tau x)
    . intro h
      funext x
      simpa only [free.1] using congrFun h (tau x)
  funext s
  unfold defect Young.Eight.relabel
  exact Finset.sum_congr rfl fun i _ => by rw [eq (f i), eq (fun x => Not (f i x))]

theorem pairRows : PairGoal := by
  intro X inst tau n m F free h
  cases h with
  | intro f hf =>
    cases hf.1 with
    | intro W hW =>
      cases hW with
      | intro lab data =>
        refine Exists.intro (Sum (Fin m) (Fin m)) (Exists.intro inferInstance
          (Exists.intro inferInstance (Exists.intro (Sum.elim f (fun i x => f i (tau x))) ?_)))
        refine And.intro (by simp) (And.intro ?_ ?_)
        . rw [defect_add, defect_relabel free, hf.2]
        . exact Nonempty.intro (swapCopies free W lab data.1 data.2.1 data.2.2)

end Young.Eight.Rows.Signed
