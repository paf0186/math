module

public import NearMiss.Bounds
public import NearMiss.Invariance

/-! Shared predicates for the two-entry threshold. -/
@[expose] public section
namespace NearMiss.Cutoff

open Finset
variable {n : Nat}

def defect (X : Mat n) : Mat n :=
  X * X.transpose - HSMul.hSMul (n : Int) (1 : Mat n)

def flip (X : Mat n) (i j : Fin n) : Mat n :=
  Matrix.of fun a b => if a = i then (if b = j then -X a b else X a b) else X a b

def score (X : Mat n) (i j : Fin n) : Int :=
  X i j * (defect X * X) i j

def homogeneous (X : Mat n) : Prop :=
  forall i j, Dvd.dvd (4 : Int) (defect X i j)

def singletonSide (X : Mat n) (i : Fin n) : Prop :=
  forall j k, Iff (Dvd.dvd (4 : Int) (defect X j k)) (Iff (j = i) (k = i))

def pairSide (X : Mat n) (s : Finset (Fin n)) : Prop :=
  And (s.card = 2) (forall i j, |defect X i j| =
    if Iff (Membership.mem s i) (Membership.mem s j) then 0 else 2)

def doubleCase (X : Mat n) : Prop :=
  And (Exists (pairSide X))
      (Or (homogeneous X.transpose) (Exists (pairSide X.transpose)))

def strip (X : Mat n) : Prop :=
  And (16 * ((n : Int) - 2) <= E X) (E X < 16 * (n : Int))

/-- Mark, aiXiv 2611.03103, Lemma 3.1 (the diagonal term removed). -/
def MarkFlip : Prop :=
  forall {m : Nat} (Z : Mat m), IsSign Z -> forall i j,
    E (flip Z i j) = E Z + 8 * ((m : Int) - 1 - score Z i j)

/-- Henriksson v1, Corollary 3.2 in terms of the two Gram defects. -/
def HomogeneousGap : Prop :=
  forall {m : Nat} (Z : Mat m), Dvd.dvd 4 m -> IsSign Z ->
    homogeneous Z -> homogeneous Z.transpose -> 0 < E Z -> 16 * (m : Int) <= E Z

/-- Henriksson v1, Theorem 1.1, positive energy part without uniqueness. -/
def OneRecovery : Prop :=
  forall {m : Nat} (Z : Mat m), Dvd.dvd 4 m -> IsSign Z -> 0 < E Z ->
    E Z < 16 * ((m : Int) - 2) ->
    And (E Z = 8 * ((m : Int) - 1)) (Exists fun i => Exists fun j => IsHadamard (flip Z i j))

theorem defect_eq (X : Mat n) (i j : Fin n) :
    defect X i j = rowDot X i j - (if i = j then (n : Int) else 0) := by
  rw [rowDot_eq_mul]
  unfold defect
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split <;> simp

theorem defect_self {X : Mat n} (hx : IsSign X) (i : Fin n) : defect X i i = 0 := by
  simp [defect_eq,hx.rowDot_self]

theorem defect_comm (X : Mat n) (i j : Fin n) : defect X i j = defect X j i := by
  rw [defect_eq,defect_eq,rowDot_comm X j i]
  by_cases h : i = j
  case pos => simp [h]
  case neg => simp [h,Ne.symm h]

theorem E_defect {X : Mat n} (hx : IsSign X) :
    E X = univ.sum (fun i => univ.sum fun j => defect X i j ^ 2) :=
  E_eq_gramError hx

theorem flip_sign {X : Mat n} (hx : IsSign X) (i j : Fin n) : IsSign (flip X i j) := by
  intro a b
  unfold flip
  simp only [Matrix.of_apply]
  split
  case isTrue =>
    split
    case isTrue => rcases hx a b with h|h <;> simp [h]
    case isFalse => exact hx a b
  case isFalse => exact hx a b

end NearMiss.Cutoff
