module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Finset.SymmDiff

/-! Integer distances and Gram errors for square sign matrices. -/

@[expose] public section
namespace NearMiss

open Finset

abbrev Mat (n : Nat) := Matrix (Fin n) (Fin n) Int

variable {n : Nat}

def IsSign (X : Mat n) : Prop :=
  forall i j, Or (X i j = 1) (X i j = -1)

/-- Only the row identity is assumed. -/
def IsHadamard (Y : Mat n) : Prop :=
  And (IsSign Y) (Y * Y.transpose = HSMul.hSMul (n : Int) (1 : Mat n))

def rowDot (X : Mat n) (i j : Fin n) : Int :=
  univ.sum fun c => X i c * X j c

def changed (X Y : Mat n) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun c => Ne (X i c) (Y i c)

def k (X Y : Mat n) (i : Fin n) : Int := (changed X Y i).card

def d (X Y : Mat n) : Int := univ.sum (k X Y)

/-- Sum over ordered pairs of distinct rows. -/
def offDiag (f : Fin n -> Fin n -> Int) : Int :=
  univ.sum fun i => (univ.erase i).sum (f i)

def absSum (X : Mat n) : Int := offDiag fun i j => |rowDot X i j|

def E (X : Mat n) : Int := offDiag fun i j => rowDot X i j ^ 2

/-- Squared Frobenius norm of the full Gram error, including the diagonal. -/
def gramError (X : Mat n) : Int :=
  let G := X * X.transpose - HSMul.hSMul (n : Int) (1 : Mat n)
  univ.sum fun i => univ.sum fun j => G i j ^ 2

/-- All distances realized by comparison with a Hadamard matrix of order n. -/
def distances (X : Mat n) : Set Int :=
  {a | Exists fun Y => And (IsHadamard Y) (d X Y = a)}

/-- The minimum when a Hadamard matrix exists. See `minDist_spec`. -/
noncomputable def minDist (X : Mat n) : Int := sInf (distances X)

end NearMiss
