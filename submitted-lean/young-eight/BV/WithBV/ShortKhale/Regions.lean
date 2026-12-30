module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! Khale, arXiv:2210.06457v1, Theorem 1.1. -/

@[expose] public section
open Complex

namespace ShortKhale

/-- Khale, Theorem 1.1, region (1.2). -/
def KhaleRegion12 : Prop :=
  forall (q : Nat) [NeZero q], 3 <= q ->
    forall (chi : DirichletCharacter Complex q) (sigma t : Real), 10 <= |t| ->
    1 - 1 / (10.5 * Real.log q +
      61.5 * Real.log |t| ^ (2 / 3 : Real) * Real.log (Real.log |t|) ^ (1 / 3 : Real)) <= sigma ->
    Ne (chi.LFunction (sigma + t * I)) 0

/-- Khale, Theorem 1.1, region (1.3). A larger threshold preserves
the conclusion, so we may require the threshold to be at least 10. -/
def KhaleRegion13 : Prop :=
  Exists fun Y0 : Real => And (10 <= Y0) <|
    forall (q : Nat) [NeZero q], 3 <= q ->
      forall (chi : DirichletCharacter Complex q) (sigma t : Real), Y0 <= |t| ->
      1 - 1 / (10.1 * Real.log q +
        49.13 * Real.log |t| ^ (2 / 3 : Real) * Real.log (Real.log |t|) ^ (1 / 3 : Real)) <= sigma ->
      Ne (chi.LFunction (sigma + t * I)) 0

/-- Khale, Theorem 1.1. -/
def KhaleThm11 : Prop := And KhaleRegion12 KhaleRegion13

end ShortKhale
