import Young.Widths
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Hidden cells and trades of labelled real Hadamard matrices. -/

namespace Masks
noncomputable section

abbrev Mat (n : Nat) := Matrix (Fin n) (Fin n) Real
abbrev Cell (n : Nat) := Prod (Fin n) (Fin n)
abbrev Mask (n : Nat) := Finset (Cell n)
variable {n : Nat}

def delta (H Y : Mat n) : Mat n :=
  Matrix.of fun i j => (H i j - Y i j) / 2

def cells (D : Mat n) : Mask n :=
  Finset.univ.filter fun p => Ne (D p.1 p.2) 0

def Safe (M : Mask n) : Prop :=
  forall H Y : Mat n, H.IsHadamard -> Y.IsHadamard ->
    cells (delta H Y) <= M -> H = Y

def MinSafe (M : Mask n) : Prop :=
  forall H Y : Mat n, H.IsHadamard -> Y.IsHadamard ->
    (cells (delta H Y)).card = n -> cells (delta H Y) <= M -> H = Y

def PowTwo (a : Nat) : Prop := exists k : Nat, a = 2 ^ k

def Packed (M : Mask n) : Prop :=
  exists l a b : Nat, PowTwo l /\ PowTwo a /\ PowTwo b /\ l * a * b = n /\
    exists (f : Prod (Fin l) (Fin a) -> Fin n) (g : Prod (Fin l) (Fin b) -> Fin n),
      Function.Injective f /\ Function.Injective g /\
        forall i x y, Membership.mem M (f (i, x), g (i, y))

def rowCells (D : Mat n) (I : Finset (Fin n)) : Mask n :=
  (cells D).filter fun p => Membership.mem I p.1

def RowBasis (D : Mat n) (I : Finset (Fin n)) : Prop :=
  LinearIndependent Real (fun i : I => D i.val) /\
    forall i, Membership.mem
      (Submodule.span Real (Set.range (fun k : I => D k.val))) (D i)

def SparseRows : Prop :=
  forall {n : Nat} (H Y : Mat n) (R C : Finset (Fin n)), 0 < n ->
    H.IsHadamard -> Y.IsHadamard -> cells (delta H Y) <= R.product C ->
      exists I, RowBasis (delta H Y) I /\
        n * (rowCells (delta H Y) I).card <= C.card * (cells (delta H Y)).card

end
end Masks
