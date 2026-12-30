module
/- Adapted from Harshit Verma, arXiv:2612.27940, Section 3,
   anc/lean/OddPart/Seed.lean. Ported to Lean 4.38.0-rc2. -/
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic

/-!
The order-sixteen certificate.  The kernel checks all finite identities.
Each bit encodes one entry. The first column is the low bit, and a set bit
means +1. The diagonal of U is prescribed separately.
-/
@[expose] public section

namespace OddPart
open Matrix

scoped infix:50 " <> " => Ne
scoped notation:73 A:73 " *K " B:74 => Matrix.kroneckerMap (fun x y => x * y) A B
scoped infixr:73 " .* " => HSMul.hSMul
scoped postfix:1024 "^T" => Matrix.transpose

abbrev Sq (Idx : Type) := Matrix Idx Idx Int
def Signed (A : Sq Idx) : Prop := forall i j, A i j = 1 \/ A i j = -1
def SkewEntries [DecidableEq Idx] (U : Sq Idx) : Prop :=
  forall i j, if i = j then U i j = 0 else U i j = 1 \/ U i j = -1
def Anti [Fintype Idx] (A B : Sq Idx) : Prop := A * B = -(B * A)

namespace Seed
abbrev B := Fin 16
def bitSign (n : Nat) (j : B) : Int := if n / 2^j.val % 2 = 1 then 1 else -1

def Urow (i : B) : Nat :=
  ![49150, 55720,  5474,  3012, 50958, 41304, 37522, 29492,
    65088, 43046, 25322, 50420,  3640, 22622, 37485, 13452] i

def U : Sq B := Matrix.of fun i j => if i = j then 0 else bitSign (Urow i) j

def Prow (i : B) : Nat :=
  ![56444, 61282, 61925, 23377, 47657, 35127, 26703, 15620,
    23470, 61722, 56451, 15867, 61341, 47830, 38735, 30263] i

def P : Sq B := Matrix.of fun i j => bitSign (Prow i) j

def Crow (i : B) : Nat :=
  ![39886, 46679, 22319, 12285, 12666, 58140, 64923, 34121,
    53501, 43055, 25806, 31305, 18775, 52858, 64868, 58339] i

def C : Sq B := Matrix.of fun i j => bitSign (Crow i) j

def Frow (i : B) : Nat :=
  ![31483, 22501, 46690, 12585, 12113, 64847, 58167, 25731,
    17797,  4264, 15689, 56526,  3792, 41986, 35100, 26779] i

def F : Sq B := Matrix.of fun i j => bitSign (Frow i) j

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
private theorem all2 (f : B -> B -> Prop) (d : forall i j, Decidable (f i j))
    (h : @decide (forall i j, f i j)
      (@Nat.decidableForallFin 16 _ (fun i => @Nat.decidableForallFin 16 _ (d i))) = true) :
    forall i j, f i j :=
  @of_decide_eq_true _ (@Nat.decidableForallFin 16 _
    (fun i => @Nat.decidableForallFin 16 _ (d i))) h

theorem uEntries : SkewEntries U := by
  unfold SkewEntries
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem pEntries : Signed P := by
  unfold Signed
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem cEntries : Signed C := by
  unfold Signed
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem fEntries : Signed F := by
  unfold Signed
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel

theorem ut : U^T = -U := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem pt : P^T = P := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem ct : C^T = C := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem uu : U * U = (-15 : Int) .* (1 : Sq B) := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem pp : P * P = (16 : Int) .* (1 : Sq B) := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem cc : C * C = (16 : Int) .* (1 : Sq B) := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem ff : F * F = 0 := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem ft : F * F^T + F^T * F = (32 : Int) .* (1 : Sq B) := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem up : U * P = -(P * U) := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem uc : U * C = -(C * U) := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem uf : U * F = -(F * U) := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem pc : P * C = C * P := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem pf : P * F = F * P := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
theorem cf : C * F = -(F * C) := by
  apply Matrix.ext
  refine all2 _ ?_ ?_
  . intro i j; infer_instance
  decide +kernel
end Seed
end OddPart
