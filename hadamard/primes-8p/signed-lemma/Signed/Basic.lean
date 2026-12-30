import Eight.FinishRows
import Eight.SquareFactors

/- Signed refinement of Young 2612.10047, Theorem 2.1.
The row and column actions use the same convention for signs.
Rotating both indices multiplies the entry by the two signs. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open Matrix Finset OddPart
open scoped Classical

structure Rotation (I : Type) where
  perm : Equiv.Perm I
  sign : I -> Real
  unit : forall i, Membership.mem (unitary Real) (sign i)
  inv : forall i, perm (perm i) = i
  neg : forall i, sign (perm i) = -sign i

variable {X I : Type} [DecidableEq X]

structure SignedPattern [Fintype I] [DecidableEq I] (n : Nat)
    (tau : Equiv.Perm X) (f : I -> X -> Prop) where
  W : Matrix I I Real
  lab : I -> X
  gram : W * W^T = (n : Real) .* (1 : Matrix I I Real)
  entry : forall i j, W i j = 0 \/ Membership.mem (unitary Real) (W i j)
  hits : forall i x, (univ.sum fun j => if lab j = x then W i j ^ 2 else 0) =
    if f i x then 1 else 0
  row : Rotation I
  col : Rotation I
  labels : forall j, lab (col.perm j) = tau (lab j)
  rotate : forall i j, W (row.perm i) (col.perm j) = row.sign i * col.sign j * W i j

def Realized (n m : Nat) (tau : Equiv.Perm X) (F : Counts X) : Prop :=
  Exists fun I : Type => Exists fun _inst : Fintype I => Exists fun _dec : DecidableEq I =>
    Exists fun f : I -> X -> Prop => Fintype.card I = m /\ defect f = F /\
      Nonempty (SignedPattern n tau f)

def Width (n b : Nat) (tau : Equiv.Perm X) : Prop :=
  Exists fun I : Type => Exists fun _inst : Fintype I => Exists fun _dec : DecidableEq I =>
    Fintype.card I = 2*n*b /\
      Nonempty (SignedPattern (2*n) tau (fun _ : I => fun _ => True))

def Free (tau : Equiv.Perm X) : Prop :=
  (forall x, tau (tau x) = x) /\ forall x, tau x <> x

def Cells (m : Nat) : Prop :=
  Exists fun H : Matrix (Prod (Fin m) Bool) (Prod (Fin m) Bool) Real =>
    H.IsHadamard /\ forall i j,
      H (i,true) (j,true) = H (i,false) (j,false) /\
      H (i,true) (j,false) = -H (i,false) (j,true)

def PairGoal : Prop :=
  forall {X : Type} [DecidableEq X] {tau : Equiv.Perm X} {n m : Nat} {F : Counts X},
    Free tau -> Realizes n m F -> Realized n (m+m) tau (F + relabel tau F)

def AddGoal : Prop :=
  forall {X : Type} [DecidableEq X] {tau : Equiv.Perm X} {n a b : Nat} {F G : Counts X},
    Realized n a tau F -> Realized n b tau G -> Realized n (a+b) tau (F+G)

def MatchGoal : Prop :=
  forall {X : Type} [Fintype X] [DecidableEq X] {tau : Equiv.Perm X} {n b : Nat},
    Free tau -> Odd n -> Fintype.card X = 2*n ->
    Realized n (2*n*b) tau 0 -> Width n b tau

def FillGoal : Prop :=
  forall {X : Type} [Fintype X] [DecidableEq X] {tau : Equiv.Perm X} {n r d k : Nat},
    Free tau -> Odd n -> Fintype.card X = 2*n -> 2 <= k -> Odd d -> d * B k <= r ->
    Width n (4*d) tau -> R (2*n) (2^k) -> H (4*r) -> Cells (4*n*r)

end Young.Eight.Rows.Signed
