module
/- Adapted from Harshit Verma, arXiv:2612.27940, Section 3,
   anc/lean/OddPart/Mask.lean. Ported to Lean 4.38.0-rc2. -/
public import OddPart.Cycle
@[expose] public section

/-!
A uniform proof for disjoint signed masks in either orientation.
The hypotheses are the partition and the periodic norm sum.
-/

namespace OddPart
open Matrix
open scoped Kronecker

variable {n a r : Nat} [NeZero n] {Idx3 : Type}

def Cyclic (M : Sq (Fin n)) : Prop := forall x y, M x y = M 0 (y-x)
def Blank (v : Idx3 -> Int) : Prop := forall i, v i = 0
def Active (v : Idx3 -> Int) : Prop :=
  Exists fun i => (v i = 1 \/ v i = -1) /\ forall j, j <> i -> v j = 0

theorem Cyclic.tr {M : Sq (Fin n)} (h : Cyclic M) : Cyclic M^T := by
  intro x y
  rw [transpose_apply, transpose_apply, h y x, h (y-x) 0, zero_sub, neg_sub]

theorem Cyclic.expand {M : Sq (Fin n)} (h : Cyclic M) :
    M = Finset.univ.sum (fun t : Fin n => M 0 t .* shift t) := by
  ext x y
  rw [h x y, Matrix.sum_apply]
  simp [shift]

theorem Cyclic.comm {M N : Sq (Fin n)} (h : Cyclic M) (h' : Cyclic N) :
    M * N = N * M := by
  rw [h.expand, h'.expand, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, sh_comm, smul_comm]

/-- Each unordered pair of distinct points gets a unique signed orientation. -/
structure Masks (a r : Nat) where
  b : Fin r -> Sq (Cycle a)
  circ : forall i, Cyclic (b i)
  norm : Finset.univ.sum (fun i => b i * (b i)^T) = (a : Int) .* (1 : Sq (Cycle a))
  hole : forall x, Blank (fun i => b i x x)
  partition : forall x y, x <> y ->
    (Active (fun i => b i x y) /\ Blank (fun i => b i y x)) \/
    (Blank (fun i => b i x y) /\ Active (fun i => b i y x))

theorem families (r : Nat) :
    Exists fun I : Type => Exists fun f : Fintype I =>
      Exists fun d : DecidableEq I => Nonempty (@Family I f d r) := by
  induction r with
  | zero =>
    exact Exists.intro Unit (Exists.intro inferInstance
      (Exists.intro inferInstance (Nonempty.intro Family.start)))
  | succ r ih =>
    cases ih with | intro I ih =>
    cases ih with | intro f ih =>
    cases ih with | intro d ih =>
    cases ih with | intro s =>
    exact Exists.intro (Prod Seed.B I) (Exists.intro inferInstance
      (Exists.intro inferInstance (Nonempty.intro s.grow)))

namespace Masks

variable {I : Type} [Fintype I] [DecidableEq I] (m : Masks a r) (s : Family I r)
def term (i : Fin r) : Family.Full I a := s.l i *K m.b i
def Y : Family.Full I a := Finset.univ.sum (m.term s)
def U : Family.Full I a := s.u *K (1 : Sq (Cycle a))
def C : Family.Full I a := s.c *K (1 : Sq (Cycle a))

end Masks
end OddPart
