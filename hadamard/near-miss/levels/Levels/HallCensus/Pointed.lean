module

public import Levels.HallCensus.Base0
public import Levels.HallCensus.Base1
public import Levels.HallCensus.Base2
public import Levels.HallCensus.MarkProof
import Mathlib.Tactic

/-! Three, three and one marked choices suffice for the three bases. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked
open _root_.Levels.DistanceExamples

def bases (b : Fin 3) := if b = 0 then base0 else if b = 1 then base1 else base2
def roots (b : Fin 3) := if b = 0 then roots0 else if b = 1 then roots1 else roots2
def H (b : Fin 3) : M := unpack (bases b)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem hadamard (b : Fin 3) : IsHadamard (H b) := by
  constructor
  . intro i j
    simp only [H,unpack,Matrix.of_apply]
    split <;> simp
  ext i j
  rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  fin_cases b <;> revert i j <;> decide +kernel

theorem counts (b : Fin 3) :
    And ((marks (bases b)).length = 1140) ((roots b).size = if b = 2 then 1 else 3) := by
  fin_cases b
  . exact And.intro size0 rfl
  . exact And.intro size1 rfl
  exact And.intro size2 rfl

theorem representatives (b : Fin 3) (w : Nat) (hm : Membership.mem (marks (bases b)) w) :
    Hit (H b) (roots b) w := by
  fin_cases b
  . exact cover auto0 edges0 cover0 hm
  . exact cover auto1 edges1 cover1 hm
  exact cover auto2 edges2 cover2 hm

/-- The order twenty classification used in Orrick,
arXiv:math/0507515v4, Section 6, with explicit representatives. -/
def Classified : Prop :=
  forall X : M, IsHadamard X -> Exists fun b : Fin 3 => Equivalent (H b) X

end NearMiss.Levels.HallCensus.Marked
