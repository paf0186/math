module

public import TwoPair.Construction
public import Mathlib.Data.Fin.VecNotation
import TwoPair.Check

/-!
# Goethals–Seidel over a finite abelian group

The labels coincide cell by cell, so there is no mask hypothesis.
-/

@[expose] public section

namespace TwoPair

namespace GS

/-- The diagonal block, a reversed block, and a reversed transpose respectively. -/
def diag : Cell := ⟨0, 0, 1, 1, false⟩
def block (p : Fin 4) (s : ℤ) : Cell := ⟨p, p, s, s, true⟩
def trans (p : Fin 4) (s : ℤ) : Cell := ⟨p, p, s, -s, true⟩

def table : Table 4 :=
  ![![diag, block 1 1, block 2 1, block 3 1],
    ![block 1 (-1), diag, trans 3 (-1), trans 2 1],
    ![block 2 (-1), trans 3 1, diag, trans 1 (-1)],
    ![block 3 (-1), trans 2 (-1), trans 1 1, diag]]

theorem matched : ∀ i j, (table i j).e = (table i j).o := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem cert : Certified table 1 := by
  apply Packed.certify (by decide) (by decide)
  · decide +kernel

end GS

/-- The ordinary Goethals–Seidel order follows from complementarity alone. -/
theorem goethals_seidel {G : Type} [AddCommGroup G] [Fintype G] {f : Fin 4 → G → ℤ}
    (hf : Complementary f) : HasHadamard (4 * Fintype.card G) := by
  apply compatible_order GS.cert (by decide) hf (0 : G)
  intro i j x
  rw [GS.matched]

end TwoPair
