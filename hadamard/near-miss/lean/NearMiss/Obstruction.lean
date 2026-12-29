module

public import NearMiss.Family
public import NearMiss.Matching

/-! The equality examples are also local minima for every rectangle. -/
@[expose] public section
namespace NearMiss

def obstruction {n : Nat} (X : Mat n) : Prop :=
  And (IsSign X) (And (gramError X = 16 * (n : Int))
    (And (minDist X = (n : Int))
      (And (Exists fun H => And (IsHadamard H) (d X H = (n : Int)))
        (forall R C, gramError X <= gramError (reverseRect X R C)))))

theorem family_obstruction {q : Nat} {K : Mat q} (hq : 2 <= q)
    (hk : IsSkewHadamard K) : obstruction (familyX K) :=
  And.intro (familyX_sign hk) (And.intro (familyX_gramError hk)
    (And.intro (familyX_minDist hk) (And.intro
      (Exists.intro (familyY K) (And.intro (familyY_hadamard hk) (familyXY_d hk)))
      (gramError_le_reverseRect (by omega) (familyX_sign hk)
        (RowMatching.of_partner (halfSwap q) (familyX_rowDot hk))
        (RowMatching.of_partner (halfSwap q) (familyX_colDot hk))))))

theorem exists_obstruction (t : Nat) :
    Exists (fun X : Mat (2 ^ (t + 3)) => obstruction X) := by
  rw [show 2 ^ (t + 3) = 4 * 2 ^ (t + 1) from by
    rw [show t + 3 = t + 1 + 2 from rfl, pow_add, Nat.mul_comm,
      show (2 : Nat) ^ 2 = 4 by decide]]
  cases exists_skew_pow (t+1) with
  | intro K hK =>
    have h : 0 < (2 : Nat) ^ t := Nat.pow_pos (by decide)
    exact Exists.intro _ (family_obstruction (by rw [pow_succ]; omega) hK)

end NearMiss
