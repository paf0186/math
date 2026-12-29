module

public import NearMiss.Basic

/-! Reindexing preserves all attainable distances. Transposition preserves
the Gram error by cyclicity of the trace. -/

public section
namespace NearMiss

open Finset

variable {n : Nat} {X Y : Mat n}

section Permutations

variable (r c : Equiv.Perm (Fin n))

theorem IsSign.perm (hX : IsSign X) : IsSign (X.submatrix r c) :=
  fun i j => hX (r i) (c j)

theorem IsHadamard.perm (hY : IsHadamard Y) : IsHadamard (Y.submatrix r c) := by
  refine And.intro (hY.1.perm r c) ?_
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hY.2]
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_one_equiv]

theorem rowDot_perm (X : Mat n) (i j : Fin n) :
    rowDot (X.submatrix r c) i j = rowDot X (r i) (r j) :=
  Equiv.sum_comp c (fun a => X (r i) a * X (r j) a)

theorem offDiag_perm (f : Fin n -> Fin n -> Int) :
    offDiag (fun i j => f (r i) (r j)) = offDiag f := by
  rw [offDiag_eq, offDiag_eq]
  simp_rw [fun i => Equiv.sum_comp r (f (r i))]
  rw [Equiv.sum_comp r (fun i => univ.sum (f i)), Equiv.sum_comp r (fun i => f i i)]

theorem E_perm (X : Mat n) : E (X.submatrix r c) = E X := by
  unfold E
  simp_rw [rowDot_perm]
  exact offDiag_perm r (fun i j => rowDot X i j ^ 2)

theorem gramError_perm (hX : IsSign X) : gramError (X.submatrix r c) = gramError X := by
  rw [<- E_eq_gramError (hX.perm r c), <- E_eq_gramError hX, E_perm]

theorem k_perm (X Y : Mat n) (i : Fin n) :
    k (X.submatrix r c) (Y.submatrix r c) i = k X Y (r i) := by
  unfold k changed
  rw [<- sum_boole, <- sum_boole]
  exact Equiv.sum_comp c (fun a => if Ne (X (r i) a) (Y (r i) a) then (1 : Int) else 0)

theorem d_perm (X Y : Mat n) :
    d (X.submatrix r c) (Y.submatrix r c) = d X Y := by
  unfold d
  exact (sum_congr rfl fun i _ => k_perm r c X Y i).trans (Equiv.sum_comp r (k X Y))

private theorem distance_perm {a : Int} (ha : Membership.mem (distances X) a) :
    Membership.mem (distances (X.submatrix r c)) a := by
  cases ha with
  | intro Y hy =>
    refine Exists.intro (Y.submatrix r c) (And.intro (hy.1.perm r c) ?_)
    exact (d_perm r c X Y).trans hy.2

/-- Apply the same two permutations to a comparison matrix. The inverse
permutations give the reverse inclusion, including at orders with no witness. -/
theorem distances_perm (X : Mat n) : distances (X.submatrix r c) = distances X := by
  ext a
  apply Iff.intro
  case mp =>
    intro h
    simpa [Matrix.submatrix_submatrix] using distance_perm r.symm c.symm h
  exact distance_perm r c

theorem minDist_perm (X : Mat n) : minDist (X.submatrix r c) = minDist X := by
  rw [minDist, distances_perm, minDist]

end Permutations

/-- If the order admits a Hadamard matrix, the infimum is attained and is
a lower bound for every distance to such a matrix. -/
theorem minDist_spec (X : Mat n) (hex : Exists (fun Y : Mat n => IsHadamard Y)) :
    IsLeast (distances X) (minDist X) := by
  have hne : (distances X).Nonempty := by
    cases hex with
    | intro Y hY => exact Exists.intro (d X Y) (Exists.intro Y (And.intro hY rfl))
  have hb : BddBelow (distances X) := by
    refine Exists.intro 0 ?_
    intro a ha
    cases ha with
    | intro Z hZ =>
      rw [<- hZ.2]
      exact d_nonneg X Z
  exact And.intro (Int.csInf_mem hne hb) (fun _ ha => csInf_le hb ha)

private theorem E_eq_trace_sub (hX : IsSign X) :
    E X = ((X * X.transpose) * (X * X.transpose)).trace -
      univ.sum (fun _ : Fin n => (n : Int) ^ 2) := by
  rw [E, offDiag_eq]
  simp_rw [hX.rowDot_self]
  congr 1
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [<- rowDot_eq_mul, <- rowDot_eq_mul, rowDot_comm X j i, pow_two]

theorem E_transpose (hX : IsSign X) : E X.transpose = E X := by
  rw [E_eq_trace_sub hX.transpose, E_eq_trace_sub hX, Matrix.transpose_transpose,
    <- Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem gramError_transpose (hX : IsSign X) : gramError X.transpose = gramError X := by
  rw [<- E_eq_gramError hX.transpose, <- E_eq_gramError hX, E_transpose hX]

end NearMiss
