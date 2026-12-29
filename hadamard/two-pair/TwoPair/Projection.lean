module

public import TwoPair.Sparse

/-!
# Perfect autocorrelation from one-dimensional projections

Summing along the fibres of an additive map commutes with correlation.
If every distinct pair of sites has the same image under exactly one map
in a family, the projections determine the original function.
-/

@[expose] public section

namespace TwoPair.Directions

open Finset

variable {G F I : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [DecidableEq F]

def project (L : G →+ F) (f : G → ℤ) (z : F) : ℤ :=
  ∑ x, if L x = z then f x else 0

theorem project_sub (L : G →+ F) (f g : G → ℤ) (z : F) :
    project L (f-g) z = project L f z - project L g z := by
  simp only [project, ← sum_sub_distrib, Pi.sub_apply]
  apply Fintype.sum_congr
  intro x
  split <;> simp

theorem project_test [Fintype F] (L : G →+ F) (f : G → ℤ) (t : F → ℤ) :
    (∑ z, project L f z * t z) = ∑ x, f x * t (L x) := by
  simp only [project, sum_mul]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem project_corr [Fintype F] (L : G →+ F) (f g : G → ℤ) (z : F) :
    corr (project L f) (project L g) z = project L (corr f g) z := by
  rw [corr, project_test L f (fun x => project L g (x+z))]
  have e (d : G) : (if L d = z then corr f g d else 0) =
      ∑ x, if L d = z then f x * g (x+d) else 0 := by
    by_cases hd : L d = z <;> simp [hd,corr]
  simp only [project,mul_sum,e]
  -- Reindex the second endpoint by its displacement from the first.
  conv_rhs => rw [sum_comm]
  apply Fintype.sum_congr
  intro x
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ ?_
  intro d
  simp [map_add,mul_ite]

variable [Fintype I]

/-- For fixed x, every other point shares exactly one fibre with x. -/
theorem reconstruct [DecidableEq G] (L : I → G →+ F)
    (hu : ∀ x : G, x ≠ 0 → ∃! i, L i x = 0) (f : G → ℤ) (x : G) :
    (∑ i, project (L i) f (L i x)) =
      ∑ y, f y + ((Fintype.card I : ℤ)-1)*f x := by
  simp only [project]
  rw [sum_comm]
  have e (y : G) : (∑ i, if L i y = L i x then f y else 0) =
      f y + (if y=x then ((Fintype.card I : ℤ)-1)*f x else 0) := by
    by_cases hy : y=x
    · simp [hy]
      ring
    obtain ⟨i,hi,uniq⟩ := hu (y-x) (sub_ne_zero.mpr hy)
    simp only [map_sub, sub_eq_zero] at hi uniq
    rw [ite_eq_right hy, add_zero, sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
    intro j _ hj
    exact ite_eq_right (fun h => hj (uniq j h))
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem determined [Fintype F] (L : I → G →+ F)
    (hu : ∀ x : G, x ≠ 0 → ∃! i, L i x = 0) (hi : 1 < Fintype.card I)
    (f : G → ℤ) (hz : ∀ i z, project (L i) f z = 0) : f = 0 := by
  classical
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have eq := project_test (L (Classical.arbitrary I)) f (fun _ => 1)
  simp only [hz,sum_const_zero,mul_one] at eq
  funext x
  have hx := reconstruct L hu f x
  simp only [hz, sum_const_zero,← eq,zero_add] at hx
  have hne : (Fintype.card I : ℤ) - 1 ≠ 0 := by omega
  exact (mul_eq_zero.mp hx.symm).resolve_left hne

theorem perfect [Fintype F] [DecidableEq G] (L : I → G →+ F)
    (hu : ∀ x : G, x ≠ 0 → ∃! i, L i x = 0) (hi : 1 < Fintype.card I)
    (f : G → ℤ) (h : ∀ i z, corr (project (L i) f) (project (L i) f) z =
      if z=0 then (Fintype.card G : ℤ) else 0) (x : G) :
    corr f f x = Sparse.energy x := by
  have e := determined L hu hi (corr f f - Sparse.energy) (by
    intro i z
    rw [project_sub, ← project_corr, h]
    have eq : project (L i) Sparse.energy z =
        if z=0 then (Fintype.card G : ℤ) else 0 := by
      rw [project, sum_eq_single_of_mem 0 (mem_univ _)]
      · simp [Sparse.energy,eq_comm]
      · intro y _ hy
        simp [Sparse.energy,hy]
    rw [eq,sub_self])
  exact congrFun (sub_eq_zero.mp e) x

end TwoPair.Directions
