module

public import TwoPair.Projection
public import TwoPair.Quadratic

/-!
# Directions in the plane over a finite field

A finite slope s represents the vector (1,s). The extra direction is
(0,1). A line carries a constant term plus a quadratic character term.
-/

@[expose] public section

namespace TwoPair.Directions

open Finset

abbrev Line (F : Type) := Option F

variable {F : Type} [Field F]

def ray : Line F → F → F × F
  | none, x => (0,x)
  | some s, x => (x,s*x)

def linear : Line F → (F × F →+ F)
  | none => AddMonoidHom.fst F F
  | some s => ⟨⟨fun p => p.2-s*p.1,by simp⟩, by intros; simp [mul_add]; ring⟩

def coeff (i j : Line F) : F := linear i (ray j 1)

theorem coeff_some (i j : F) : coeff (some i) (some j) = j-i := by
  change j*1-i*1 = _
  ring

theorem coeff_none (i : F) :
    coeff none (some i) = 1 ∧ coeff (some i) none = 1 := by
  refine ⟨rfl,?_⟩
  change 1-i*0=1
  ring

theorem coeff_zero (i j : Line F) : coeff i j = 0 ↔ i = j := by
  cases i <;> cases j
  · exact iff_of_true rfl rfl
  · rw [(coeff_none _).1]; simp
  · rw [(coeff_none _).2]; simp
  · rw [coeff_some,sub_eq_zero]; simp [eq_comm]

theorem linear_ray (i j : Line F) (x : F) : linear i (ray j x) = coeff i j*x := by
  cases i with
  | none => cases j <;> simp [coeff,linear,ray]
  | some i =>
    cases j with
    | none => change x-i*0 = _; rw [(coeff_none _).2]; ring
    | some j => change j*x-i*x = _; rw [coeff_some]; ring

theorem ray_inj (j : Line F) : Function.Injective (ray j) := by
  cases j <;> intro a b e <;> simp [ray] at e <;> tauto

theorem ray_zero (j : Line F) : ray j 0 = 0 := by cases j <;> simp [ray]

theorem ray_ne (j : Line F) {a : F} (ha : a ≠ 0) : ray j a ≠ 0 := by
  rw [← ray_zero j]
  exact fun h => ha (ray_inj j h)

theorem ray_neg (j : Line F) (a : F) : ray j (-a) = -ray j a := by
  cases j <;> simp [ray]

theorem represent (v : F × F) : ∃ j a, v = ray j a := by
  obtain ⟨x,y⟩ := v
  by_cases hx : x=0
  · exact ⟨none,y,by rw [hx]; rfl⟩
  exact ⟨some (y/x),x,by simp [ray,hx]⟩

theorem unique_direction (v : F × F) (hv : v ≠ 0) : ∃! i, linear i v = 0 := by
  obtain ⟨j,a,rfl⟩ := represent v
  have ha : a ≠ 0 := fun e => hv (e ▸ ray_zero j)
  refine ⟨j,by dsimp only; rw [linear_ray,(coeff_zero _ _).mpr rfl,zero_mul],?_⟩
  intro i he
  rw [linear_ray,mul_eq_zero,coeff_zero] at he
  exact he.resolve_right ha

variable [Fintype F] [DecidableEq F]

/-- The value on a line away from the origin, extended by zero. -/
def along (d w : ℤ) (x : F) : ℤ := if x = 0 then 0 else d + w * quadraticChar F x

def plane (d w : Line F → ℤ) (v : F × F) : ℤ :=
  spike v + ∑ j, ∑ a, if ray j a = v then along (d j) (w j) a else 0

theorem plane_zero (d w : Line F → ℤ) : plane d w 0 = 1 := by
  have he (j : Line F) (a : F) : (if ray j a = 0 then along (d j) (w j) a else 0) = 0 := by
    by_cases ha : a = 0
    · simp [ha,along]
    rw [ite_eq_right (ray_ne j ha)]
  simp only [plane,he,sum_const_zero,add_zero,spike,ite_true]

theorem plane_ray (d w : Line F → ℤ) (j : Line F) {a : F} (ha : a ≠ 0) :
    plane d w (ray j a) = d j + w j * quadraticChar F a := by
  rw [plane,spike,ite_eq_right (ray_ne j ha),zero_add,
    sum_eq_single_of_mem j (mem_univ _)]
  · simp only [(ray_inj j).eq_iff,sum_ite_eq',mem_univ,ite_true,along,ite_eq_right ha]
  intro i _ hij
  apply sum_eq_zero
  intro b _
  apply ite_eq_right
  intro h
  have he := congrArg (linear i) h
  rw [linear_ray,linear_ray,(coeff_zero _ _).mpr rfl,zero_mul] at he
  exact hij ((coeff_zero _ _).mp ((mul_eq_zero.mp he.symm).resolve_right ha))

theorem plane_sym (h : quadraticChar F (-1) = 1) (d w : Line F → ℤ) (v : F × F) :
    plane d w (-v) = plane d w v := by
  obtain ⟨j,a,rfl⟩ := represent v
  by_cases ha : a=0
  · simp [ha,ray_zero]
  rw [← ray_neg,plane_ray _ _ _ (neg_ne_zero.mpr ha),plane_ray _ _ _ ha,
    ← neg_one_mul a, map_mul, h, one_mul]

theorem project_plane (d w : Line F → ℤ) (i : Line F) (z : F) :
    project (linear i) (plane d w) z = spike z +
      ∑ j, ∑ a, if coeff i j*a=z then along (d j) (w j) a else 0 := by
  simp only [project,plane,ite_add_zero, sum_add_distrib]
  congr 1
  · rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [spike,eq_comm]
    intro x _ hx
    simp [spike,hx]
  have e (x : F × F) : (if linear i x = z then
      ∑ j, ∑ a, if ray j a = x then along (d j) (w j) a else 0 else 0) =
      ∑ j, ∑ a, if ray j a=x then (if linear i x=z then along (d j) (w j) a else 0) else 0 := by
    by_cases h : linear i x=z <;> simp [h]
  simp only [e]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro j
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,linear_ray]

end TwoPair.Directions
