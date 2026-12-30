import Young.Widths
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace Young

theorem H.mul {a b : ℕ} (ha : H a) (hb : H b) : H (a*b) := by
  obtain ⟨_, A⟩ := ha
  obtain ⟨_, B⟩ := hb
  exact ⟨_, (A.kronecker B).reindex finProdFinEquiv finProdFinEquiv⟩

theorem H.one : H 1 := by
  refine ⟨1, ?_, ?_, ?_⟩
  · intro i j
    rw [Subsingleton.elim i j]
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) j j ∈ unitary ℝ
    simp
  · simp
  · simp

theorem H.two : H 2 := by
  have r : R 2 1 := by
    refine ⟨⟨fun _ _ => 0, fun i k => if i = 0 ∨ k = 0 then 1 else -1, ?_, ?_⟩⟩
    · intro i k
      split <;> constructor <;> simp
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two]
  exact r.fill H.one

theorem sylvester (j : ℕ) : H (2^j) := by
  induction j with
  | zero => exact H.one
  | succ j ih => rw [pow_succ]; exact ih.mul H.two

theorem largePower {m k j : ℕ} (h : R (2*m) (2^k)) (le : k+1 ≤ j) :
    H (2^j*m) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, pow_succ, show 2^k * 2 * 2^l * m = 2*m*2^k*2^l by ring]
  exact (h.fill (sylvester k)).mul (sylvester l)

/-- Row data of two-color coefficients after reducing the Gram identity
modulo z^N - 1. Only the row conditions are needed for the cyclic shift. -/
structure Cyclic (N b : ℕ) [NeZero N] where
  pos : Fin (2*b) → Fin N → Fin 2 → Fin b
  sign : Fin (2*b) → Fin N → Fin 2 → ℝ
  unit : ∀ i a c, sign i a c ∈ unitary ℝ
  corr : ∀ i j (s : Fin N), (s ≠ 0 ∨ i ≠ j) →
    ∑ a, ∑ c, (if pos i a c = pos j (a+s) c then
      sign i a c * sign j (a+s) c else 0) = 0

theorem Cyclic.width {N b : ℕ} [NeZero N] (A : Cyclic N b) : R (2*N) b := by
  let e : Fin (2*N) ≃ Fin N × Fin 2 :=
    (finCongr (Nat.mul_comm _ _)).trans finProdFinEquiv.symm
  refine Rows.toR (ι := Fin N × Fin (2*b))
    ⟨fun i k => A.pos i.2 ((e k).1 + i.1) (e k).2,
     fun i k => A.sign i.2 ((e k).1 + i.1) (e k).2,
     fun i k => A.unit _ _ _, ?_⟩ (Fintype.equivOfCardEq (by simp; ring))
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  dsimp only
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have hn : v-u ≠ 0 ∨ i ≠ j := by
    by_contra! he
    exact h (Prod.ext (sub_eq_zero.mp he.1).symm he.2)
  rw [← Equiv.sum_comp (Equiv.addRight (-u))]
  have eq (a : Fin N) : a + -u + v = a + (v-u) := by abel
  simpa only [Equiv.coe_addRight, neg_add_cancel_right, eq] using A.corr i j (v-u) hn

open Finset

attribute [local instance] Fin.instCommRing
def lag {N : ℕ} (a : Fin N × Fin N) : ℤ := (a.2.val : ℤ) - a.1.val

/-- Group the cyclic correlation by the integer exponents before reduction. -/
theorem fold_lags {N : ℕ} [NeZero N] (f : Fin N × Fin N → ℝ) (s : Fin N)
    (h : ∀ z : ℤ, z • (1 : Fin N) = s → ∑ a : Fin N × Fin N with lag a = z, f a = 0) :
    ∑ a : Fin N, f (a, a+s) = 0 := by
  let U := univ.filter fun a : Fin N × Fin N => a.2 = a.1 + s
  have eq (a : Fin N × Fin N) : lag a • (1 : Fin N) = s ↔ a.2 = a.1 + s := by
    simp [lag, sub_smul, sub_eq_iff_eq_add']
  have incl : ∀ a ∈ U, lag a ∈ U.image lag := fun a ha => mem_image_of_mem _ ha
  have hu : ∑ a ∈ U, f a = 0 := by
    rw [← sum_fiberwise_of_maps_to incl]
    apply sum_eq_zero
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have hs := (eq v).mpr (mem_filter.mp hv).2
    have same : U.filter (fun a => lag a = lag v) = univ.filter (fun a => lag a = lag v) := by
      ext a
      simp only [U, mem_filter, mem_univ, true_and]
      exact and_iff_right_of_imp (fun he => (eq a).mp (he.symm ▸ hs))
    rw [same]
    exact h _ hs
  simpa [U, sum_filter, Fintype.sum_prod_type] using hu

/-- Off-diagonal coefficient equations of P(z)P(z^-1)^T = 2N I.
The unit condition gives the constant diagonal. -/
structure PacketRows (N b : ℕ) where
  pos : Fin (2*b) → Fin N → Fin 2 → Fin b
  sign : Fin (2*b) → Fin N → Fin 2 → ℝ
  unit : ∀ i a c, sign i a c ∈ unitary ℝ
  gram : ∀ i j (z : ℤ), (z ≠ 0 ∨ i ≠ j) →
    ∑ a : Fin N × Fin N with lag a = z, ∑ c,
      (if pos i a.1 c = pos j a.2 c then sign i a.1 c * sign j a.2 c else 0) = 0

theorem PacketRows.width {N b : ℕ} [NeZero N] (A : PacketRows N b) : R (2*N) b := by
  refine Cyclic.width ⟨A.pos, A.sign, A.unit, ?_⟩
  intro i j s hs
  apply fold_lags (fun a => ∑ c, if A.pos i a.1 c = A.pos j a.2 c then
    A.sign i a.1 c * A.sign j a.2 c else 0) s
  intro z hz
  apply A.gram
  exact hs.imp (fun h he => h (by rw [← hz, he, zero_smul])) id

end Young
