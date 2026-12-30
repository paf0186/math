import Young.Mix
import Young.Paley

open Matrix
namespace Young
namespace Aux
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Label (A : Type) := (A ⊕ A) ⊕ Bool
abbrev Index (A : Type) := ((A ⊕ Bool) ⊕ (A ⊕ Bool)) ⊕ (A ⊕ A)

def arrange (flip : Bool) : Label A × Bool ≃ Index A where
  toFun
    | (.inl (.inl i), false) => .inl (.inl (.inl i))
    | (.inl (.inr i), false) => .inl (.inr (.inl i))
    | (.inl x, true) => .inr (if flip then x.swap else x)
    | (.inr a, false) => .inl (.inl (.inr a))
    | (.inr a, true) => .inl (.inr (.inr (a ^^ flip)))
  invFun
    | .inl (.inl (.inl i)) => (.inl (.inl i), false)
    | .inl (.inr (.inl i)) => (.inl (.inr i), false)
    | .inr x => (.inl (if flip then x.swap else x), true)
    | .inl (.inl (.inr a)) => (.inr a, false)
    | .inl (.inr (.inr a)) => (.inr (a ^^ flip), true)
  left_inv := by cases flip <;> rintro ⟨((i|i)|a),(_|_)⟩ <;> simp
  right_inv := by cases flip <;> rintro (((i|a)|(i|a))|x) <;> simp

noncomputable def direct {α β : Type} (P : Matrix α α ℝ) (K : Matrix β β ℝ) :=
  fromBlocks P 0 0 K

theorem directGram {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {P : Matrix α α ℝ} {K : Matrix β β ℝ} {v : ℝ}
    (hp : P * Pᵀ = v • 1) (hk : K * Kᵀ = v • 1) :
    direct P K * (direct P K)ᵀ = v • 1 := by
  rw [direct, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
  simp [hp, hk]

theorem balanced {p : ℕ} (C : Conference (A ⊕ Bool) p) (J : Matrix A A ℝ)
    (hj : J.IsHadamard) :
    Balanced (direct (direct C.mat C.mat) (block J 1)) (arrange true) (arrange false) := by
  have sign (i j : A ⊕ Bool) (h : i ≠ j) := C.sign i j h
  have js := hj.apply_mem
  rintro ((i|i)|a) ((j|j)|b) r s
  all_goals simp only [arrange, Sum.swap, if_true, if_false, Bool.false_eq_true, Equiv.coe_fn_mk, direct, block, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Bool.xor_false, Bool.xor_true]
  all_goals try by_cases he : i = j
  all_goals try subst j
  all_goals try cases a
  all_goals try cases b
  all_goals simp [mix, C.diag]
  all_goals try split_ifs
  all_goals try simp only [neg_neg]
  all_goals try simp [he]
  all_goals try apply (show ∀ x : ℝ, x ∈ unitary ℝ → -x ∈ unitary ℝ from fun x h => by constructor <;> simpa using h.1)
  all_goals try exact js _ _
  all_goals try apply sign
  all_goals try simp
  all_goals try assumption

end Aux

open Aux in
theorem auxiliaryPrime {p : ℕ} (hp : p.Prime) (ho : Odd p) (hh : H (p-1)) : H (4*p) := by
  obtain ⟨J,hj⟩ := hh
  have h2 := hp.two_le
  obtain ⟨C⟩ := primeConference hp ho (Fin (p-1) ⊕ Bool) (by simp; omega)
  have cg : C.mat * C.matᵀ = (p:ℝ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.mul_apply, C.gram, h]
  have jg : J * Jᵀ = ((p-1 : ℕ) : ℝ) • 1 := by
    simpa using hj.mul_conjTranspose
  have wg : block J 1 * (block J 1)ᵀ = (p:ℝ) • 1 := by
    have he : (↑(p-1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast (show p-1+1=p by omega)
    rw [← he]
    exact blockGram (by exact_mod_cast (show p-1 ≠ 0 by omega)) one_ne_zero jg
      (by simp) (by simp)
  exact mixOrder hp.pos _ _ _ (by simp [Label]; omega)
    (directGram (directGram cg cg) wg) (balanced C J hj)

theorem eightPrime {p : ℕ} (hp : p.Prime) (ho : Odd p) (hh : H (p-1)) : H (8*p) := by
  rw [show 8*p = 2*(4*p) by ring]
  exact H.two.mul (auxiliaryPrime hp ho hh)
end Young
