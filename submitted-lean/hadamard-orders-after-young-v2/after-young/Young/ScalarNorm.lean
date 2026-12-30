import Young.Walsh
import Young.Scalar

open Matrix Finset
namespace Young.Scalar

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def splitCube (n : ℕ) : Cube (n+1) ≃ Cube n ⊕ Cube n where
  toFun v := if v 0 = 0 then .inl (fun i => v i.succ) else .inr (fun i => v i.succ)
  invFun := Sum.elim (fun v => Fin.cons (α := fun _ => ZMod 2) 0 v)
    (fun v => Fin.cons (α := fun _ => ZMod 2) 1 v)
  left_inv := by
    intro v
    have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases (v 0) with h|h <;> funext i <;> cases i using Fin.cases <;> simp [h]
  right_inv := by rintro (v|v) <;> simp

variable {R : Type} [CommRing R] [StarRing R]

def iterate : (n : ℕ) → (Fin (n+1) → R) → Matrix (Cube n) (Cube n) R
  | 0, f => (f 0) • 1
  | n+1, f =>
    let M := double (iterate n (fun i => f i.succ)) (f 0)
    M.submatrix (splitCube n) (splitCube n)

theorem iterate_gram (n : ℕ) (f : Fin (n+1) → R) :
    iterate n f * (iterate n f)ᴴ = (∑ i, f i * star (f i)) • 1 ∧
    (iterate n f)ᴴ * iterate n f = (∑ i, f i * star (f i)) • 1 := by
  induction n with
  | zero => simp [iterate, smul_smul, mul_comm]
  | succ n ih =>
    obtain ⟨l,r⟩ := ih (fun i => f i.succ)
    obtain ⟨left,right⟩ := double_gram _ (f 0) _ l r
    rw [iterate, Fin.sum_univ_succ, add_comm (f 0 * star (f 0))]
    simp only [conjTranspose_submatrix, submatrix_mul_equiv, left, right, and_self]
    ext i j
    simp [Matrix.one_apply]

theorem concat_gram {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {n : ℕ} (e : Fin (n+1) ≃ I × J)
    (W : J → J → R) (z : J → R) (x : I → J → R) (length : J → ℕ)
    (hW : ∀ j k, ∑ a, W a j * star (W a k) = if j = k then (Fintype.card J : R) else 0)
    (hz : ∀ j, z j * star (z j) = 1)
    (hx : ∀ j, ∑ i, x i j * star (x i j) = (Fintype.card I : R) * (length j : R)) :
    let M := iterate n (fun t => concat W z x (e t).1 (e t).2)
    let c := (((n+1) * ∑ j, length j : ℕ) : R)
    M * Mᴴ = c • 1 ∧ Mᴴ * M = c • 1 := by
  let f (p : I × J) := concat W z x p.1 p.2
  have h := iterate_gram n (fun i => f (e i))
  have norm : (∑ i, f (e i) * star (f (e i))) = (((n+1) * ∑ j, length j : ℕ) : R) := by
    rw [e.sum_comp (fun p => f p * star (f p)),Fintype.sum_prod_type]
    have card := Fintype.card_congr e
    rw [Fintype.card_fin,Fintype.card_prod,mul_comm] at card
    rw [card]
    exact concat_norm_length W z x length hW hz hx
  rw [norm] at h
  exact h

end Young.Scalar
