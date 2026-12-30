import Young.Blocks
import Young.Dyadic
open Matrix Finset
namespace Young
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
noncomputable def mix (r : Bool) (a b : ℝ) := if r then a-b else a+b

def Balanced (W : Matrix ι ι ℝ) (r c : L × Bool ≃ ι) : Prop :=
  ∀ i j a b, mix b (mix a (W (r (i,false)) (c (j,false))) (W (r (i,true)) (c (j,false))))
    (mix a (W (r (i,false)) (c (j,true))) (W (r (i,true)) (c (j,true)))) ∈ unitary ℝ

theorem mixOrder {p : ℕ} (hp : 0 < p) (W : Matrix ι ι ℝ) (r c : L × Bool ≃ ι)
    (card : Fintype.card (L × Bool) = 4*p) (gram : W * Wᵀ = (p:ℝ) • 1)
    (bal : Balanced W r c) : H (4*p) := by
  let V (i : L × Bool) (k : ι) := mix i.2 (W (r (i.1,false)) k) (W (r (i.1,true)) k)
  let M : Matrix (L × Bool) (L × Bool) ℝ :=
    Matrix.of fun i j => mix j.2 (V i (c (j.1,false))) (V i (c (j.1,true)))
  have dot (x y : L × Bool) : ∑ k, W (r x) k * W (r y) k =
      if x = y then (p:ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrArg (fun A : Matrix ι ι ℝ => A (r x) (r y)) gram
  have vg (i j : L × Bool) : ∑ k, V i k * V j k = if i = j then 2*(p:ℝ) else 0 := by
    obtain ⟨i,a⟩ := i
    obtain ⟨j,b⟩ := j
    cases a <;> cases b <;> by_cases h : i = j <;>
      simp only [V, mix, Bool.false_eq_true, if_true, if_false, add_mul, mul_add, sub_mul,
        mul_sub, sum_add_distrib, sum_sub_distrib, dot] <;> simp [h] <;> ring
  have had : M.IsHadamard := by
    refine IsHadamard.of_mul_conjTranspose (fun i j => bal i.1 j.1 i.2 j.2) ?_ ?_
    · ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial]
      trans 2 * ∑ k, V i k * V j k
      · rw [← c.sum_comp (fun k => V i k * V j k)]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
        apply sum_congr rfl
        intro k _
        simp only [M, of_apply, mix, Bool.false_eq_true, if_true, if_false]
        ring
      · rw [vg, card]
        by_cases he : i = j <;> simp [he]; ring
    · apply IsRegular.of_ne_zero
      rw [card]
      exact_mod_cast (Nat.mul_pos (by decide : 0 < 4) hp).ne'
  let e := Fintype.equivFinOfCardEq card
  exact ⟨_, had.reindex e e⟩

end Young
