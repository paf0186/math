import RowProducts

open scoped BigOperators
open Finset

namespace RowProducts

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def supportOf (f : I → ℚ) : Finset I := univ.filter fun k => f k ≠ 0

theorem coeff_tensor (A : Matrix I I ℚ) (B : Matrix J J ℚ) (i a b k : I × J) :
    coeff (fun x y => A x.1 y.1 * B x.2 y.2) i a b k =
      coeff A i.1 a.1 b.1 k.1 * coeff B i.2 a.2 b.2 k.2 := by
  unfold coeff
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ j l, A i.1 j * B i.2 l * (A a.1 j * B a.2 l) *
      (A b.1 j * B b.2 l) * (A k.1 j * B k.2 l) =
      (A i.1 j * A a.1 j * A b.1 j * A k.1 j) *
        (B i.2 l * B a.2 l * B b.2 l * B k.2 l) from fun j l => by ring,
    ← mul_sum, ← sum_mul]
  simp only [order, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]

theorem coeff_of_triple_row {H : Matrix I I ℚ} (h : ButsonTowers.IsHadamard H)
    (i a b l : I) (hr : ∀ j, H i j * H a j * H b j = H l j) (k : I) :
    coeff H i a b k = if l = k then 1 else 0 := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  simp only [coeff, hr, row_dot h]
  split_ifs <;> simp [hn]

private def form (a b c d : I → ℚ) : ℚ :=
  (∑ j, a j * b j * c j * d j) / order I

private theorem form_sum_first {K : Type*} (S : Finset K) (f : K → I → ℚ)
    (q : K → ℚ) (b c d : I → ℚ) :
    form (fun j => ∑ k ∈ S, q k * f k j) b c d = ∑ k ∈ S, q k * form (f k) b c d := by
  unfold form
  simp_rw [sum_mul, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

private theorem form_swap₁ (a b c d : I → ℚ) : form a b c d = form b a c d := by
  simp [form, mul_comm (a _) (b _)]

private theorem form_swap₂ (a b c d : I → ℚ) : form a b c d = form a c b d := by
  simp only [form]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

private theorem form_swap₃ (a b c d : I → ℚ) : form a b c d = form a b d c := by
  simp only [form]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem coeff_mixed (M H : Matrix I I ℚ) (i a b k : I) :
    coeff (M * H) i a b k = ∑ x, ∑ y, ∑ z, ∑ v,
      M i x * (M a y * (M b z * (M k v * coeff H x y z v))) := by
  change form (fun j => ∑ x, M i x * H x j) (fun j => ∑ y, M a y * H y j)
    (fun j => ∑ z, M b z * H z j) (fun j => ∑ v, M k v * H v j) = _
  simp only [← mul_sum]
  rw [form_sum_first (f := H) (q := M i) univ]
  apply sum_congr rfl
  intro x _
  rw [form_swap₁, form_sum_first (f := H) (q := M a) univ]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [form_swap₂, form_swap₁, form_sum_first (f := H) (q := M b) univ]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [form_swap₃, form_swap₂, form_swap₁, form_sum_first (f := H) (q := M k) univ]
  congr 1
  apply sum_congr rfl
  intro v _
  have hperm : form (H v) (H z) (H y) (H x) = form (H x) (H y) (H z) (H v) := by
    unfold form
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  rw [hperm]
  rfl

theorem mixed_support_bound (M H : Matrix I I ℚ) (h s : ℕ)
    (hrow : ∀ i, (supportOf (M i)).card ≤ h)
    (hcol : ∀ i, (supportOf fun j => M j i).card ≤ h)
    (hs : ∀ i a b, (supportOf (coeff H i a b)).card ≤ s) (i a b : I) :
    (supportOf (coeff (M * H) i a b)).card ≤ h^4 * s := by
  let V (x y z : I) := (supportOf (coeff H x y z)).biUnion
    (fun v => supportOf fun k => M k v)
  let Z (x y : I) := (supportOf (M b)).biUnion (fun z => V x y z)
  let Y (x : I) := (supportOf (M a)).biUnion (fun y => Z x y)
  let X := (supportOf (M i)).biUnion Y
  have hsub : supportOf (coeff (M * H) i a b) ⊆ X := by
    intro k hk
    by_contra hn
    apply (mem_filter.mp hk).2
    rw [coeff_mixed]
    simp only [← mul_sum]
    apply sum_eq_zero
    intro x _
    by_cases hx : M i x = 0
    · simp [hx]
    apply mul_eq_zero.mpr
    right
    apply sum_eq_zero
    intro y _
    by_cases hy : M a y = 0
    · simp [hy]
    apply mul_eq_zero.mpr
    right
    apply sum_eq_zero
    intro z _
    by_cases hz : M b z = 0
    · simp [hz]
    apply mul_eq_zero.mpr
    right
    apply sum_eq_zero
    intro v _
    by_cases hv : coeff H x y z v = 0
    · simp [hv]
    have hm : M k v = 0 := by
      by_contra hmv
      apply hn
      simp only [X, Y, Z, V, supportOf, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨x,hx,y,hy,z,hz,v,hv,hmv⟩
    simp [hm]
  have hV (x y z : I) : (V x y z).card ≤ s * h := by
    exact (card_biUnion_le_card_mul _ _ _ (fun v _ => hcol v)).trans
      (Nat.mul_le_mul_right _ (hs x y z))
  have hZ (x y : I) : (Z x y).card ≤ h * (s * h) := by
    exact (card_biUnion_le_card_mul _ _ _ (fun z _ => hV x y z)).trans
      (Nat.mul_le_mul_right _ (hrow b))
  have hY (x : I) : (Y x).card ≤ h * (h * (s * h)) := by
    exact (card_biUnion_le_card_mul _ _ _ (fun y _ => hZ x y)).trans
      (Nat.mul_le_mul_right _ (hrow a))
  calc
    _ ≤ X.card := card_le_card hsub
    _ ≤ h * (h * (h * (s * h))) :=
      (card_biUnion_le_card_mul _ _ _ (fun x _ => hY x)).trans
        (Nat.mul_le_mul_right _ (hrow i))
    _ = _ := by ring

theorem reflect_closed_column (u v : Fin 4 → ℚ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ i, v i = 1 ∨ v i = -1)
    (hprod : ∏ i, u i = ∏ i, v i) (i : Fin 4) :
    v i - u i * (∑ j, u j * v j) / 2 =
      if (∀ j, u j = v j) ∨ (∀ j, u j = -v j) then -v i else v i := by
  have f (j : Fin 4) : u j * v j = 1 ∨ u j * v j = -1 := by
    rcases hu j with h | h <;> rcases hv j with h' | h' <;> simp [h,h']
  let t (j : Fin 4) := u j * v j
  have hp : ∏ j, t j = 1 := by
    change (∏ j, u j * v j) = 1
    rw [prod_mul_distrib, hprod, ← prod_mul_distrib]
    apply prod_eq_one
    intro j _
    rcases hv j with h | h <;> norm_num [h]
  have he (j : Fin 4) : (u j = v j ↔ t j = 1) ∧ (u j = -v j ↔ t j = -1) := by
    rcases hu j with h | h <;> rcases hv j with h' | h' <;> norm_num [t,h,h']
  simp_rw [(he _).1, (he _).2]
  change v i - u i * (∑ j, t j) / 2 = _
  have hvi : v i - u i * (∑ j, t j) / 2 = v i * (1 - t i * (∑ j, t j) / 2) := by
    have hs : v i * v i = 1 := by rcases hv i with h | h <;> norm_num [h]
    dsimp [t]
    linear_combination (u i * (∑ j, u j * v j) / 2) * hs
  rw [hvi]
  have hforall (P : Fin 4 → Prop) :
      (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    refine ⟨fun hh => ⟨hh 0, hh 1, hh 2, hh 3⟩, ?_⟩
    intro ⟨h0,h1,h2,h3⟩ j
    fin_cases j <;> assumption
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, hforall] at hp ⊢
  rcases f 0 with h0 | h0 <;> rcases f 1 with h1 | h1 <;>
    rcases f 2 with h2 | h2 <;> rcases f 3 with h3 | h3 <;>
    change t 0 = _ at h0 <;> change t 1 = _ at h1 <;>
    change t 2 = _ at h2 <;> change t 3 = _ at h3 <;>
    norm_num [h0,h1,h2,h3] at hp
  all_goals
    fin_cases i <;> norm_num [h0,h1,h2,h3]

end RowProducts
