/- Source: claude-review-four, Young/Review/ModelLocal.lean. -/
import Mathlib

/-!
# Local densities of four-density.tex Section 5 ("Two local exclusions")

`rho l` is the fraction of triples `(L,q,p)` modulo `l` with `p q (L-1) ≠ 0`
for which `2v-1 = p-(q-1)L` or `2u-1 = (q+1)L-p-2` vanishes. We prove
`rho 3 = 5/8`, `rho l <= 2/(l-1)`, and that the product of
`(1 - rho l)(1 - 1/l)^{-2}` over odd primes is bounded below, which is
what the model lower bound needs (no Mertens estimate is required).
-/

open Finset
namespace Young.Review.Local

/-- The excluded triples modulo `l`, in the order `(L, q, p)`. -/
def bad (l : ℕ) [NeZero l] : Finset (ZMod l × ZMod l × ZMod l) :=
  univ.filter fun t => t.2.2 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 - 1 ≠ 0 ∧
    (t.2.2 - (t.2.1 - 1) * t.1 = 0 ∨ (t.2.1 + 1) * t.1 - t.2.2 - 2 = 0)

noncomputable def rho (l : ℕ) : ℝ :=
  if h : l = 0 then 0 else
    haveI : NeZero l := ⟨h⟩
    ((bad l).card : ℝ) / ((l:ℝ) - 1)^3

theorem bad_three : (bad 3).card = 5 := by decide

theorem rho_three : rho 3 = 5/8 := by
  unfold rho
  rw [dif_neg (by norm_num), bad_three]
  norm_num

/-- At most two excluded values of `p` for each allowed `(L, q)`. -/
theorem bad_card_le (l : ℕ) [NeZero l] : (bad l).card ≤ 2 * (l-1)^2 := by
  classical
  let A : Finset (ZMod l × ZMod l) := univ.filter fun s => s.1 - 1 ≠ 0 ∧ s.2 ≠ 0
  let g : (ZMod l × ZMod l) × Bool → ZMod l × ZMod l × ZMod l := fun x =>
    (x.1.1, x.1.2, if x.2 then (x.1.2 - 1) * x.1.1 else (x.1.2 + 1) * x.1.1 - 2)
  have sub : bad l ⊆ (A ×ˢ (univ : Finset Bool)).image g := by
    intro t ht
    obtain ⟨-, h0, h1, h2, h3⟩ := mem_filter.mp ht
    rcases h3 with h | h
    · refine mem_image.mpr ⟨((t.1, t.2.1), true), ?_, ?_⟩
      · simp [A, h1, h2]
      · simp only [g, if_true]; ext <;> simp; linear_combination (-1:ZMod l) * h
    · refine mem_image.mpr ⟨((t.1, t.2.1), false), ?_, ?_⟩
      · simp [A, h1, h2]
      · simp only [g]; ext <;> simp; linear_combination h
  have cA : A.card = (l-1)^2 := by
    have e : A = (univ.filter fun x : ZMod l => x - 1 ≠ 0) ×ˢ (univ.filter fun x : ZMod l => x ≠ 0) := by
      ext s; simp [A]
    have c1 : (univ.filter fun x : ZMod l => x - 1 ≠ 0).card = l - 1 := by
      have : (univ.filter fun x : ZMod l => x - 1 ≠ 0) = univ.erase 1 := by
        ext x; simp [sub_eq_zero]
      rw [this, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have c2 : (univ.filter fun x : ZMod l => x ≠ 0) = univ.erase 0 := by ext x; simp
    rw [e, card_product, c1, c2, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, sq]
  calc (bad l).card ≤ ((A ×ˢ (univ : Finset Bool)).image g).card := card_le_card sub
    _ ≤ (A ×ˢ (univ : Finset Bool)).card := card_image_le
    _ = 2 * (l-1)^2 := by rw [card_product, cA, card_univ, Fintype.card_bool]; ring

theorem rho_nonneg (l : ℕ) : 0 ≤ rho l := by
  unfold rho; split
  · exact le_rfl
  · rename_i h
    have : (1:ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact div_nonneg (by positivity) (pow_nonneg (by linarith) 3)

theorem rho_le {l : ℕ} (hl : 2 ≤ l) : rho l ≤ 2/((l:ℝ)-1) := by
  unfold rho
  rw [dif_neg (by omega)]
  have : NeZero l := ⟨by omega⟩
  have h := bad_card_le l
  have l1 : (1:ℝ) ≤ (l:ℝ) - 1 := by
    have : (2:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have c : ((bad l).card : ℝ) ≤ 2 * ((l:ℝ)-1)^2 := by
    have : ((bad l).card : ℝ) ≤ ((2 * (l-1)^2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)] at this
    simpa using this
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [pow_pos (by linarith : (0:ℝ) < (l:ℝ)-1) 2]

theorem rho_le_one {l : ℕ} (hl : 3 ≤ l) : rho l ≤ 1 := by
  have := rho_le (show 2 ≤ l by omega)
  have l3 : (3:ℝ) ≤ l := by exact_mod_cast hl
  have : 2/((l:ℝ)-1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

/-- `prod (1 - a) >= 1 - sum a` for `a` in `[0,1]`. -/
theorem prod_one_sub_ge (s : Finset ℕ) (a : ℕ → ℝ) (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [sum_insert hb, prod_insert hb]
    have ih := ih fun i hi => h i (mem_insert_of_mem hi)
    have hb' := h b (mem_insert_self b s)
    have p0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi => by linarith [(h i (mem_insert_of_mem hi)).2]
    have p1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      prod_le_one₀ (fun i hi => by linarith [(h i (mem_insert_of_mem hi)).2])
        fun i hi => by linarith [(h i (mem_insert_of_mem hi)).1]
    nlinarith

theorem sum_inv_sq' (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, (1:ℝ)/(n:ℝ)^2 ≤ 2/3 - 1/((N:ℝ) + 1/2) := by
  induction N, hN using Nat.le_induction with
  | base => simp; norm_num
  | succ N h ih =>
    rw [sum_Icc_succ_top (by omega)]
    have N1 : (1:ℝ) ≤ N := by exact_mod_cast h
    have step : (1:ℝ)/((N+1:ℕ):ℝ)^2 ≤ 1/((N:ℝ)+1/2) - 1/(((N+1:ℕ):ℝ)+1/2) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

/-- `sum_{n=2}^{N} 1/n^2 <= 2/3`. -/
theorem sum_inv_sq (N : ℕ) : ∑ n ∈ Icc 2 N, (1:ℝ)/(n:ℝ)^2 ≤ 2/3 := by
  rcases Nat.lt_or_ge N 1 with h | h
  · interval_cases N; simp; norm_num
  · have := sum_inv_sq' N h
    have : 0 ≤ 1/((N:ℝ) + 1/2) := by positivity
    linarith

theorem factor_ge {l : ℕ} (hl : 5 ≤ l) :
    1 - 4/((l:ℝ)-1)^2 ≤ (1 - rho l) * ((1 - 1/(l:ℝ))^2)⁻¹ := by
  have hr := rho_le (show 2 ≤ l by omega)
  have l5 : (5:ℝ) ≤ l := by exact_mod_cast hl
  set m : ℝ := (l:ℝ) - 1 with hm
  have m4 : 4 ≤ m := by linarith
  have ml : m + 1 = l := by rw [hm]; ring
  have e : (1 - 1/(l:ℝ))^2 = (m/(m+1))^2 := by
    rw [ml, hm]; field_simp
  rw [e, ← inv_pow, inv_div]
  have : 1 - 2/m ≤ 1 - rho l := by linarith
  calc 1 - 4/m^2 ≤ (1 - 2/m) * ((m+1)^2/m^2) := by
        rw [show (1 - 2/m) * ((m+1)^2/m^2) = 1 - 3/m^2 - 2/m^3 by field_simp; ring]
        have : 2/m^3 ≤ 1/m^2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have e3 : 3/m^2 = 3*(1/m^2) := by ring
        have e4 : 4/m^2 = 4*(1/m^2) := by ring
        linarith
    _ ≤ (1 - rho l) * ((m+1)^2/m^2) := by
        apply mul_le_mul_of_nonneg_right this (by positivity)
    _ = (1 - rho l) * (((m+1)/m)^2) := by rw [div_pow]

/-- The Euler ratio over a set of odd primes is at least `9/32`. -/
theorem euler_ratio (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime ∧ l ≠ 2) :
    9/32 ≤ ∏ l ∈ S, (1 - rho l) * ((1 - 1/(l:ℝ))^2)⁻¹ := by
  classical
  have h3 : ∀ l ∈ S, l = 3 ∨ 5 ≤ l := by
    intro l hl
    obtain ⟨pr, h2⟩ := hS l hl
    have := pr.two_le
    rcases Nat.lt_or_ge l 5 with h | h
    · interval_cases l
      · exact absurd rfl h2
      · left; rfl
      · exact absurd pr (by decide)
    · right; exact h
  set R := S.filter (fun l => 5 ≤ l)
  have split : S = S.filter (fun l => l = 3) ∪ R := by
    ext l; simp only [mem_union, mem_filter, R]
    constructor
    · intro hl; rcases h3 l hl with h | h
      · exact Or.inl ⟨hl, h⟩
      · exact Or.inr ⟨hl, h⟩
    · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
  have disj : Disjoint (S.filter (fun l => l = 3)) R := by
    rw [disjoint_filter]; intro l _ h; omega
  rw [split, prod_union disj]
  -- the factor at 3
  have f3 : 27/32 ≤ ∏ l ∈ S.filter (fun l => l = 3), (1 - rho l) * ((1 - 1/(l:ℝ))^2)⁻¹ := by
    by_cases h : 3 ∈ S
    · rw [show S.filter (fun l => l = 3) = {3} by
        ext l; simp only [mem_filter, mem_singleton]; constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨h, rfl⟩]
      rw [prod_singleton, rho_three]; norm_num
    · rw [filter_eq_empty_iff.mpr (by rintro l hl rfl; exact h hl)]
      norm_num
  -- the factors at l >= 5
  have fR : 1/3 ≤ ∏ l ∈ R, (1 - rho l) * ((1 - 1/(l:ℝ))^2)⁻¹ := by
    have a01 : ∀ l ∈ R, 0 ≤ 4/((l:ℝ)-1)^2 ∧ 4/((l:ℝ)-1)^2 ≤ 1 := by
      intro l hl
      have : (5:ℝ) ≤ l := by exact_mod_cast (mem_filter.mp hl).2
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by nlinarith)]; nlinarith
    have p1 := prod_one_sub_ge R (fun l => 4/((l:ℝ)-1)^2) a01
    have p2 : ∏ l ∈ R, (1 - 4/((l:ℝ)-1)^2) ≤ ∏ l ∈ R, (1 - rho l) * ((1 - 1/(l:ℝ))^2)⁻¹ :=
      prod_le_prod₀ (fun l hl => by linarith [(a01 l hl).2])
        fun l hl => factor_ge (mem_filter.mp hl).2
    -- the sum of 4/(l-1)^2 over odd l >= 5
    have odd : ∀ l ∈ R, l % 2 = 1 := by
      intro l hl
      obtain ⟨hlS, h5⟩ := mem_filter.mp hl
      obtain ⟨pr, h2⟩ := hS l hlS
      exact Nat.odd_iff.mp (pr.odd_of_ne_two h2)
    have e : ∀ l ∈ R, 4/((l:ℝ)-1)^2 = 1/(((l-1)/2 : ℕ):ℝ)^2 := by
      intro l hl
      have h5 := (mem_filter.mp hl).2
      have o := odd l hl
      have : (((l-1)/2 : ℕ):ℝ) = ((l:ℝ)-1)/2 := by
        rw [Nat.cast_div (by omega) (by norm_num), Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; field_simp; ring
    have inj : Set.InjOn (fun l => (l-1)/2) R := by
      intro a ha b hb hab
      have := odd a ha; have := odd b hb
      have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
      simp only at hab; omega
    have sum_le : ∑ l ∈ R, 4/((l:ℝ)-1)^2 ≤ 2/3 := by
      rw [sum_congr rfl e, ← sum_image (f := fun n : ℕ => 1/(n:ℝ)^2) inj]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Icc 2 (R.sup id)) ?_
        fun _ _ _ => by positivity) (sum_inv_sq _)
      intro n hn
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hn
      have h5 := (mem_filter.mp hl).2
      have : l ≤ R.sup id := le_sup (f := id) hl
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    linarith
  have p0 : 0 ≤ ∏ l ∈ S.filter (fun l => l = 3), (1 - rho l) * ((1 - 1/(l:ℝ))^2)⁻¹ := by
    linarith
  nlinarith

end Young.Review.Local
