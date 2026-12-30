import Young.Density
import Young.Dyadic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Finset
namespace Young
open scoped Classical

noncomputable def missing64 (y : ℕ) := (Icc 1 y).filter fun m => ¬H (64*m)

noncomputable def oddMissing64 (y : ℕ) := (Icc 1 y).filter fun m => Odd m ∧ ¬H (64*m)

theorem card_missing64_le (y : ℕ) : (missing64 y).card ≤ y :=
  (card_filter_le _ _).trans (by simp)

theorem card_oddMissing64_le (y : ℕ) : (oddMissing64 y).card ≤ y :=
  (card_filter_le _ _).trans (by simp)

theorem oddMissing64_step (y : ℕ) :
    (oddMissing64 y).card ≤ (oddMissing64 ((y+1)/2)).card +
      ((Icc ((y+1)/2) (2*((y+1)/2))).filter fun m => Odd m ∧ ¬H (64*m)).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro m hm
  simp only [oddMissing64, mem_union, mem_filter, mem_Icc] at hm ⊢
  obtain ⟨⟨lo, hi⟩, bad⟩ := hm
  by_cases le : m ≤ (y+1)/2
  · exact Or.inl ⟨⟨lo, le⟩, bad⟩
  · exact Or.inr ⟨⟨by omega, by omega⟩, bad⟩

/-- Even missing values halve to missing values, since doubling preserves `H`. -/
theorem missing64_step (y : ℕ) :
    (missing64 y).card ≤ (oddMissing64 y).card + (missing64 (y/2)).card := by
  have incl : missing64 y ⊆ oddMissing64 y ∪ (missing64 (y/2)).image (2 * ·) := by
    intro m hm
    simp only [missing64, oddMissing64, mem_union, mem_image, mem_filter, mem_Icc] at hm ⊢
    obtain ⟨⟨lo, hi⟩, bad⟩ := hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · refine Or.inr ⟨k, ⟨⟨by omega, by omega⟩, fun hk => bad ?_⟩, rfl⟩
      rw [show 64*(2*k) = 2*(64*k) by ring]
      exact H.two.mul hk
    · exact Or.inl ⟨⟨lo, hi⟩, odd_two_mul_add_one k, bad⟩
  exact (card_le_card incl).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem oddMissing64_bound
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      (((Icc x (2*x)).filter fun m => Odd m ∧ ¬H (64*m)).card : ℝ) ≤ ε*x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℕ, ((oddMissing64 y).card : ℝ) ≤ ε*y + C := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h (ε/2) (by positivity))
  refine ⟨2*X+3, by positivity, fun y => ?_⟩
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases small : y ≤ 2*X+3
    · have h1 : ((oddMissing64 y).card : ℝ) ≤ y := by exact_mod_cast card_oddMissing64_le y
      have h2 : (y : ℝ) ≤ 2*X+3 := by exact_mod_cast small
      have h3 : 0 ≤ ε*y := by positivity
      linarith
    · have step := (Nat.cast_le (α := ℝ)).mpr (oddMissing64_step y)
      push_cast at step
      have h1 := ih ((y+1)/2) (by omega)
      have h2 := hX ((y+1)/2) (by omega)
      have h3 : 3*(((y+1)/2 : ℕ) : ℝ) ≤ 2*y := by
        exact_mod_cast (show 3*((y+1)/2) ≤ 2*y by omega)
      have h4 := mul_le_mul_of_nonneg_left h3 hε.le
      linarith

theorem missing64_bound
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      (((Icc x (2*x)).filter fun m => Odd m ∧ ¬H (64*m)).card : ℝ) ≤ ε*x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℕ, ((missing64 y).card : ℝ) ≤ ε*y + C := by
  obtain ⟨C, hC, bound⟩ := oddMissing64_bound h (show 0 < ε/4 by positivity)
  refine ⟨4*C/ε, by positivity, fun y => ?_⟩
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases small : (y : ℝ) ≤ 4*C/ε
    · have h1 : ((missing64 y).card : ℝ) ≤ y := by exact_mod_cast card_missing64_le y
      have h2 : 0 ≤ ε*y := by positivity
      linarith
    · have big := not_le.mp small
      have pos : 0 < y := by
        have : (0:ℝ) < y := lt_of_le_of_lt (by positivity) big
        exact_mod_cast this
      have step : ((missing64 y).card : ℝ) ≤ (oddMissing64 y).card + (missing64 (y/2)).card := by
        exact_mod_cast missing64_step y
      have h1 := bound y
      have h2 := ih (y/2) (by omega)
      have h3 : 2*((y/2 : ℕ) : ℝ) ≤ y := by exact_mod_cast (show 2*(y/2) ≤ y by omega)
      have h4 := mul_le_mul_of_nonneg_left h3 hε.le
      have h5 := (div_lt_iff₀ hε).mp big
      linarith

theorem orders_lower64 (x : ℕ) : x/64 ≤ (orders x).card + (missing64 (x/64)).card := by
  have incl : ((Icc 1 (x/64)).filter fun m => H (64*m)).image (64 * ·) ⊆ orders x := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hv
    simp only [orders, mem_filter, mem_Icc] at hm ⊢
    exact ⟨⟨by omega, by omega⟩, hm.2⟩
  have card := card_le_card incl
  rw [card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) he)] at card
  have split := card_filter_add_card_filter_not (s := Icc 1 (x/64)) fun m => H (64*m)
  rw [Nat.card_Icc] at split
  unfold missing64
  omega

theorem density64
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      (((Finset.Icc x (2*x)).filter fun m => Odd m ∧ ¬H (64*m)).card : ℝ) ≤ ε*x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop, (1/64 - ε)*x ≤ (orders x).card := by
  intro ε hε
  obtain ⟨C, hC, bound⟩ := missing64_bound h hε
  filter_upwards [Filter.eventually_ge_atTop ⌈2*(C+1)/ε⌉₊] with x hx
  have h1 := (div_le_iff₀ hε).mp (Nat.ceil_le.mp hx)
  have h2 : ((x/64 : ℕ) : ℝ) ≤ (orders x).card + (missing64 (x/64)).card := by
    exact_mod_cast orders_lower64 x
  have h3 := bound (x/64)
  have h4 : (x : ℝ) ≤ 64*((x/64 : ℕ) : ℝ) + 64 := by
    exact_mod_cast (show x ≤ 64*(x/64) + 64 by omega)
  have h5 : 64*((x/64 : ℕ) : ℝ) ≤ x := by exact_mod_cast (show 64*(x/64) ≤ x by omega)
  have h6 := mul_le_mul_of_nonneg_left h5 hε.le
  linarith

end Young
