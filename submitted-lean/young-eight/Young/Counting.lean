import Young.Widths
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset
namespace Young

variable {T P : Finset ℕ} {x : ℕ}

private theorem multiples (ht : T ⊆ Icc 1 x) {d : ℕ} (hd : 0 < d) :
    (↑(T.filter (d ∣ ·)).card : ℝ) ≤ x * (1 / (d : ℝ)) := by
  have sub : T.filter (d ∣ ·) ⊆ (Icc 1 (x/d)).image (· * d) := by
    intro m hm
    obtain ⟨hm,⟨k,rfl⟩⟩ := mem_filter.mp hm
    obtain ⟨lo, hi⟩ := mem_Icc.mp (ht hm)
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, Nat.mul_comm _ _⟩
    · by_contra! hk
      simp [show k = 0 by omega] at lo
    · rwa [Nat.mul_comm]
  have hc := (card_le_card sub).trans card_image_le
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℝ) < d)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hc

def hits (P : Finset ℕ) (m : ℕ) : ℝ := ∑ p ∈ P, if p ∣ m then 1 else 0

noncomputable def recip (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

theorem secondMoment (ht : T ⊆ Icc 1 x) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∑ m ∈ T, hits P m ^ 2 ≤ x * (recip P + recip P ^ 2) := by
  let f (p m : ℕ) : ℝ := if p ∣ m then 1 else 0
  have pair (p) (h : p ∈ P) (q) (k : q ∈ P) :
      ∑ m ∈ T, f p m * f q m ≤
        (if p = q then (x:ℝ) * (1 / p) else 0) + x * (1 / (p:ℝ)) * (1 / q) := by
    by_cases he : p = q
    · subst q
      rw [if_pos rfl]
      apply le_add_of_le_of_nonneg _ (by positivity)
      have diag (m) : f p m * f p m = if p ∣ m then 1 else 0 := by
        unfold f; split <;> simp
      simpa [diag, sum_boole] using multiples ht (hp p h).pos
    · rw [if_neg he, zero_add]
      have eq (m) : f p m * f q m = if p*q ∣ m then (1:ℝ) else 0 := by
        have iff : p*q ∣ m ↔ p ∣ m ∧ q ∣ m :=
          ⟨fun hh => ⟨dvd_of_mul_right_dvd hh, dvd_of_mul_left_dvd hh⟩,
            fun hh => ((Nat.coprime_primes (hp p h) (hp q k)).mpr he).mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
        by_cases ha : p ∣ m <;> simp [f, iff, ha]
      simp_rw [eq]
      rw [sum_boole]
      simpa [mul_assoc, mul_comm, mul_left_comm] using multiples ht (Nat.mul_pos (hp p h).pos (hp q k).pos)
  change ∑ m ∈ T, (∑ p ∈ P, f p m)^2 ≤ _
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (x:ℝ) * (1 / p) else 0) +
          x * (1 / (p:ℝ)) * (1 / q)) := by
      apply sum_le_sum
      intro p h
      rw [sum_comm]
      exact sum_le_sum (pair p h)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, ← mul_sum, ← sum_mul, recip]
      simp [← mul_sum, mul_add, mul_assoc]

theorem count (ht : T ⊆ Icc 1 x) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : 1 ≤ recip P) {c : ℝ} (hc : 0 < c) (hx : 0 < x)
    (supply : ∀ p ∈ P, c * x * (1 / (p:ℝ)) ≤ (T.filter (p ∣ ·)).card) :
    c^2 / 2 * x ≤ (T.card : ℝ) := by
  have hS : 0 < recip P := by linarith
  have lo : c * x * recip P ≤ ∑ m ∈ T, hits P m := by
    unfold recip hits
    rw [mul_sum, sum_comm]
    simp_rw [sum_boole]
    exact sum_le_sum supply
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (hits P)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have bound := (pow_le_pow_left₀ (by positivity) lo 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left (secondMoment ht hp) (by positivity)))
  have hs' : recip P + recip P ^ 2 ≤ 2 * recip P ^ 2 := by nlinarith
  have h := bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs' (by positivity : (0:ℝ) ≤ x)) (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2 * x * recip P ^ 2)
  linarith only [h]
end Young
