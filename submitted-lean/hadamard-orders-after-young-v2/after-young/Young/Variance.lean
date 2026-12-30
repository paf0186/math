import Young.Support

open Finset
namespace Young

theorem divisorFirst {P : Finset ℕ} (N : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    N*recip P - P.card ≤ ∑ m ∈ Icc 1 N, hits P m := by
  unfold hits recip
  rw [sum_comm, mul_sum]
  simp_rw [sum_boole]
  have card : (P.card:ℝ) = ∑ _ ∈ P, (1:ℝ) := by simp
  rw [card, ← sum_sub_distrib]
  apply sum_le_sum
  intro p h
  have pos := (hp p h).pos
  let T := (Icc 1 N).filter (p ∣ ·)
  have sub : (Icc 1 (N/p)).image (p * ·) ⊆ T := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pos lo,
      (Nat.mul_le_mul_left p hi).trans (Nat.mul_div_le N p)⟩,dvd_mul_right p k⟩
  have cnt := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left pos he),
    Nat.card_Icc, Nat.add_sub_cancel] at cnt
  have lt := (Nat.lt_mul_div_succ N pos).trans_le (Nat.mul_le_mul_left p (Nat.succ_le_succ cnt))
  rw [sub_le_iff_le_add, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : (0:ℝ) < p), mul_comm]
  exact_mod_cast lt.le

theorem divisorVariance {P : Finset ℕ} (N : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∑ m ∈ Icc 1 N, (hits P m - recip P)^2 ≤ (N:ℝ)*recip P + 2*recip P*P.card := by
  have nonneg : 0 ≤ recip P := by unfold recip; positivity
  have upper := secondMoment (T := Icc 1 N) (x := N) (fun _ h => h) hp
  have lower := mul_le_mul_of_nonneg_left (divisorFirst N hp) nonneg
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  linarith only [upper,lower]

namespace Explicit
theorem evidence_of_primes_at {D y : ℝ} {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (large : D^2 ≤ recip P) (size : (⌊y/64⌋₊:ℝ) + 2*P.card ≤ y)
    (A : ℕ → ℝ) (mass : mainTerm*y*recip P ≤ ∑ m ∈ Icc 1 ⌊y/64⌋₊, A m)
    (good : ∀ m ∈ Icc 1 ⌊y/64⌋₊, A m ≤ hits P m ∧ (0 < A m → Good y m)) :
    EvidenceAt D y := by
  refine ⟨recip P,A,hits P,large,mass,(divisorVariance _ hp).trans ?_,good⟩
  linarith only [mul_le_mul_of_nonneg_right size ((sq_nonneg D).trans large : 0 ≤ recip P)]

theorem evidence_of_primes {y : ℝ} {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (large : 10^26 ≤ recip P) (size : (⌊y/64⌋₊:ℝ) + 2*P.card ≤ y)
    (A : ℕ → ℝ) (mass : mainTerm*y*recip P ≤ ∑ m ∈ Icc 1 ⌊y/64⌋₊, A m)
    (good : ∀ m ∈ Icc 1 ⌊y/64⌋₊, A m ≤ hits P m ∧ (0 < A m → Good y m)) :
    Evidence y := by
  refine ⟨recip P,A,hits P,large,mass,(divisorVariance _ hp).trans ?_,good⟩
  linarith only [mul_le_mul_of_nonneg_right size (by linarith : 0 ≤ recip P)]
end Explicit
end Young
