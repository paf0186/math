/- Source: claude-six-products and codex-young-two, Young/Two/Bad.lean. -/
import Young.Two.Divisor

/-!
# two.tex (10): quadruples `ab = cd` with a bad factor

For `c ≥ D/2`, the pairs `(b, d) ∈ [1, D]^2` with `ab = cd` number at most
`2 (a, c)`, and `Σ_{c ≤ D} (a, c) ≤ D τ(a)`.  So the quadruples from `F ⊆ [D/2, D]`
with `a ∈ E` number at most `2D Σ_{a∈E} τ(a) ≤ 2D (|E| D (1+ln D)^3)^(1/2)`.
-/

open Real Finset

namespace Young.Two

/-- `#{(b, d) ∈ [1,D]^2 : ab = cd} ≤ 2 (a, c)` when `D ≤ 2c`. -/
theorem card_pairs_le (a c D : ℕ) (ha : 0 < a) (hc : 0 < c) (hD : D ≤ 2 * c) :
    ((Icc 1 D ×ˢ Icc 1 D).filter fun x => a * x.1 = c * x.2).card ≤ 2 * Nat.gcd a c := by
  have hg : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a c
  obtain ⟨c', hc'⟩ := Nat.gcd_dvd_right a c
  have hc'0 : 0 < c' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hc'; omega)
  have dv : ∀ m k : ℕ, m = Nat.gcd a c * k → m / Nat.gcd a c = k := fun m k h => by
    rw [h]; exact Nat.mul_div_cancel_left k hg
  have hcop : Nat.Coprime a' c' := by
    have := Nat.coprime_div_gcd_div_gcd (m := a) (n := c) hg
    rwa [dv a a' ha', dv c c' hc'] at this
  have key : ∀ x ∈ (Icc 1 D ×ˢ Icc 1 D).filter (fun x => a * x.1 = c * x.2), c' ∣ x.1 := by
    intro x hx
    rw [mem_filter] at hx
    have h1 : Nat.gcd a c * (a' * x.1) = Nat.gcd a c * (c' * x.2) := by
      rw [← mul_assoc, ← mul_assoc, ← ha', ← hc']; exact hx.2
    have h2 : a' * x.1 = c' * x.2 := Nat.eq_of_mul_eq_mul_left hg h1
    exact hcop.symm.dvd_of_dvd_mul_left ⟨x.2, h2⟩
  refine le_trans (card_le_card_of_injOn (t := Icc 1 (2 * Nat.gcd a c)) (fun x => x.1 / c')
    (fun x hx => ?_) ?_) (by simp only [Nat.card_Icc]; omega)
  · have hk := key x hx
    rw [mem_coe, mem_filter, mem_product, mem_Icc, mem_Icc] at hx
    rw [mem_coe, mem_Icc]
    obtain ⟨k, hk⟩ := hk
    show 1 ≤ x.1 / c' ∧ x.1 / c' ≤ 2 * Nat.gcd a c
    rw [hk, Nat.mul_div_cancel_left k hc'0]
    constructor
    · rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    · have : c' * k ≤ 2 * (Nat.gcd a c * c') := by rw [← hk, ← hc']; omega
      have : c' * k ≤ c' * (2 * Nat.gcd a c) := by linarith
      exact Nat.le_of_mul_le_mul_left this hc'0
  · intro x hx y hy he
    have kx := key x hx
    have ky := key y hy
    rw [mem_coe, mem_filter] at hx hy
    simp only at he
    have e1 : x.1 = y.1 := by
      rw [← Nat.div_mul_cancel kx, ← Nat.div_mul_cancel ky, he]
    have e2 : x.2 = y.2 := by
      have : c * x.2 = c * y.2 := by rw [← hx.2, ← hy.2, e1]
      exact Nat.eq_of_mul_eq_mul_left hc this
    exact Prod.ext e1 e2

/-- `Σ_{c ≤ D} (a, c) ≤ D τ(a)`. -/
theorem sum_gcd_le (a D : ℕ) (ha : 0 < a) :
    ∑ c ∈ Icc 1 D, (Nat.gcd a c : ℝ) ≤ D * (a.divisors.card : ℝ) := by
  calc ∑ c ∈ Icc 1 D, (Nat.gcd a c : ℝ)
      ≤ ∑ c ∈ Icc 1 D, ∑ g ∈ Icc 1 a, (if g ∣ a ∧ g ∣ c then (g : ℝ) else 0) :=
        sum_le_sum fun c _ => gcd_le_sum a c ha
    _ = ∑ g ∈ Icc 1 a, ∑ c ∈ Icc 1 D, (if g ∣ a ∧ g ∣ c then (g : ℝ) else 0) := sum_comm
    _ ≤ ∑ g ∈ Icc 1 a, (if g ∣ a then (D : ℝ) else 0) := by
        refine sum_le_sum fun g hg => ?_
        have hg0 : 0 < g := (mem_Icc.mp hg).1
        by_cases hga : g ∣ a
        · simp only [hga, true_and, if_true]
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have := card_multiples_le g D hg0
          have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
          calc (((Icc 1 D).filter (g ∣ ·)).card : ℝ) * g ≤ (D / g) * g := by gcongr
            _ = D := by field_simp
        · simp [hga]
    _ = D * (a.divisors.card : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        congr 2

/-- Quadruples from `F ⊆ [lo, D]`, `D ≤ 2 lo`, with first entry in `E ⊆ F`. -/
theorem card_quad_bad (E F : Finset ℕ) (D lo : ℕ) (hlo : 1 ≤ lo) (hD : D ≤ 2 * lo)
    (hF : ∀ f ∈ F, lo ≤ f ∧ f ≤ D) (hE : E ⊆ F) :
    ((((E ×ˢ F) ×ˢ (F ×ˢ F))).filter fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2).card ≤
      2 * D * ∑ a ∈ E, (a.divisors.card : ℝ) := by
  classical
  have hsub : ∀ a ∈ E, ∀ c ∈ F,
      ((F ×ˢ F).filter fun x => a * x.1 = c * x.2).card ≤ 2 * Nat.gcd a c := by
    intro a ha c hc
    have hc0 := hF c hc
    have ha0 := hF a (hE ha)
    refine le_trans (card_le_card ?_) (card_pairs_le a c D (by omega) (by omega) (by omega))
    intro x hx
    rw [mem_filter, mem_product] at hx ⊢
    have h1 := hF _ hx.1.1
    have h2 := hF _ hx.1.2
    exact ⟨⟨mem_Icc.mpr ⟨by omega, h1.2⟩, mem_Icc.mpr ⟨by omega, h2.2⟩⟩, hx.2⟩
  have e1 : ((((E ×ˢ F) ×ˢ (F ×ˢ F))).filter fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2).card =
      ∑ a ∈ E, ∑ c ∈ F, ((F ×ˢ F).filter fun x => a * x.1 = c * x.2).card := by
    rw [card_filter, sum_product, sum_product]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [card_filter, sum_product]
    exact sum_comm
  rw [e1]
  push_cast
  calc ∑ a ∈ E, ∑ c ∈ F, (((F ×ˢ F).filter fun x => a * x.1 = c * x.2).card : ℝ)
      ≤ ∑ a ∈ E, ∑ c ∈ Icc 1 D, (2 * Nat.gcd a c : ℝ) := by
        refine sum_le_sum fun a ha => ?_
        refine le_trans (sum_le_sum fun c hc => (by exact_mod_cast hsub a ha c hc :
          (((F ×ˢ F).filter fun x => a * x.1 = c * x.2).card : ℝ) ≤ 2 * Nat.gcd a c))
          (sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun _ _ _ => by positivity))
        have := hF c hc
        exact mem_Icc.mpr ⟨by omega, this.2⟩
    _ ≤ ∑ a ∈ E, 2 * (D * (a.divisors.card : ℝ)) := by
        refine sum_le_sum fun a ha => ?_
        rw [← mul_sum]
        have ha0 := hF a (hE ha)
        gcongr
        exact sum_gcd_le a D (by omega)
    _ = 2 * D * ∑ a ∈ E, (a.divisors.card : ℝ) := by rw [mul_sum]; ring_nf

/-- `Σ_{a∈E} τ(a) ≤ (|E| D (1+ln D)^3)^(1/2)` for `E ⊆ [1, D]`. -/
theorem sum_tau_bad (E : Finset ℕ) (D : ℕ) (hE : E ⊆ Icc 1 D) :
    (∑ a ∈ E, (a.divisors.card : ℝ)) ^ 2 ≤ E.card * (D * (1 + Real.log D) ^ 3) := by
  calc (∑ a ∈ E, (a.divisors.card : ℝ)) ^ 2 ≤ E.card * ∑ a ∈ E, (a.divisors.card : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ E.card * ∑ a ∈ Icc 1 D, (a.divisors.card : ℝ) ^ 2 := by
        gcongr
    _ ≤ E.card * (D * (1 + Real.log D) ^ 3) := by gcongr; exact sum_tau_sq D

end Young.Two
