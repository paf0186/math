/- Source: claude-review-four, Young/Review/Arith.lean. -/
import Mathlib

/-!
# Two elementary counts used for the second moment

* `ap_count`: at most `M g / m + 1` integers `q ≤ M` satisfy
  `q L ≡ c (mod m)`, where `g = gcd(L, m)`.
* `gcd_sum`: `sum_{a, b ≤ N} gcd(a, b) ≤ N^2 (1 + log N)`.
-/

open Finset Real
namespace Young.Review.Arith

theorem ap_count (M L m b c : ℕ) (hm : 0 < m) :
    (((range (M+1)).filter fun q => q * L + b ≡ c [MOD m]).card : ℝ) ≤
      (M : ℝ) * (Nat.gcd L m) / m + 1 := by
  set g := Nat.gcd L m
  have g0 : 0 < g := Nat.gcd_pos_of_pos_right L hm
  set s := m / g
  have s0 : 0 < s := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right L m)) g0
  have sg : s * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right L m)
  -- solutions are congruent modulo s
  have cong : ∀ q1 ∈ (range (M+1)).filter (fun q => q * L + b ≡ c [MOD m]),
      ∀ q2 ∈ (range (M+1)).filter (fun q => q * L + b ≡ c [MOD m]), q1 ≡ q2 [MOD s] := by
    intro q1 h1 q2 h2
    have e := Nat.ModEq.add_right_cancel' b (((mem_filter.mp h1).2).trans ((mem_filter.mp h2).2).symm)
    -- m ∣ (q1 - q2) L as integers
    have hz : (m:ℤ) ∣ ((q1:ℤ) - q2) * L := by
      have := (Nat.modEq_iff_dvd.mp e.symm)
      push_cast at this; rw [sub_mul]; exact this
    have hs : (s:ℤ) ∣ ((q1:ℤ) - q2) * (L / g : ℕ) := by
      rw [← sg] at hz
      have hL : (L:ℤ) = ((L / g : ℕ) : ℤ) * g := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left L m)).symm
      rw [hL, ← mul_assoc] at hz
      push_cast at hz
      exact (Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast g0.ne') hz)
    have cop : Nat.Coprime s (L / g) := by
      have := Nat.coprime_div_gcd_div_gcd (m := L) (n := m) g0
      exact this.symm
    have : (s:ℤ) ∣ (q1:ℤ) - q2 :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast cop)).dvd_of_dvd_mul_right hs
    exact Nat.modEq_iff_dvd.mpr (by rw [← neg_sub]; exact (Int.dvd_neg).mpr this)
  -- q ↦ q / s is injective on solutions
  have inj : Set.InjOn (fun q => q / s)
      ((range (M+1)).filter (fun q => q * L + b ≡ c [MOD m]) : Set ℕ) := by
    intro q1 h1 q2 h2 he
    have := cong q1 h1 q2 h2
    simp only at he
    have r1 := Nat.div_add_mod q1 s
    have r2 := Nat.div_add_mod q2 s
    unfold Nat.ModEq at this
    rw [← r1, ← r2, he, this]
  have maps : ∀ q ∈ (range (M+1)).filter (fun q => q * L + b ≡ c [MOD m]),
      q / s ∈ range (M / s + 1) := by
    intro q hq
    have := mem_range.mp (mem_filter.mp hq).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have h := card_le_card_of_injOn _ maps inj
  rw [card_range] at h
  have : ((M / s : ℕ) : ℝ) ≤ (M : ℝ) * g / m := by
    rw [← sg]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := M) (n := s)
    calc ((M / s : ℕ) : ℝ) ≤ (M:ℝ) / s := this
      _ = (M:ℝ) * g / (s * g) := by field_simp
  calc ((((range (M+1)).filter fun q => q * L + b ≡ c [MOD m]).card : ℕ) : ℝ)
      ≤ ((M / s + 1 : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ (M : ℝ) * g / m + 1 := by push_cast; linarith

theorem harm (N : ℕ) : ∑ g ∈ Icc 1 N, (1:ℝ)/g ≤ 1 + log N := by
  have h := harmonic_le_one_add_log N
  have e : (harmonic N : ℝ) = ∑ g ∈ Icc 1 N, (1:ℝ)/g := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact sum_congr rfl fun i _ => by rw [one_div]
  rw [← e]; exact_mod_cast h

/-- `sum_{a, b in A} gcd(a, b) <= N^2 (1 + log N)` for `A ⊆ [1, N]`. -/
theorem gcd_sum (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    ∑ a ∈ A, ∑ b ∈ A, (Nat.gcd a b : ℝ) ≤ (N:ℝ)^2 * (1 + log N) := by
  rw [← sum_product']
  have maps : ∀ x ∈ A ×ˢ A, Nat.gcd x.1 x.2 ∈ Icc 1 N := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    have a1 := mem_Icc.mp (hA h1)
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (by omega),
      (Nat.gcd_le_left _ (by omega)).trans a1.2⟩
  rw [← sum_fiberwise_of_maps_to maps]
  calc ∑ g ∈ Icc 1 N, ∑ x ∈ (A ×ˢ A).filter (fun x => Nat.gcd x.1 x.2 = g), (Nat.gcd x.1 x.2 : ℝ)
      ≤ ∑ g ∈ Icc 1 N, (g:ℝ) * ((N / g : ℕ) : ℝ)^2 := by
        refine sum_le_sum fun g hg => ?_
        have g1 := (mem_Icc.mp hg).1
        rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul,
          mul_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have sub : (A ×ˢ A).filter (fun x => Nat.gcd x.1 x.2 = g) ⊆
            ((Icc 1 N).filter (g ∣ ·)) ×ˢ ((Icc 1 N).filter (g ∣ ·)) := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
          obtain ⟨h1, h2⟩ := mem_product.mp hx1
          refine mem_product.mpr ⟨mem_filter.mpr ⟨hA h1, ?_⟩, mem_filter.mpr ⟨hA h2, ?_⟩⟩
          · rw [← hx2]; exact Nat.gcd_dvd_left _ _
          · rw [← hx2]; exact Nat.gcd_dvd_right _ _
        have c : ((Icc 1 N).filter (g ∣ ·)).card ≤ N / g := by
          have e : Icc 1 N = Ioc 0 N := by ext x; simp only [mem_Icc, mem_Ioc]; omega
          rw [e, Nat.Ioc_filter_dvd_card_eq_div]
        have := card_le_card sub
        rw [card_product] at this
        have : ((A ×ˢ A).filter (fun x => Nat.gcd x.1 x.2 = g)).card ≤ (N / g)^2 :=
          this.trans (by rw [sq]; exact Nat.mul_le_mul c c)
        exact_mod_cast this
    _ ≤ ∑ g ∈ Icc 1 N, (N:ℝ)^2 * (1/g) := by
        refine sum_le_sum fun g hg => ?_
        have g1 : (1:ℝ) ≤ g := by exact_mod_cast (mem_Icc.mp hg).1
        have h : ((N / g : ℕ) : ℝ) ≤ N / g := Nat.cast_div_le
        have h0 : (0:ℝ) ≤ ((N / g : ℕ) : ℝ) := by positivity
        calc (g:ℝ) * ((N / g : ℕ) : ℝ)^2 ≤ g * ((N:ℝ)/g)^2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (by positivity)
          _ = (N:ℝ)^2 * (1/g) := by field_simp
    _ = (N:ℝ)^2 * ∑ g ∈ Icc 1 N, (1:ℝ)/g := (mul_sum ..).symm
    _ ≤ (N:ℝ)^2 * (1 + log N) := mul_le_mul_of_nonneg_left (harm N) (by positivity)

end Young.Review.Arith
