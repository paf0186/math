/- Source: claude-six-products and codex-young-two, Young/Two/Divisor.lean. -/
import Mathlib

/-!
# two.tex (10): divisor sums

`Σ_{n≤x} τ(n) ≤ x(1+ln x)` and `Σ_{n≤x} τ(n)^2 ≤ x(1+ln x)^3`.  For the second,
`τ(n)^2` counts pairs of divisors, `#{n ≤ x : lcm(a,b) | n} ≤ x gcd(a,b)/(ab)` and
`gcd(a,b) ≤ Σ_{g | a, g | b} g`.
-/

open Real Finset

namespace Young.Two

theorem harm_le (n : ℕ) : ∑ a ∈ Icc 1 n, (1 / (a : ℝ)) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

theorem harm_nonneg (n : ℕ) : 0 ≤ ∑ a ∈ Icc 1 n, (1 / (a : ℝ)) :=
  sum_nonneg fun a _ => by positivity

theorem card_multiples (a x : ℕ) (ha : 0 < a) :
    ((Icc 1 x).filter (a ∣ ·)).card = x / a := by
  have : (Icc 1 x).filter (a ∣ ·) = (Icc 1 (x / a)).image (a * ·) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), ?_⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le ha, mul_comm]; exact h2
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le ha, mul_comm] at h2
      exact ⟨⟨Nat.mul_pos ha h1, h2⟩, dvd_mul_right a q⟩
  rw [this, card_image_of_injective _ (fun u v h => Nat.eq_of_mul_eq_mul_left ha h)]
  simp

theorem card_multiples_le (a x : ℕ) (ha : 0 < a) :
    (((Icc 1 x).filter (a ∣ ·)).card : ℝ) ≤ x / a := by
  rw [card_multiples a x ha]
  exact Nat.cast_div_le

theorem divisors_card_eq (n x : ℕ) (hn : n ∈ Icc 1 x) :
    (n.divisors.card : ℝ) = ∑ a ∈ Icc 1 x, if a ∣ n then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext a
  simp only [Nat.mem_divisors, mem_filter, mem_Icc] at hn ⊢
  constructor
  · rintro ⟨hd, hn0⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
  · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩

/-- `Σ_{n≤x} τ(n) ≤ x(1+ln x)`. -/
theorem sum_tau (x : ℕ) : ∑ n ∈ Icc 1 x, (n.divisors.card : ℝ) ≤ x * (1 + Real.log x) := by
  rw [sum_congr rfl fun n hn => divisors_card_eq n x hn, sum_comm]
  calc ∑ a ∈ Icc 1 x, ∑ n ∈ Icc 1 x, (if a ∣ n then (1 : ℝ) else 0)
      = ∑ a ∈ Icc 1 x, (((Icc 1 x).filter (a ∣ ·)).card : ℝ) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ Icc 1 x, (x : ℝ) * (1 / a) := by
        refine sum_le_sum fun a ha => ?_
        rw [mul_one_div]; exact card_multiples_le a x (mem_Icc.mp ha).1
    _ = x * ∑ a ∈ Icc 1 x, (1 / (a : ℝ)) := by rw [mul_sum]
    _ ≤ x * (1 + Real.log x) := by gcongr; exact harm_le x

theorem gcd_le_sum (a b : ℕ) (ha : 0 < a) :
    (Nat.gcd a b : ℝ) ≤ ∑ g ∈ Icc 1 a, if g ∣ a ∧ g ∣ b then (g : ℝ) else 0 := by
  have hg : Nat.gcd a b ∈ Icc 1 a :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ ha, Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)⟩
  have := single_le_sum (f := fun g => if g ∣ a ∧ g ∣ b then (g : ℝ) else 0)
    (fun g _ => by split_ifs <;> positivity) hg
  simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using this

/-- `Σ_{a,b ≤ x} gcd(a,b)/(ab) ≤ (1+ln x)^3`. -/
theorem sum_gcd_div (x : ℕ) :
    ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, (Nat.gcd a b : ℝ) / (a * b) ≤ (1 + Real.log x) ^ 3 := by
  set H := ∑ a ∈ Icc 1 x, (1 / (a : ℝ))
  have hH := harm_le x
  have hH0 := harm_nonneg x
  calc ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, (Nat.gcd a b : ℝ) / (a * b)
      ≤ ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, ∑ g ∈ Icc 1 x,
          (if g ∣ a ∧ g ∣ b then (g : ℝ) else 0) / (a * b) := by
        refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
        have ha0 := (mem_Icc.mp ha).1
        rw [← sum_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine (gcd_le_sum a b ha0).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
        · intro g hg; simp only [mem_Icc] at hg ⊢; exact ⟨hg.1, hg.2.trans (mem_Icc.mp ha).2⟩
        · intro g _ _; split_ifs <;> positivity
    _ = ∑ g ∈ Icc 1 x, ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x,
          (if g ∣ a ∧ g ∣ b then (g : ℝ) else 0) / (a * b) := by
        exact (sum_congr rfl fun a _ => sum_comm).trans sum_comm
    _ ≤ ∑ g ∈ Icc 1 x, (1 / (g : ℝ)) * H ^ 2 := by
        refine sum_le_sum fun g hg => ?_
        have hg0 : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.mp hg).1
        have hgpos := (mem_Icc.mp hg).1
        -- substitute `a = g a'`, `b = g b'`
        have key : ∀ a ∈ Icc 1 x, (if g ∣ a then (1 / (a : ℝ)) else 0) ≤
            (1 / (g : ℝ)) * (if g ∣ a then 1 / ((a / g : ℕ) : ℝ) else 0) := by
          intro a ha
          split_ifs with hd
          · obtain ⟨q, rfl⟩ := hd
            rw [Nat.mul_div_cancel_left q hgpos]
            have hq : (0 : ℝ) < q := by
              have := (mem_Icc.mp ha).1
              exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at this)
            push_cast; field_simp; rfl
          · simp
        have hsum : ∑ a ∈ Icc 1 x, (if g ∣ a then 1 / ((a / g : ℕ) : ℝ) else 0) ≤ H := by
          rw [← sum_filter]
          calc ∑ a ∈ (Icc 1 x).filter (g ∣ ·), 1 / ((a / g : ℕ) : ℝ)
              = ∑ q ∈ Icc 1 (x / g), 1 / (q : ℝ) := by
                have : (Icc 1 x).filter (g ∣ ·) = (Icc 1 (x / g)).image (g * ·) := by
                  ext n
                  simp only [mem_filter, mem_Icc, mem_image]
                  constructor
                  · rintro ⟨⟨h1, h2⟩, ⟨q, rfl⟩⟩
                    refine ⟨q, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), ?_⟩, rfl⟩
                    rw [Nat.le_div_iff_mul_le hgpos, mul_comm]; exact h2
                  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
                    rw [Nat.le_div_iff_mul_le hgpos, mul_comm] at h2
                    exact ⟨⟨Nat.mul_pos hgpos h1, h2⟩, dvd_mul_right g q⟩
                rw [this, sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hgpos h)]
                refine sum_congr rfl fun q _ => ?_
                rw [Nat.mul_div_cancel_left q hgpos]
            _ ≤ H := by
                refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ => by positivity)
                simp only [mem_Icc] at hq ⊢; exact ⟨hq.1, hq.2.trans (Nat.div_le_self _ _)⟩
        have hsplit : ∀ a b : ℕ, (if g ∣ a ∧ g ∣ b then (g : ℝ) else 0) / (a * b) =
            g * ((if g ∣ a then (1 / (a : ℝ)) else 0) * (if g ∣ b then (1 / (b : ℝ)) else 0)) := by
          intro a b
          by_cases h1 : g ∣ a <;> by_cases h2 : g ∣ b <;> simp [h1, h2] <;> ring
        simp_rw [hsplit, ← mul_sum, ← sum_mul]
        have hA : ∑ a ∈ Icc 1 x, (if g ∣ a then (1 / (a : ℝ)) else 0) ≤ (1 / (g : ℝ)) * H := by
          refine (sum_le_sum key).trans ?_
          rw [← mul_sum]; gcongr
        have hA0 : 0 ≤ ∑ a ∈ Icc 1 x, (if g ∣ a then (1 / (a : ℝ)) else 0) :=
          sum_nonneg fun a _ => by split_ifs <;> positivity
        calc (g : ℝ) * ((∑ a ∈ Icc 1 x, if g ∣ a then 1 / (a : ℝ) else 0) *
              ∑ b ∈ Icc 1 x, if g ∣ b then 1 / (b : ℝ) else 0)
            ≤ g * (((1 / (g : ℝ)) * H) * ((1 / (g : ℝ)) * H)) := by gcongr
          _ = 1 / (g : ℝ) * H ^ 2 := by field_simp
    _ = H * H ^ 2 := by rw [← sum_mul]
    _ ≤ (1 + Real.log x) ^ 3 := by
        rw [show (1 + Real.log x) ^ 3 = (1 + Real.log x) * (1 + Real.log x) ^ 2 by ring]
        gcongr

/-- `Σ_{n≤x} τ(n)^2 ≤ x(1+ln x)^3`. -/
theorem sum_tau_sq (x : ℕ) :
    ∑ n ∈ Icc 1 x, (n.divisors.card : ℝ) ^ 2 ≤ x * (1 + Real.log x) ^ 3 := by
  have h1 : ∀ n ∈ Icc 1 x, (n.divisors.card : ℝ) ^ 2 =
      ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, if Nat.lcm a b ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    rw [sq, divisors_card_eq n x hn, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [ha, hb, Nat.lcm_dvd_iff]
  rw [sum_congr rfl h1, sum_comm]
  calc ∑ a ∈ Icc 1 x, ∑ n ∈ Icc 1 x, ∑ b ∈ Icc 1 x, (if Nat.lcm a b ∣ n then (1 : ℝ) else 0)
      = ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, (((Icc 1 x).filter (Nat.lcm a b ∣ ·)).card : ℝ) := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, (x : ℝ) * ((Nat.gcd a b : ℝ) / (a * b)) := by
        refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
        have ha0 := (mem_Icc.mp ha).1
        have hb0 := (mem_Icc.mp hb).1
        have hl0 : 0 < Nat.lcm a b := Nat.lcm_pos ha0 hb0
        refine (card_multiples_le _ x hl0).trans (le_of_eq ?_)
        have e := Nat.gcd_mul_lcm a b
        have e' : (Nat.gcd a b : ℝ) * Nat.lcm a b = a * b := by exact_mod_cast e
        have hl : (0 : ℝ) < Nat.lcm a b := by exact_mod_cast hl0
        have hg0 : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast Nat.gcd_pos_of_pos_left _ ha0
        rw [← e']
        field_simp
    _ = x * ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, (Nat.gcd a b : ℝ) / (a * b) := by
        rw [mul_sum]; refine sum_congr rfl fun a _ => ?_; rw [mul_sum]
    _ ≤ x * (1 + Real.log x) ^ 3 := by gcongr; exact sum_gcd_div x

end Young.Two
