import Young.SieveWeight

/-! A weighted mean of `G ^ J` over a residue class, with no primality conditions. -/

open Finset
namespace Young
open Sieve

/-- Points of `[1, x]` in one residue class modulo `l` number at most `x / l + 1`. -/
lemma card_le_of_modEq {l x : ℕ} (T : Finset ℕ) (hT : T ⊆ Icc 1 x)
    (hc : ∀ n ∈ T, ∀ n' ∈ T, n ≡ n' [MOD l]) : (#T : ℝ) ≤ (x : ℝ) / l + 1 := by
  have hinj : Set.InjOn (fun n => n / l) (T : Set ℕ) := fun n hn n' hn' h => by
    have h1 := Nat.div_add_mod n l
    have h2 := Nat.div_add_mod n' l
    have h3 : n % l = n' % l := hc n hn n' hn'
    simp only at h
    rw [← h1, ← h2, h, h3]
  have hsub : T.image (fun n => n / l) ⊆ range (x / l + 1) := fun q hq => by
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hq
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.1 (hT hn)).2))
  have hcard : #T ≤ x / l + 1 := by
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (card_range _).le
  calc (#T : ℝ) ≤ ((x / l + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (x : ℝ) / l + 1 := by push_cast; gcongr; exact Nat.cast_div_le

/-- The class `n ≡ a [MOD m]` meets the multiples of `e` in `[1, x]` at most
`x * (m, e) / (m * e) + 1` times. -/
lemma card_modEq_dvd_le {m e : ℕ} (hm : 0 < m) (he : 0 < e) (x a : ℕ) :
    (#{n ∈ Icc 1 x | n ≡ a [MOD m] ∧ e ∣ n} : ℝ)
      ≤ (x : ℝ) * (m.gcd e : ℝ) / ((m : ℝ) * e) + 1 := by
  refine (card_le_of_modEq (l := m.lcm e) _ (filter_subset _ _) fun n hn n' hn' => ?_).trans_eq ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hn
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 hn'
    exact Nat.mod_lcm (h1.trans h1'.symm)
      ((Nat.modEq_zero_iff_dvd.2 h2).trans (Nat.modEq_zero_iff_dvd.2 h2').symm)
  · have hg : (0 : ℝ) < m.gcd e := by exact_mod_cast Nat.gcd_pos_of_pos_left e hm
    have h := Nat.gcd_mul_lcm m e
    have h' : (m.gcd e : ℝ) * (m.lcm e : ℝ) = (m : ℝ) * e := by exact_mod_cast h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    rw [← h']
    field_simp

/-- Weighted mean of `G ^ J` over a residue class: main term `x / m` times a
power of `G m`, plus an error `O(√x)`. -/
theorem exists_sum_G_pow_modEq_le (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, ∀ m x a : ℕ, 0 < m →
      ∑ n ∈ Icc 1 x with n ≡ a [MOD m], G n ^ J
        ≤ C * ((x : ℝ) / m * G m ^ A + Real.sqrt x) := by
  set B : ℕ := 4 * 5 ^ J with hBdef
  have hB : ((B : ℕ) : ℝ) = 4 * 5 ^ J := by push_cast [hBdef]; ring
  have hB1 : (1 : ℝ) ≤ B := by rw [hB]; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 5) (by norm_num) (n := J)]
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sum_gcd_le B
  obtain ⟨C₂, hC₂, h₂⟩ := exists_pow_card_primeFactors_le hB1 (ε := 1 / 4) (by norm_num)
  have hsum : Summable fun e : ℕ => (e : ℝ) ^ (-(5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.2 (by norm_num)
  set T := ∑' e : ℕ, (e : ℝ) ^ (-(5 / 4 : ℝ))
  have hT : 0 ≤ T := tsum_nonneg fun e => by positivity
  refine ⟨C₁ + C₂ * T, by positivity, 3 * B, fun m x a hm => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set E := {e ∈ Icc 1 x | Squarefree e}
  -- Expand and swap the sums.
  have hswap : ∑ n ∈ Icc 1 x with n ≡ a [MOD m], G n ^ J
      = ∑ e ∈ E, coeff J e * #{n ∈ Icc 1 x | n ≡ a [MOD m] ∧ e ∣ n} := by
    rw [sum_congr rfl fun n hn => G_pow_eq_sum J
      (by have := (mem_Icc.1 (mem_filter.1 hn).1).1; omega)]
    rw [sum_comm' (t' := E) (s' := fun e => {n ∈ Icc 1 x | n ≡ a [MOD m] ∧ e ∣ n})]
    · refine sum_congr rfl fun e _ => ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
    · intro n e
      simp only [E, mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩
        have := Nat.pos_of_dvd_of_pos h4 (by omega)
        exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨this, (Nat.le_of_dvd (by omega) h4).trans h2⟩, h6⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, by omega⟩, h7⟩
  rw [hswap]
  have hE : ∀ e ∈ E, 0 < e ∧ e ≤ x ∧ Squarefree e := fun e he => by
    simp only [E, mem_filter, mem_Icc] at he
    exact ⟨by omega, he.1.2, he.2⟩
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  -- Termwise bound.
  have hterm : ∀ e ∈ E, coeff J e * #{n ∈ Icc 1 x | n ≡ a [MOD m] ∧ e ∣ n}
      ≤ (x : ℝ) / m * ((B : ℝ) ^ #e.primeFactors * G e * (m.gcd e : ℝ) / (e : ℝ) ^ 2)
        + C₂ * Real.sqrt x * (e : ℝ) ^ (-(5 / 4 : ℝ)) := by
    intro e he
    obtain ⟨he0, hex, hsq⟩ := hE e he
    have he' : (0 : ℝ) < e := by exact_mod_cast he0
    have hc := coeff_le J hsq
    rw [← hB] at hc
    have hcn := coeff_nonneg J e
    have hω : (0 : ℝ) ≤ (B : ℝ) ^ #e.primeFactors := by positivity
    have hg : (0 : ℝ) ≤ m.gcd e := Nat.cast_nonneg _
    refine (mul_le_mul_of_nonneg_left (card_modEq_dvd_le hm he0 x a) hcn).trans ?_
    rw [mul_add, mul_one]
    gcongr ?_ + ?_
    · calc coeff J e * ((x : ℝ) * (m.gcd e : ℝ) / ((m : ℝ) * e))
          ≤ (B : ℝ) ^ #e.primeFactors / e * ((x : ℝ) * (m.gcd e : ℝ) / ((m : ℝ) * e)) := by
            gcongr
        _ ≤ (B : ℝ) ^ #e.primeFactors / e * ((x : ℝ) * (m.gcd e : ℝ) / ((m : ℝ) * e)) * G e :=
            le_mul_of_one_le_right (by positivity) (one_le_G e)
        _ = _ := by field_simp
    · calc coeff J e ≤ (B : ℝ) ^ #e.primeFactors / e := hc
        _ ≤ C₂ * (e : ℝ) ^ (1 / 4 : ℝ) / e := by gcongr; exact h₂ e he0
        _ = C₂ * ((e : ℝ) ^ (1 / 2 : ℝ) * (e : ℝ) ^ (-(5 / 4 : ℝ))) := by
            rw [← Real.rpow_add he', mul_div_assoc, ← Real.rpow_sub_one he'.ne']
            norm_num
        _ ≤ C₂ * (Real.sqrt x * (e : ℝ) ^ (-(5 / 4 : ℝ))) := by
            gcongr
            rw [← Real.sqrt_eq_rpow]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hex)
        _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hmain := h₁ m hm E fun e he => (hE e he).2.2
  have hrest : ∑ e ∈ E, (e : ℝ) ^ (-(5 / 4 : ℝ)) ≤ T :=
    hsum.sum_le_tsum _ fun e _ => by positivity
  have hGm : 0 ≤ G m ^ (3 * B) := pow_nonneg (G_nonneg m) _
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hxm : 0 ≤ (x : ℝ) / m := by positivity
  calc (x : ℝ) / m * ∑ e ∈ E, (B : ℝ) ^ #e.primeFactors * G e * (m.gcd e : ℝ) / (e : ℝ) ^ 2
        + C₂ * Real.sqrt x * ∑ e ∈ E, (e : ℝ) ^ (-(5 / 4 : ℝ))
      ≤ (x : ℝ) / m * (C₁ * G m ^ (3 * B)) + C₂ * Real.sqrt x * T := by gcongr
    _ ≤ (C₁ + C₂ * T) * ((x : ℝ) / m * G m ^ (3 * B) + Real.sqrt x) := by
        nlinarith [mul_nonneg (mul_nonneg hC₂.le hT) (mul_nonneg hxm hGm),
          mul_nonneg hC₁.le hsx]

end Young
