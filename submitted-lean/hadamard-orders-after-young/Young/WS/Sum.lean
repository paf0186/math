/- Source: claude-review-base, Sum.lean. -/
import Young.WS.Expand
import Young.WeightedMean

/-! Young 2612.08633, Lemma 5.2: summing the per-divisor counts. -/

open Finset
namespace Young.Sieve

/-- Points of `[X, X+R]` pairwise congruent modulo `l` number at most `R/l + 1`. -/
lemma card_class_le {l X R : ℕ} (hl : 0 < l) (T : Finset ℕ)
    (inside : ∀ x ∈ T, X ≤ x ∧ x ≤ X + R) (cong : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD l]) :
    T.card ≤ R/l + 1 := by
  rcases T.eq_empty_or_nonempty with h | ne
  · subst h; simp
  set x0 := T.min' ne
  have x0T := T.min'_mem ne
  have x0le : ∀ x ∈ T, x0 ≤ x := fun x hx => T.min'_le x hx
  have rep : ∀ x ∈ T, x = x0 + l*((x - x0)/l) := by
    intro x hx
    have dv : l ∣ x - x0 := (Nat.modEq_iff_dvd' (x0le x hx)).mp (cong x0 x0T x hx)
    rw [Nat.mul_div_cancel' dv]; have := x0le x hx; omega
  have inj : Set.InjOn (fun x => (x - x0)/l) T := by
    intro x hx y hy e
    rw [rep x hx, rep y hy]; simp only at e; rw [e]
  have X0 : X ≤ x0 := (inside x0 x0T).1
  have sub : T.image (fun x => (x - x0)/l) ⊆ range (R/l + 1) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_))
    have := (inside x hx).2; omega
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans (card_range _).le

/-- `R / lcm(M,e) ≤ R (M,e) / (M e)`. -/
lemma div_lcm_le (R M e : ℕ) (hM : 0 < M) (he : 0 < e) :
    ((R / M.lcm e : ℕ) : ℝ) ≤ (R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) := by
  have h' : (M.gcd e : ℝ) * (M.lcm e : ℝ) = (M : ℝ) * e := by exact_mod_cast Nat.gcd_mul_lcm M e
  have hg : (0 : ℝ) < M.gcd e := by exact_mod_cast Nat.gcd_pos_of_pos_left e hM
  have hl : (0 : ℝ) < M.lcm e := by exact_mod_cast Nat.lcm_pos hM he
  rw [← h']
  calc ((R / M.lcm e : ℕ) : ℝ) ≤ (R:ℝ) / (M.lcm e) := Nat.cast_div_le
    _ = _ := by field_simp

/-- Lemma 5.2 in abstract form: from a bound for each class `x ≡ z (mod e)`,
`e ≤ E` squarefree, the weighted sum is at most a main term, a term `E`
from the classes, and the large-divisor tail. -/
theorem weighted_sum (J : ℕ) : ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧
    ∀ (S : Finset ℕ) (z M E R Dmax : ℕ) (Q : ℝ), 0 < M → 0 < E → 0 ≤ Q →
    (∀ x ∈ S, dist' x z ≤ Dmax) → 0 < Dmax → (S.card : ℝ) ≤ (R:ℝ)/M + 1 →
    (∀ e ∈ Icc 1 E, Squarefree e →
      (#{x ∈ S | x ≡ z [MOD e]} : ℝ) ≤ Q * ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) * G e ^ 3) →
    ∑ x ∈ S, G (dist' x z) ^ J
      ≤ 1 + C * Q * ((R:ℝ)/M * G M ^ k + E) + C * ((R:ℝ)/M + 1) * (Dmax:ℝ)^(1/4:ℝ) / E := by
  set B : ℕ := 4*5^J with hB
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sum_gcd_le (27*B)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_pow_card_primeFactors_le (B := (27*B : ℝ)) (by
    have : (1:ℝ) ≤ B := by rw [hB]; push_cast; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 5) (by norm_num) (n := J)]
    linarith) (ε := 1) (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_pow_card_primeFactors_le (B := (1 + 4*5^J : ℝ)) (by
    nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 5) (by norm_num) (n := J)]) (ε := 1/4) (by norm_num)
  refine ⟨C₁ + C₂ + C₃ + 1, 3*(27*B), by positivity, ?_⟩
  intro S z M E R Dmax Q hM hE hQ hD Dpos cardS count
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hE' : (0:ℝ) < E := by exact_mod_cast hE
  have Gm1 : 1 ≤ G M := one_le_G M
  have exp := expand_le J S z hE
  -- per-divisor terms
  have term : ∀ e ∈ (Icc 1 E).filter Squarefree,
      coeff J e * (#{x ∈ S | x ≡ z [MOD e]} : ℝ)
        ≤ Q * ((R:ℝ)/M * (((27*B : ℕ) : ℝ) ^ #e.primeFactors * G e * (M.gcd e : ℝ) / (e:ℝ)^2)
            + C₂) := by
    intro e he
    obtain ⟨he1, sq⟩ := mem_filter.mp he
    have e0 : 0 < e := (mem_Icc.mp he1).1
    have e0' : (0:ℝ) < e := by exact_mod_cast e0
    have c := count e he1 sq
    have cle := coeff_le J sq
    have cn := coeff_nonneg J e
    have G3 : G e ^ 3 ≤ (27 : ℝ) ^ #e.primeFactors := by
      calc G e ^ 3 ≤ ((3:ℝ) ^ #e.primeFactors) ^ 3 := pow_le_pow_left₀ (G_nonneg e) (G_le_three_pow e) 3
        _ = (27 : ℝ) ^ #e.primeFactors := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have base : coeff J e * G e ^ 3 ≤ ((27*B : ℕ) : ℝ) ^ #e.primeFactors / e := by
      calc coeff J e * G e ^ 3 ≤ ((4*5^J : ℝ) ^ #e.primeFactors / e) * (27 : ℝ) ^ #e.primeFactors :=
            mul_le_mul cle G3 (pow_nonneg (G_nonneg e) 3) (by positivity)
        _ = _ := by
          rw [hB, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_pow]
          push_cast; ring
    have small2 : ((27*B : ℕ) : ℝ) ^ #e.primeFactors / e ≤ C₂ := by
      have := h₂ e e0
      rw [Real.rpow_one] at this
      rw [div_le_iff₀ e0']; push_cast; linarith
    calc coeff J e * (#{x ∈ S | x ≡ z [MOD e]} : ℝ)
        ≤ coeff J e * (Q * ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) * G e ^ 3) :=
          mul_le_mul_of_nonneg_left c cn
      _ = Q * ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) * (coeff J e * G e ^ 3) := by ring
      _ ≤ Q * ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) * (((27*B : ℕ) : ℝ) ^ #e.primeFactors / e) :=
          mul_le_mul_of_nonneg_left base (by positivity)
      _ = Q * ((R:ℝ)/M * (((27*B : ℕ) : ℝ) ^ #e.primeFactors * (M.gcd e : ℝ) / (e:ℝ)^2)
            + ((27*B : ℕ) : ℝ) ^ #e.primeFactors / e) := by field_simp
      _ ≤ Q * ((R:ℝ)/M * (((27*B : ℕ) : ℝ) ^ #e.primeFactors * G e * (M.gcd e : ℝ) / (e:ℝ)^2)
            + C₂) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) (one_le_G e)
  have sumterm := sum_le_sum term
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const] at sumterm
  have gcdsum := h₁ M hM ((Icc 1 E).filter Squarefree) (fun e he => (mem_filter.mp he).2)
  have cardE : ((Icc 1 E).filter Squarefree).card ≤ E := by
    calc _ ≤ (Icc 1 E).card := card_filter_le _ _
      _ = E := by simp
  have cardE' : (((Icc 1 E).filter Squarefree).card : ℝ) ≤ E := by exact_mod_cast cardE
  -- tail
  have tailx : ∀ x ∈ S, (1 + 4*5^J : ℝ) ^ #(dist' x z).primeFactors / E
      ≤ C₃ * (Dmax:ℝ)^(1/4:ℝ) / E := by
    intro x hx
    refine div_le_div_of_nonneg_right ?_ hE'.le
    rcases Nat.eq_zero_or_pos (dist' x z) with h0 | hpos
    · rw [h0]; simp
      have : (1:ℝ) ≤ (Dmax:ℝ)^(1/4:ℝ) := Real.one_le_rpow (by exact_mod_cast Dpos) (by norm_num)
      have hc3 := h₃ 1 one_pos
      simp at hc3
      nlinarith
    · refine (h₃ _ hpos).trans ?_
      gcongr
      exact_mod_cast hD x hx
  have tailS := sum_le_sum tailx
  rw [sum_const, nsmul_eq_mul] at tailS
  have Dq : (0:ℝ) ≤ (Dmax:ℝ)^(1/4:ℝ) := by positivity
  have tailS' : (S.card:ℝ) * (C₃ * (Dmax:ℝ)^(1/4:ℝ) / E)
      ≤ ((R:ℝ)/M + 1) * (C₃ * (Dmax:ℝ)^(1/4:ℝ) / E) :=
    mul_le_mul_of_nonneg_right cardS (by positivity)
  have GMk : 0 ≤ G M ^ (3*(27*B)) := by positivity
  have RM : 0 ≤ (R:ℝ)/M := by positivity
  -- combine
  have main : Q * ((R:ℝ)/M * ∑ e ∈ Icc 1 E with Squarefree e,
        ((27*B : ℕ) : ℝ) ^ #e.primeFactors * G e * (M.gcd e : ℝ) / (e:ℝ)^2
        + ((Icc 1 E).filter Squarefree).card • C₂)
      ≤ (C₁ + C₂ + C₃ + 1) * Q * ((R:ℝ)/M * G M ^ (3*(27*B)) + E) := by
    rw [nsmul_eq_mul]
    have a1 : (R:ℝ)/M * ∑ e ∈ Icc 1 E with Squarefree e,
        ((27*B : ℕ) : ℝ) ^ #e.primeFactors * G e * (M.gcd e : ℝ) / (e:ℝ)^2
        ≤ (R:ℝ)/M * (C₁ * G M ^ (3*(27*B))) := mul_le_mul_of_nonneg_left (by exact_mod_cast gcdsum) RM
    have a2 : (((Icc 1 E).filter Squarefree).card : ℝ) * C₂ ≤ E * C₂ :=
      mul_le_mul_of_nonneg_right cardE' hC₂.le
    have : (R:ℝ)/M * (C₁ * G M ^ (3*(27*B))) + E * C₂
        ≤ (C₁ + C₂ + C₃ + 1) * ((R:ℝ)/M * G M ^ (3*(27*B)) + E) := by
      nlinarith [mul_nonneg RM GMk, mul_nonneg (add_nonneg hC₂.le (add_nonneg hC₃.le zero_le_one)) (mul_nonneg RM GMk),
        mul_nonneg (add_nonneg hC₁.le (add_nonneg hC₃.le zero_le_one)) hE'.le]
    calc _ ≤ Q * ((R:ℝ)/M * (C₁ * G M ^ (3*(27*B))) + E * C₂) :=
          mul_le_mul_of_nonneg_left (add_le_add a1 a2) hQ
      _ ≤ Q * ((C₁ + C₂ + C₃ + 1) * ((R:ℝ)/M * G M ^ (3*(27*B)) + E)) :=
          mul_le_mul_of_nonneg_left this hQ
      _ = _ := by ring
  have tailC : ((R:ℝ)/M + 1) * (C₃ * (Dmax:ℝ)^(1/4:ℝ) / E)
      ≤ (C₁ + C₂ + C₃ + 1) * ((R:ℝ)/M + 1) * (Dmax:ℝ)^(1/4:ℝ) / E := by
    have nn : 0 ≤ ((R:ℝ)/M + 1) * (Dmax:ℝ)^(1/4:ℝ) / E := by positivity
    have e1 : ((R:ℝ)/M + 1) * (C₃ * (Dmax:ℝ)^(1/4:ℝ) / E)
        = C₃ * (((R:ℝ)/M + 1) * (Dmax:ℝ)^(1/4:ℝ) / E) := by ring
    have e2 : (C₁ + C₂ + C₃ + 1) * ((R:ℝ)/M + 1) * (Dmax:ℝ)^(1/4:ℝ) / E
        = (C₁ + C₂ + C₃ + 1) * (((R:ℝ)/M + 1) * (Dmax:ℝ)^(1/4:ℝ) / E) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) nn
  linarith

end Young.Sieve
