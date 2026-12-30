/- Source: claude-young-review, Review/Lemma1/Slots.lean. -/
import WithBV.Review.Lemma1.Siegel
import WithBV.Review.Lemma1.MainT
import WithBV.Review.Lemma1.EulerProd
import WithBV.Review.Almost.MainTerm

/-!
# The slot functions

* `cramer w n` is the product of the local weights `gp p true n` over the primes
  `p <= w`, and `C_z(n)` the product over `p <= z` (for `n >= 1`).
* `siegel_diff`: `|Lambda~_w(n) - Lambda_w(n)| <= Lambda_w(n) n^(-c w^(-eps))`.
* `cramer_le`: `Lambda_w <= e (1 + log w)^3`.
-/

open Finset Real

namespace Review.Lemma1

open Review.Almost

theorem primes_eq (R : ℕ) : (range (R + 1)).filter Nat.Prime = primesIn 2 R := by
  ext p; simp only [primesIn, mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.two_le, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩

theorem cramer_eq (w : ℝ) (n : ℕ) :
    cramer w n = ∏ p ∈ primesIn 2 ⌊w⌋₊, gp p true (n : ℤ) := by
  unfold cramer Pw primorial
  rw [primes_eq]
  set s := primesIn 2 ⌊w⌋₊
  have hs : ∀ p ∈ s, p.Prime := fun p hp => (mem_filter.mp hp).2
  rw [totient_prod_primes s hs]
  have hp1 : ∀ p ∈ s, (1 : ℝ) < p := fun p hp => by exact_mod_cast (hs p hp).one_lt
  by_cases hc : Nat.Coprime n (∏ p ∈ s, p)
  · rw [if_pos hc]
    have nd : ∀ p ∈ s, ¬ (p : ℤ) ∣ n := by
      intro p hp hd
      have : p ∣ n := by exact_mod_cast hd
      have := Nat.Coprime.coprime_dvd_right (dvd_prod_of_mem _ hp) hc
      exact (hs p hp).one_lt.ne' (Nat.Coprime.eq_one_of_dvd this.symm (by assumption))
    rw [show ∏ p ∈ s, gp p true (n : ℤ) = ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ from
      prod_congr rfl fun p hp => by simp [gp, nd p hp]]
    rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have := hp1 p hp
    rw [Nat.cast_sub (hs p hp).one_lt.le, Nat.cast_one]
    field_simp
  · rw [if_neg hc]
    obtain ⟨p, hp, hpn⟩ : ∃ p ∈ s, p ∣ n := by
      by_contra h
      push Not at h
      apply hc
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_comm.mp ((hs p hp).coprime_iff_not_dvd.mpr (h p hp)))
    symm
    apply prod_eq_zero hp
    unfold gp; rw [if_pos rfl, if_pos (by exact_mod_cast hpn)]

theorem Cz_eq_gp (z R : ℕ) (hzR : z ≤ R) (n : ℕ) :
    Cz z n = ∏ p ∈ primesIn 2 R, gp p (decide (p ≤ z)) (n : ℤ) := by
  unfold Cz
  rw [primes_eq]
  have sub : primesIn 2 z ⊆ primesIn 2 R := by
    intro p hp; simp only [primesIn, mem_filter, mem_Icc] at hp ⊢; exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  rw [← prod_subset sub (fun p hp hnot => by
    simp only [primesIn, mem_filter, mem_Icc] at hp hnot
    have : ¬ p ≤ z := fun h => hnot ⟨⟨hp.1.1, h⟩, hp.2⟩
    simp [gp, this])]
  refine prod_congr rfl fun p hp => ?_
  have hpz : p ≤ z := (mem_Icc.mp (mem_filter.mp hp).1).2
  unfold gp
  simp only [hpz, decide_true, if_true]
  by_cases hd : p ∣ n
  · rw [if_pos hd, if_pos (by exact_mod_cast hd)]
  · rw [if_neg hd, if_neg (by exact_mod_cast hd)]

theorem cramer_nonneg (w : ℝ) (n : ℕ) : 0 ≤ cramer w n := by
  unfold cramer; split_ifs <;> positivity

theorem gp_nonneg (p : ℕ) (hp : 1 ≤ p) (on : Bool) (n : ℤ) : 0 ≤ gp p on n := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  unfold gp; split_ifs
  · norm_num
  · exact inv_nonneg.mpr h
  · norm_num

/-- `Lambda_w <= e (1 + log w)^3` for `w >= 3`. -/
theorem cramer_le (w : ℝ) (hw : 3 ≤ w) (n : ℕ) :
    cramer w n ≤ Real.exp 1 * (1 + Real.log ⌊w⌋₊) ^ 3 := by
  rw [cramer_eq]
  have h3 : 3 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have ep := EP.euler_prod_le h3
  unfold EP.primesTo at ep
  rw [primes_eq] at ep
  refine le_trans ?_ ep
  refine prod_le_prod₀ (fun p hp => gp_nonneg p (mem_filter.mp hp).2.one_lt.le _ _) fun p hp => ?_
  have : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  have h0 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; exact this
  unfold gp; simp only [if_true]
  split_ifs
  · exact (inv_pos.mpr h0).le
  · rfl

/-- The Siegel correction is small. -/
theorem siegel_diff (sz : SiegelZeroFree) (c0 : ℝ) (hc0 : 0 < c0) (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ w0 : ℝ, ∀ w ≥ w0, ∀ n : ℕ, 1 ≤ n →
      ‖siegelModel c0 w n - (cramer w n : ℂ)‖ ≤ cramer w n * (n : ℝ) ^ (-(c * w ^ (-ε))) := by
  obtain ⟨c, hc, w0, hw0⟩ := siegel_beta sz c0 hc0 ε hε
  refine ⟨c, hc, w0, fun w hw n hn => ?_⟩
  have cr := cramer_nonneg w n
  unfold siegelModel
  split_ifs with h
  · set s := h.some
    haveI := s.nz
    have hb := hw0 w hw s
    rw [show (cramer w n : ℂ) * (1 - s.χ (n : ZMod s.q) * (n : ℂ) ^ ((s.β : ℂ) - 1)) - cramer w n =
      -((cramer w n : ℂ) * (s.χ (n : ZMod s.q) * (n : ℂ) ^ ((s.β : ℂ) - 1))) by ring]
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg cr,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    have hχ := DirichletCharacter.norm_le_one s.χ (n : ZMod s.q)
    have re : ((s.β : ℂ) - 1).re = s.β - 1 := by simp
    rw [re]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have mono : (n : ℝ) ^ (s.β - 1) ≤ (n : ℝ) ^ (-(c * w ^ (-ε))) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have np : 0 ≤ (n : ℝ) ^ (s.β - 1) := by positivity
    calc cramer w n * (‖s.χ (n : ZMod s.q)‖ * (n : ℝ) ^ (s.β - 1))
        ≤ cramer w n * (1 * (n : ℝ) ^ (s.β - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ np) cr
      _ ≤ cramer w n * (n : ℝ) ^ (-(c * w ^ (-ε))) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left mono cr
  · simp only [sub_self, norm_zero]; positivity

end Review.Lemma1
