/- Source: claude-review-four, Young/FD/SiegelPiece.lean. -/
import WithBV.FD.TeraSlot
import WithBV.Siegel
import WithBV.Four.CMMainT

/-!
# The Siegel correction of Teravainen's model

`cramer w = C_w` on the positive integers. A level `w` Siegel zero has
`beta <= 1 - c w^(-eps)` once `w` is large: for `chi != 1` by Siegel's
theorem (`Young.Analytic.siegelZeroFree`, claude-lean-analytic), and for
`chi = 1` (then the modulus is `1` and `L = zeta`) because `zeta` has no
zero near `1`. So `|Lambda~_w - C_w| <= C_w(n) n^(-c w^(-eps))`.
-/

open Finset Real Filter

namespace Young.FD
open Young.Review Review.Lemma1

theorem cramer_eq_Cz (w : ℝ) (n : ℕ) : cramer w n = Cz w n := by
  unfold cramer Cz Pw
  have hprim : primorial ⌊w⌋₊ = ∏ p ∈ (range (⌊w⌋₊ + 1)).filter Nat.Prime, p := rfl
  by_cases hc : Nat.Coprime n (primorial ⌊w⌋₊)
  · rw [if_pos hc]
    have nd : ∀ p ∈ (range (⌊w⌋₊ + 1)).filter Nat.Prime, ¬ p ∣ n := by
      intro p hp hd
      have pp := (mem_filter.mp hp).2
      have : p ∣ primorial ⌊w⌋₊ := by
        rw [hprim]; exact dvd_prod_of_mem _ hp
      have h1 : p ∣ Nat.gcd n (primorial ⌊w⌋₊) := Nat.dvd_gcd hd this
      rw [Nat.Coprime.gcd_eq_one hc] at h1
      exact pp.not_dvd_one h1
    rw [prod_congr rfl fun p hp => if_neg (nd p hp), hprim,
      totient_prod_primes _ fun p hp => (mem_filter.mp hp).2]
    push_cast
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have pp := (mem_filter.mp hp).2
    have : (1:ℝ) < p := by exact_mod_cast pp.one_lt
    rw [Nat.cast_sub pp.one_lt.le]; push_cast
    field_simp
  · rw [if_neg hc]
    obtain ⟨p, pp, hpn, hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem : p ∈ (range (⌊w⌋₊ + 1)).filter Nat.Prime := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, pp⟩
      have := pp.dvd_primorial_iff.mp hpP
      omega
    exact (prod_eq_zero (f := fun l : ℕ => if l ∣ n then (0:ℝ) else (1 - 1 / (l:ℝ))⁻¹) hmem (if_pos hpn)).symm

/-- A level `w` Siegel zero is at distance `>= c w^(-eps)` from `1`, for large `w`. -/
theorem siegel_gap (c0 : ℝ) (hc0 : 0 < c0) (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∃ w0 : ℝ, ∀ w ≥ w0, ∀ s : SiegelZero c0 w, s.β ≤ 1 - c * w ^ (-ε) := by
  obtain ⟨c, hc, hsz⟩ := Young.Analytic.siegelZeroFree ε hε
  obtain ⟨δ, hδ, hζ⟩ := Metric.eventually_nhds_iff.mp riemannZeta_eventually_ne_zero_nhds_one
  refine ⟨c, hc, max 3 (exp (2 * c0 / δ)), fun w hw s => ?_⟩
  have w3 : 3 ≤ w := le_trans (le_max_left _ _) hw
  have lw : 2 * c0 / δ ≤ log w := by
    have := le_trans (le_max_right _ _) hw
    have := log_le_log (exp_pos _) this
    rwa [log_exp] at this
  have lw0 : 0 < log w := log_pos (by linarith)
  have close : c0 / log w < δ := by
    rw [div_lt_iff₀ lw0]
    have : 2 * c0 ≤ δ * log w := by
      rw [div_le_iff₀ hδ] at lw; linarith
    linarith
  obtain ⟨q, nz, χ, prim, real, qw, β, hβ, zero⟩ := s
  show β ≤ 1 - c * w ^ (-ε)
  by_cases hχ : χ = 1
  · exfalso
    have hq : q = 1 := by
      have h1 : χ.conductor = 1 := by rw [hχ]; exact DirichletCharacter.conductor_one
      rw [DirichletCharacter.IsPrimitive] at prim
      omega
    subst hq
    rw [DirichletCharacter.LFunction_modOne_eq] at zero
    by_cases h1 : 1 ≤ β
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h1) zero
    · apply hζ (y := (β:ℂ)) _ zero
      rw [Complex.dist_eq, show (β:ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  · by_contra hgt
    push_neg at hgt
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have : w ^ (-ε) ≤ (q:ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) qw (by linarith)
    exact hsz q χ real hχ β (by nlinarith) zero

/-- The Siegel correction is small. -/
theorem siegel_diff (c0 w η : ℝ) (hη : 0 ≤ η) (hgap : ∀ s : SiegelZero c0 w, s.β ≤ 1 - η)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖siegelModel c0 w n - (cramer w n : ℂ)‖ ≤ cramer w n * (n:ℝ) ^ (-η) := by
  have cr0 : 0 ≤ cramer w n := by
    unfold cramer; split_ifs
    · positivity
    · exact le_refl 0
  unfold siegelModel
  split_ifs with h
  · set s := h.some
    have e : (cramer w n : ℂ) * (1 - s.χ (n : ZMod s.q) * (n : ℂ) ^ ((s.β : ℂ) - 1)) -
        (cramer w n : ℂ) = -((cramer w n : ℂ) * (s.χ (n : ZMod s.q) * (n : ℂ) ^ ((s.β : ℂ) - 1))) := by
      ring
    rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg cr0]
    refine mul_le_mul_of_nonneg_left ?_ cr0
    have hn0 : 0 < n := by omega
    rw [Complex.norm_natCast_cpow_of_pos hn0]
    have hχ := DirichletCharacter.norm_le_one s.χ (n : ZMod s.q)
    have hre : ((s.β : ℂ) - 1).re = s.β - 1 := by simp
    rw [hre]
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (n:ℝ) ^ (s.β - 1) ≤ (n:ℝ) ^ (-η) :=
      Real.rpow_le_rpow_of_exponent_le n1 (by linarith [hgap s])
    calc ‖s.χ (n : ZMod s.q)‖ * (n:ℝ) ^ (s.β - 1) ≤ 1 * (n:ℝ) ^ (s.β - 1) :=
          mul_le_mul_of_nonneg_right hχ (by positivity)
      _ ≤ (n:ℝ) ^ (-η) := by rw [one_mul]; exact hp
  · rw [sub_self, norm_zero]; positivity

end Young.FD
