/- Source: codex-young-cutoff, SixWidths.lean. -/
import Young.A11
import Young.Smaller

/-! Use the six product construction for the widths in Young.A11.
The induction keeps the factor 130 in the exponent of the next bit limit. -/

open ButsonTowers.ShortIntervalBound
namespace Young.A11

theorem six_bits (j : ℕ) : 130 * (tower j + 10) ≤ Explicit.bits (j+4) := by
  induction j with
  | zero =>
    apply le_trans _ (Explicit.lower_bits 4)
    change 130 * (2 + 10) ≤ 2^(10*2^4+1)
    decide
  | succ j ih =>
    have h : tower j + 10 ≤ Explicit.bits (j+4) / 130 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 130)).mpr (by rw [mul_comm]; exact ih)
    change 130 * (tower (j+1) + 10) ≤ 2^(Explicit.bits (j+4) / 130)
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    have ht := level_le (j+1)
    rw [pow_add, show (2:ℕ)^10 = 1024 by decide]
    change 130 * (tower (j+1) + 10) ≤ tower (j+1) * 1024
    omega

theorem widths_of_six (six : Explicit.SixProducts) (x : ℕ) :
    WidthsThrough x (4644945 * 11^logStar (x:ℝ)) := by
  intro m hm mx
  let j := logStar (x:ℝ)
  have xt : x ≤ tower j := by exact_mod_cast le_tower_logStar (x:ℝ)
  have t := six_bits j
  have mb : m < 2^(Explicit.bits (j+4)) :=
    lt_of_le_of_lt (by omega : m ≤ Explicit.bits (j+4)) Nat.lt_two_pow_self
  have cost : Explicit.G (j+4) ≤ 4644945 * 11^j :=
    (Explicit.cost_growth j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j))
  obtain ⟨v,_,eq,s,col⟩ := Explicit.allExact six (j+4) m hm mb
  exact ⟨v,le_trans (by omega : v ≤ Explicit.G (j+4)) cost,certificateWidth s col⟩

theorem density_six (six : Explicit.SixProducts)
    (analytic : AnalyticEstimates) : PositiveDensity :=
  density_of_widths (widths_of_six six) analytic

theorem density_six_of_relative (six : Explicit.SixProducts)
    (linear : LinearForms) (relative : RelativeCounts) (weighted : Sieve.WeightedSieves) :
    PositiveDensity :=
  density_six six (analytic_of_relative linear relative weighted)

end Young.A11
