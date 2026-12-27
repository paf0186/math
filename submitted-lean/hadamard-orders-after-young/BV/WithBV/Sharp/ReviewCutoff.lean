/- Source: claude-review-cutoff, ReviewCutoff.lean.
   Recover the original bounds from the stronger estimates of codex-young-two. -/
import WithBV.Sharp.SharpUniform

namespace ReviewCutoff

open Young.Explicit Young.Explicit3

theorem uniform_of_published_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^29393 ≤ D x := by
  apply le_trans _ (Young.Published.uniform_weak bmor helfgott x hx)
  exact div_le_div_of_nonneg_left (by linarith) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by decide))

theorem cutoff_of_published_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : tower 29996 ≤ x) : x / 3264000000 < D x := by
  apply Young.Published.cutoff_weak bmor helfgott x
  apply le_trans _ hx
  unfold tower
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem uniform_of_published (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^29393 ≤ D x :=
  uniform_of_published_weak bmor (helfgottWeak_of_main helfgott) x hx

theorem cutoff_of_published (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : tower 29996 ≤ x) : x / 3264000000 < D x :=
  cutoff_of_published_weak bmor (helfgottWeak_of_main helfgott) x hx

end ReviewCutoff
