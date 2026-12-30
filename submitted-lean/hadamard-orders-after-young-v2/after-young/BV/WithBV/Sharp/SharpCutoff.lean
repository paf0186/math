/- Source: codex-young-two, GolayProof, SharpCutoff.lean. -/
import WithBV.Sharp.SharpLevels
import WithBV.Sharp.MeshProgressions

/-! Apply the prime windows of MeshProgressions to the cheaper packets. -/

open Young.Explicit Young.Explicit3
open ReviewCutoff (BMORTheorem12 specializeBMOR D)
open ButsonTowers.ShortIntervalBound hiding tower
open ButsonTowers.ShortIntervalLengths

namespace Young.Published

theorem cutoff_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : tower 1769 ≤ x) : x / 3264000000 < D x := by
  have b := specializeBMOR bmor
  rcases le_total (tower 2184) x with h|h
  · exact MeshBound.cutoffWith_weak (k := 2090) (by decide) (by decide) (packets bmor)
      b helfgott x h
  have xp := lt_of_lt_of_le (by unfold tower; positivity : 0 < tower 1769) hx
  apply cutoff_pos x xp
  intro y lo hi
  have bound := Balanced.below_cap (hi.trans h) (by rw [Balanced.topIndex_eq]; decide)
  have input := MeshProgressions.windows_weak b helfgott (k := 1675) (K := 2090) (m := 1769)
    (by decide) (by decide) (by decide) (by decide)
    ((div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2000)).trans lo) bound
  have widths : WidthsThrough ⌊y⌋₊ 2090 := by
    intro n hn hn'
    have le := (Nat.cast_le.mpr hn').trans (Nat.floor_le (show 0 ≤ y by linarith))
    have lim : n < 2^Balanced.cap := by exact_mod_cast le.trans_lt bound
    obtain ⟨v,_,eq,s,col⟩ := packets bmor n hn lim
    exact ⟨v,by omega,certificateWidth s col⟩
  obtain ⟨S,A,W,hS,rest⟩ := Two.retained_at (D := 10^13) (few bmor) (short bmor)
    input (by norm_num) widths
  exact ⟨S,A,W,by norm_num at hS ⊢; exact hS,rest⟩

theorem uniform_exact_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^2091 ≤ D x :=
  MeshBound.uniformWith (m := 1769) (by rw [Balanced.topIndex_eq]; decide) (by decide)
    (packets bmor) (cutoff_weak bmor helfgott) x hx

/-- Both bounds from golay.tex using the two minor arc estimates. -/
theorem golay_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak) :
    (∀ x : ℝ, 1 ≤ x → x / 2^2285 ≤ D x) ∧
    (∀ x : ℝ, tower 1800 ≤ x → x / 3264000000 < D x) := by
  constructor
  · intro x hx
    apply le_trans _ (uniform_exact_weak bmor helfgott x hx)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide))
  · intro x hx
    apply cutoff_weak bmor helfgott x
    apply le_trans _ hx
    unfold tower
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem cutoff (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : tower 1769 ≤ x) : x / 3264000000 < D x :=
  cutoff_weak bmor (helfgottWeak_of_main helfgott) x hx

theorem uniform_exact (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^2091 ≤ D x :=
  uniform_exact_weak bmor (helfgottWeak_of_main helfgott) x hx

theorem golay (bmor : BMORTheorem12) (helfgott : HelfgottMain) :
    (∀ x : ℝ, 1 ≤ x → x / 2^2285 ≤ D x) ∧
    (∀ x : ℝ, tower 1800 ≤ x → x / 3264000000 < D x) :=
  golay_weak bmor (helfgottWeak_of_main helfgott)

end Young.Published
