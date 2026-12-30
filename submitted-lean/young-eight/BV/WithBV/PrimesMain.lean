/- Source: claude-review-primes, Young/PrimesMain.lean and Young/PrimesAssembly.lean.
   This specialization uses the original matrix-width hypothesis. -/
import WithBV.PrimesTransfer
import WithBV.PrimesSieve

open Finset Filter
namespace Young.PrimesReview
open scoped Classical
open Young.Results ButsonTowers.ShortIntervalLengths

def matrixAt (n r k : ℕ) : Prop := ∃ b, R (8*n) b ∧ ¬16 ∣ b ∧ b*2^k ≤ 8*r

theorem matrixAt_mono : Increases matrixAt := by
  rintro n r s k hrs ⟨b, rb, b16, fit⟩
  exact ⟨b, rb, b16, by omega⟩

theorem matrixAt_rare (width : AlmostWidth) : RareFailures matrixAt := by
  intro C ε ep
  filter_upwards [width ε ep, eventually_ge_atTop 1] with X hX X1 x Xx _ J fit
  set k := Tuples.scale C x
  refine le_trans ?_ hX
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, hb⟩ := mem_filter.mp hn
  obtain ⟨_, on, ng⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hn, on, ?_⟩
  rintro ⟨b, rb, _, b16, bb⟩
  apply ng
  refine ⟨b, rb, b16, ?_⟩
  have X1' : (1:ℝ) ≤ X := by exact_mod_cast X1
  have lX : Real.log X ≤ Real.log x := Real.log_le_log (by linarith) (by exact_mod_cast Xx)
  have l0 : 0 ≤ Real.log X := Real.log_nonneg X1'
  have r9 : Real.log X ^ (9/10:ℝ) ≤ Real.log x ^ (9/10:ℝ) :=
    Real.rpow_le_rpow l0 lX (by norm_num)
  have ex : Real.exp (Real.log X ^ (9/10:ℝ)) ^ 2 ≤ Real.exp (Real.log x ^ (9/10:ℝ)) ^ 2 := by
    gcongr
  have : (b:ℝ) * 2^k ≤ 8 * 2^J := by
    calc (b:ℝ) * 2^k ≤ 200 * Real.exp (Real.log X ^ (9/10:ℝ)) ^ 2 * 2^k := by gcongr
      _ ≤ 200 * Real.exp (Real.log x ^ (9/10:ℝ)) ^ 2 * 2^k := by gcongr
      _ ≤ _ := fit
  exact_mod_cast this

theorem shiftedCounts_of_inputs {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (sw : SiegelWalfisz) (bv : BVPi) (width : AlmostWidth) : ShiftedCounts := by
  obtain ⟨C, w⟩ := Tuples.widths_scale smooth
  intro ε ep
  filter_upwards [transfer (ok := matrixAt) @matrixAt_mono youngLemma51 youngLemma52 sw bv
    (matrixAt_rare width) C ε ep] with x hx
  obtain ⟨P, S, sp, aux, low, high⟩ := hx
  exact ⟨Tuples.scale C x, P, S, sp, Tuples.widths_mono (w x) (by omega), aux, low, high⟩

/-- `H(4096P)` for all but `o(x/log x)` primes `P ≤ x`, from the named inputs. -/
theorem prime_targets_of_inputs {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (sw : SiegelWalfisz) (bv : BVPi) (width : AlmostWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  prime_targets (shiftedCounts_of_inputs smooth sw bv width)

/-- `H(4P)` for almost all primes `P ≡ 1 (mod 64)`, from the named inputs and the
progression count. -/
theorem primes_one_mod_64_of_inputs {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (sw : SiegelWalfisz) (bv : BVPi) (width : AlmostWidth) (pnt : ProgressionCount) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  primes_one_mod_64 (shiftedCounts_of_inputs smooth sw bv width) pnt

end Young.PrimesReview
