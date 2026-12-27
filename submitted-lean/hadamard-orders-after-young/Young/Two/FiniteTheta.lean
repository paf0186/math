/- Source: claude-six-products and codex-young-two, Young/Two/FiniteTheta.lean. -/
import Young.Two.Top
import Mathlib.NumberTheory.Chebyshev

/-! A finite alternative to the progression estimate at the first level. -/

open Real Finset Young.Explicit.GolayLevels

namespace Young.Window
set_option exponentiation.threshold 2000

def FiniteTheta : Prop :=
  ∀ n : ℕ, 2 ^ 1088 ≤ n → n ≤ 2 ^ 1360 →
    |Chebyshev.theta n - n| ≤ (n : ℝ) / 33000

theorem finite_theta_real (h : FiniteTheta) {z : ℝ} (hl : 2 ^ 1088 ≤ z) (hu : z ≤ 2 ^ 1360) :
    |Chebyshev.theta z - z| ≤ z / 32768 := by
  have hm : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hl' : 2 ^ 1088 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hl)
  have hu' : ⌊z⌋₊ ≤ 2 ^ 1360 := by exact_mod_cast (hm.trans hu)
  rw [Chebyshev.theta_eq_theta_coe_floor]
  obtain ⟨h1,h2⟩ := abs_le.mp (h _ hl' hu')
  rw [abs_le]
  constructor <;> linarith [Nat.lt_floor_add_one z]

theorem theta_interval {A B : ℝ} (hab : A ≤ B) :
    Chebyshev.theta B - Chebyshev.theta A = ∑ p ∈ primes A B, Real.log p := by
  have h := Nat.floor_mono hab
  let S := fun z : ℝ => (Ioc 0 ⌊z⌋₊).filter Nat.Prime
  have hs : S A ⊆ S B := filter_subset_filter _ (Ioc_subset_Ioc le_rfl h)
  have he : S B \ S A = primes A B := by
    ext p; simp only [S, primes, mem_sdiff, mem_filter, mem_Ioc]; grind
  rw [← he, sub_eq_iff_eq_add]
  exact (sum_sdiff (f := fun p : ℕ => Real.log p) hs).symm

theorem upper_range {x : ℝ} (hx : 2 ^ 17 < x) (hu : x ≤ 2 ^ 21) :
    1088 ≤ index x ∧ scale x ≤ 2 ^ 1360 := by
  have hx' : 1900 < x := by linarith
  have hx0 : 0 < x := by linarith
  have h17 : (17 : ℝ) ≤ logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hx0]; norm_num at hx ⊢; exact hx.le
  have h21 : logb 2 x ≤ 21 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hx0]; norm_num at hu ⊢; exact hu
  have hl : (1088 : ℝ) ≤ index x := by linarith [(index_bounds hx' hu).2.1]
  refine ⟨by exact_mod_cast hl, ?_⟩
  have ha : 0 < 64 * logb 2 x + 2 := by linarith
  have hfloor : x < ((slots x : ℝ) + 1) * (64 * logb 2 x + 2) :=
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hfloor' : x < ((slots x : ℝ) + 1) * 1346 :=
    hfloor.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hq : (97 : ℝ) ≤ slots x := by
    have : (96 : ℝ) < slots x := by linarith
    exact_mod_cast (show 97 ≤ slots x by exact_mod_cast this)
  have hheight : height x ≤ 1360 := by
    nlinarith [(slots_bounds hx' hu).2.2.2.2]
  unfold scale
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hheight)

theorem supply_of_finite_theta (h : FiniteTheta) : PrimeSupply := by
  intro x hx hu
  have hx' : 1900 < x := by linarith
  obtain ⟨A,B,ha,hb,hl,hh,he⟩ := prime_range hx' hu
  refine ⟨A,B,ha,hb,hl,hh,he,prime_count_of_weight hx' hu ha hh he ?_⟩
  obtain ⟨hr,hM⟩ := upper_range hx hu
  have hA : (2 : ℝ) ^ 1088 ≤ A := (pow_le_pow_right₀ (by norm_num) hr).trans ha
  obtain ⟨hq,hqu,-⟩ := slots_bounds hx' hu
  have hq0 : (0 : ℝ) < slots x := by exact_mod_cast (show 0 < slots x by omega)
  have hq1 : (slots x : ℝ) ≤ 2048 := by exact_mod_cast hqu
  have hm : 0 < scale x := by unfold scale; positivity
  have hab : A ≤ B := sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ scale x / (4 * slots x)))
  have hlen : scale x / 8192 ≤ B - A := by rw [he]; gcongr; linarith
  rw [← theta_interval hab]
  have a := (abs_le.mp (finite_theta_real h hA ((hab.trans hh).trans hM))).2
  have b := (abs_le.mp (finite_theta_real h (hA.trans hab) (hh.trans hM))).1
  linarith

theorem twoProducts_of_finite_theta (h : FiniteTheta) : TwoProducts 1391 (2 ^ 22) :=
  twoProducts_of_supply (supply_of_finite_theta h)

end Young.Window
