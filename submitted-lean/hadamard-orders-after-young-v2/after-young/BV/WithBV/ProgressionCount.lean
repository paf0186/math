import Young.Results
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
ProgressionCount from Bombieri-Vinogradov at the single modulus 64, with
Chebyshev's lower bound for pi(x) from Mathlib.

`BVStatement` is the proposition `_root_.BombieriVinogradov` of
kimihiro64/bombieri-vinogradov (Apache-2.0),
BombieriVinogradov/Definitions/Statement.lean, with `pi` and
`Real.primeCountingZMod` unfolded. Young.Analytic.BV proves the two agree.
-/

open Filter Finset Real

namespace Young.Analytic

def BVStatement : Prop :=
  ∀ theta < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ theta⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |(({p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ≤ x}.ncard : ℕ) : ℝ) -
          ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) / q.totient| ≤
          c * x / x.log ^ A

theorem progression_eq (n : ℕ) :
    {p : ℕ | p.Prime ∧ (p : ZMod 64) = ((1 : (ZMod 64)ˣ) : ZMod 64) ∧ (p : ℝ) ≤ n} =
      ↑(Results.progression n) := by
  ext p
  simp only [Set.mem_ofPred_eq, Units.val_one, Finset.mem_coe, Results.progression,
    Results.primes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨pr, mod, le⟩
    have := pr.two_le
    have e := (ZMod.natCast_eq_natCast_iff' p 1 64).mp (by simpa using mod)
    exact ⟨⟨⟨by omega, by exact_mod_cast le⟩, pr⟩, by omega⟩
  · rintro ⟨⟨⟨_, le⟩, pr⟩, d⟩
    have := pr.two_le
    refine ⟨pr, ?_, by exact_mod_cast le⟩
    have : p % 64 = 1 % 64 := by omega
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 64).mpr this

/-- B-V at q = 64, theta = 1/4, A = 2. -/
theorem modulus64 (bv : BVStatement) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 64^4 ≤ n →
      |((Results.progression n).card : ℝ) - (Nat.primeCounting n : ℝ) / 32| ≤
        c * n / (Real.log n) ^ (2 : ℝ) := by
  obtain ⟨c, cp, h⟩ := bv ((4 : ℕ) : ℝ)⁻¹ (by norm_num) 2 (by norm_num)
  refine ⟨c, cp, fun n hn => ?_⟩
  have hx : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have sum := h n hx
  have q64 : 64 ∈ Icc (1 : ℕ) ⌊(n : ℝ) ^ ((4 : ℕ) : ℝ)⁻¹⌋₊ := by
    refine mem_Icc.mpr ⟨by norm_num, Nat.le_floor ?_⟩
    have := Real.rpow_le_rpow (by positivity) (show ((64 : ℝ) ^ 4) ≤ n by exact_mod_cast hn)
      (by positivity : (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  have nonneg : ∀ q : ℕ, 0 ≤ ⨆ a : (ZMod q)ˣ,
      |(({p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ≤ n}.ncard : ℕ) : ℝ) -
        ((Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℕ) : ℝ) / q.totient| := fun q =>
    le_ciSup_of_le (Set.finite_range _).bddAbove 1 (abs_nonneg _)
  have one := le_ciSup (Set.finite_range (fun a : (ZMod 64)ˣ =>
      |(({p : ℕ | p.Prime ∧ (p : ZMod 64) = a ∧ (p : ℝ) ≤ n}.ncard : ℕ) : ℝ) -
        ((Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℕ) : ℝ) / (64 : ℕ).totient|)).bddAbove 1
  have single := Finset.single_le_sum (fun q _ => nonneg q) q64
  have chain := one.trans (single.trans sum)
  rw [progression_eq, Set.ncard_coe_finset, Nat.floor_natCast] at chain
  have tot : ((64 : ℕ).totient : ℝ) = 32 := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  rw [tot] at chain
  exact chain

theorem primeCounting_lower :
    ∀ᶠ n : ℕ in atTop, (59 / 100 : ℝ) * n ≤ (Nat.primeCounting n : ℝ) * Real.log n := by
  have o := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 20 by norm_num)
  have o' := tendsto_natCast_atTop_atTop.eventually o
  filter_upwards [(tendsto_add_atTop_nat 1).eventually o', eventually_ge_atTop 1] with n hn n1
  have l2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have ge := Chebyshev.psi_ge n
  have le := Chebyshev.psi_le_primeCounting_mul_log n
  have nn : (1 : ℝ) ≤ n := by exact_mod_cast n1
  simp only [Nat.cast_add, Nat.cast_one, id, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at hn
  nlinarith

theorem progressionCount_of_bv (bv : BVStatement) : Results.ProgressionCount := by
  obtain ⟨c, cp, h⟩ := modulus64 bv
  refine ⟨1 / 100, by norm_num, ?_⟩
  have big := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (200 * c))
  filter_upwards [primeCounting_lower, big, eventually_ge_atTop (64^4)] with n pl lg hn
  simp only [Function.comp] at lg
  have L1 : (1 : ℝ) ≤ Real.log n := by
    have : ((64:ℕ) : ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by omega)
    have := Real.log_le_log (by norm_num) this
    have e : (1:ℝ) ≤ Real.log 64 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9
      push_cast
      linarith
    push_cast at this
    linarith
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have bd := h n hn
  rw [Real.rpow_two] at bd
  set L := Real.log n
  set P := (Nat.primeCounting n : ℝ)
  set N := ((Results.progression n).card : ℝ)
  have low : P / 32 - c * n / L ^ 2 ≤ N := by linarith [(abs_le.mp bd).1]
  have Lp : 0 < L := by linarith
  have key : 1 / 100 * (n / L) ≤ P / 32 - c * n / L ^ 2 := by
    have e : P / 32 - c * n / L ^ 2 - 1 / 100 * (n / L) =
        (P * L * L / 32 - c * n - n * L / 100) / L ^ 2 := by
      field_simp
    have num : 0 ≤ P * L * L / 32 - c * n - n * L / 100 := by
      have h1 : 59 / 100 * n * L ≤ P * L * L := by nlinarith
      nlinarith
    have := div_nonneg num (by positivity : (0:ℝ) ≤ L ^ 2)
    linarith
  linarith

end Young.Analytic
