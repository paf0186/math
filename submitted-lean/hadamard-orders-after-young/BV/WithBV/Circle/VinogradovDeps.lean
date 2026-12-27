/- Source: claude-lean-analytic, VinogradovDeps.lean. -/
/- Declarations copied from nil-commits/Arithmetica4 @7761646c (Apache-2.0),
RHDirect/{ElementaryEquiv,Stage2DirichletAP,Stage11BombieriVinogradov,Stage4ExplicitFormula,
Stage3BombieriVinogradov,Stage10ZeroDensity}.lean, in their original namespaces, so that
VinogradovMinorArcBound needs none of those files. -/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 0
noncomputable section
open Complex Finset Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius BigOperators


namespace RHDirect
/-- Classical Chebyshev summatory function `ψ(x) = ∑_{n ≤ x} Λ(n)`. -/
def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n
end RHDirect

namespace RHDirect.Stage2DirichletAP
/-- Residue-class Chebyshev prime sum `θ(x; q, a) = ∑_{p ≤ x, p prime, p ≡ a [MOD q]} log p`. -/
def chebyshevThetaAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), if n.Prime ∧ n ≡ a [MOD q] then Real.log (n : ℝ) else 0
end RHDirect.Stage2DirichletAP

namespace RHDirect.Stage2DirichletAP
/-- Global Chebyshev prime sum `θ(x) = ∑_{p ≤ x, p prime} log p`. -/
def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), if n.Prime then Real.log (n : ℝ) else 0
end RHDirect.Stage2DirichletAP

namespace RHDirect.Stage2DirichletAP
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion :
        ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) (f := f) fun b _ => hf b]
    linarith
end RHDirect.Stage2DirichletAP

namespace RHDirect.Stage2DirichletAP
lemma log_pow_natLog_le {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) {x : ℝ}
    (hNx : (N : ℝ) ≤ x) :
    (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log x := by
  have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
  have hpowR : ((p : ℝ) ^ Nat.log p N) ≤ x :=
    le_trans (by exact_mod_cast hpow) hNx
  have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p N := pow_pos (Nat.cast_pos.mpr hp.pos) _
  calc (Nat.log p N : ℝ) * Real.log (p : ℝ)
      = Real.log ((p : ℝ) ^ Nat.log p N) := (Real.log_pow (p : ℝ) (Nat.log p N)).symm
    _ ≤ Real.log x := Real.log_le_log hpos hpowR
end RHDirect.Stage2DirichletAP

namespace RHDirect.Stage2DirichletAP
lemma sum_vonMangoldt_primePow_le_log {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
    {x : ℝ} (hNx : (N : ℝ) ≤ x) (a : ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ (Finset.Icc a (Nat.log p N)).image (fun k => p ^ k), Λ n ≤ Real.log x := by
  calc ∑ n ∈ (Finset.Icc a (Nat.log p N)).image (fun k => p ^ k), Λ n
      ≤ ∑ k ∈ Finset.Icc a (Nat.log p N), Λ (p ^ k) :=
        Finset.sum_image_le_of_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ _k ∈ Finset.Icc a (Nat.log p N), Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by
          rw [Finset.mem_Icc] at hk; omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = ((Finset.Icc a (Nat.log p N)).card : ℝ) * Real.log (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
        have hcard : (Finset.Icc a (Nat.log p N)).card ≤ Nat.log p N := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hcard
    _ ≤ Real.log x := log_pow_natLog_le hp hN hNx
end RHDirect.Stage2DirichletAP

namespace RHDirect.Stage2DirichletAP
/-- **Sharp Unconditional Proper-Prime-Power Bound**:
for all `x ≥ 1`, `0 ≤ ψ(x) - θ(x) ≤ √x * log x`. -/
theorem chebyshevPsi_sub_chebyshevTheta_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ chebyshevPsi x - chebyshevTheta x ∧
      chebyshevPsi x - chebyshevTheta x ≤ Real.sqrt x * Real.log x := by
  have hdiff :
      chebyshevPsi x - chebyshevTheta x =
        ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n), Λ n := by
    unfold chebyshevPsi chebyshevTheta
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · by_cases hpp : IsPrimePow n
      · simp [hp, hpp]
      · have h0 : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simp [hp, hpp, h0]
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  set P : Finset ℕ := (Finset.Icc 2 (Nat.sqrt ⌊x⌋₊)).filter Nat.Prime
  have hsub :
      (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n) ⊆
        P.biUnion (fun p => (Finset.Icc 2 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc, P] at hn ⊢
    obtain ⟨hnle, hnp, hpp⟩ := hn
    obtain ⟨p, k, hp, hkpos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hnp
      exact hnp hp
    have hp2_le : p * p ≤ ⌊x⌋₊ := by
      have hsq : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      rw [sq] at hsq
      omega
    have hp_sqrt : p ≤ Nat.sqrt ⌊x⌋₊ := Nat.le_sqrt.mpr hp2_le
    refine ⟨p, ⟨⟨hp.two_le, hp_sqrt⟩, hp⟩, k, ⟨hk2, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hP_card : (P.card : ℝ) ≤ Real.sqrt x := by
    have hcard_nat : P.card ≤ Nat.sqrt ⌊x⌋₊ := by
      calc P.card ≤ (Finset.Icc 2 (Nat.sqrt ⌊x⌋₊)).card := Finset.card_filter_le _ _
        _ ≤ Nat.sqrt ⌊x⌋₊ := by rw [Nat.card_Icc]; omega
    have hsqrt_le : (Nat.sqrt ⌊x⌋₊ : ℝ) ≤ Real.sqrt x := by
      have hsq : (Nat.sqrt ⌊x⌋₊ : ℝ) ^ 2 ≤ x := by
        have hnat : Nat.sqrt ⌊x⌋₊ * Nat.sqrt ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.sqrt_le ⌊x⌋₊
        have hR : (Nat.sqrt ⌊x⌋₊ : ℝ) * (Nat.sqrt ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
          exact_mod_cast hnat
        rw [sq]
        exact hR.trans hNx
      exact Real.le_sqrt_of_sq_le hsq
    exact (by exact_mod_cast hcard_nat : (P.card : ℝ) ≤ (Nat.sqrt ⌊x⌋₊ : ℝ)).trans hsqrt_le
  calc ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n), Λ n
      ≤ ∑ n ∈ P.biUnion (fun p => (Finset.Icc 2 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)), Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ p ∈ P, ∑ n ∈ (Finset.Icc 2 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k), Λ n :=
        sum_biUnion_le_of_nonneg _ _ (fun n => Λ n) (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ P, Real.log x := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        exact sum_vonMangoldt_primePow_le_log hpr hN hNx 2 (by norm_num)
    _ = (P.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt x * Real.log x :=
        mul_le_mul_of_nonneg_right hP_card (Real.log_nonneg hx)
end RHDirect.Stage2DirichletAP

namespace RHDirect.Stage3BombieriVinogradov
/-- Elementary `L²` von Mangoldt energy bound: `∑_{n=1}^{⌊x⌋} Λ(n)² ≤ (log x) * ψ(x)` for `x ≥ 1`. -/
theorem sum_vonMangoldt_sq_le_log_mul_psi {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(Λ n : ℂ)‖ ^ 2 ≤ Real.log x * chebyshevPsi x := by
  have hpsi : chebyshevPsi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n := by
    unfold chebyshevPsi
    have hsplit : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hpsi, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
  have hn_le : (n : ℝ) ≤ x :=
    (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hnorm : ‖(Λ n : ℂ)‖ = Λ n := by
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [hnorm, sq]
  have hlog : Λ n ≤ Real.log x :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn_pos hn_le)
  exact mul_le_mul_of_nonneg_right hlog ArithmeticFunction.vonMangoldt_nonneg
end RHDirect.Stage3BombieriVinogradov

namespace RHDirect.Stage4ExplicitFormula
/-- Elementary unconditional linear upper bound `chebyshevPsi x ≤ 6 * x` for all `x ≥ 1`. -/
theorem chebyshevPsi_le_six_mul {x : ℝ} (hx : 1 ≤ x) :
    RHDirect.chebyshevPsi x ≤ 6 * x := by
  have hx0 : 0 < x := by linarith
  have hpsi : RHDirect.chebyshevPsi x = Chebyshev.psi x := by
    unfold RHDirect.chebyshevPsi Chebyshev.psi
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp
  rw [hpsi]
  have h1 := Chebyshev.psi_le hx
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx : Real.log x ≤ 2 * Real.sqrt x := by
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have h3 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  nlinarith
end RHDirect.Stage4ExplicitFormula

namespace RHDirect.Stage10ZeroDensity
/-- Elementary log lower bound for integer ratios: for `1 ≤ n < m`,
`(m - n : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ))`. -/
lemma sub_div_le_log_div {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    ((m : ℝ) - (n : ℝ)) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm0 hn0)
  have h2 : 1 - ((m : ℝ) / (n : ℝ))⁻¹ = ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by
    field_simp [hn0.ne', hm0.ne']
  linarith
end RHDirect.Stage10ZeroDensity

namespace RHDirect.Stage10ZeroDensity
/-- Submultiplicativity of the divisor count: `d(a * b) ≤ d(a) * d(b)` for `a, b ≥ 1`. -/
lemma divisors_card_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    set x := Nat.gcd d a
    have hx_dvd_d : x ∣ d := Nat.gcd_dvd_left d a
    have hx_dvd_a : x ∣ a := Nat.gcd_dvd_right d a
    have hx_pos : 0 < x := Nat.gcd_pos_of_pos_right d (by omega)
    set y := d / x
    have hxy : x * y = d := Nat.mul_div_cancel' hx_dvd_d
    have hy_dvd_b : y ∣ b := by
      have hcop : Nat.Coprime (d / x) (a / x) := Nat.coprime_div_gcd_div_gcd hx_pos
      have hdvd' : (d / x) ∣ (a / x) * b := by
        have h1 : x * (d / x) ∣ x * ((a / x) * b) := by
          rw [Nat.mul_div_cancel' hx_dvd_d, ← mul_assoc, Nat.mul_div_cancel' hx_dvd_a]
          exact hdvd
        exact (mul_dvd_mul_iff_left hx_pos.ne').mp h1
      exact hcop.dvd_of_dvd_mul_left hdvd'
    rw [Finset.mem_image]
    exact ⟨(x, y), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx_dvd_a, by omega⟩, Nat.mem_divisors.mpr ⟨hy_dvd_b, by omega⟩⟩, hxy⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by rw [Finset.card_product]))
end RHDirect.Stage10ZeroDensity

namespace RHDirect.Stage10ZeroDensity
/-- Elementary harmonic bound: `∑ n ∈ Icc 1 N, 1 / n ≤ 1 + log N` for `1 ≤ N`. -/
lemma sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (1 + (r + 1)) = insert (1 + (r + 1)) (Finset.Icc 1 (1 + r)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := sub_div_le_log_div (n := 1 + r) (m := 1 + (r + 1)) (by omega) (by omega)
    have hdiff : ((1 + (r + 1) : ℕ) : ℝ) - ((1 + r : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff, Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (by omega)).ne'] at hstep
    linarith [ih (by omega)]
end RHDirect.Stage10ZeroDensity

namespace RHDirect.Stage10ZeroDensity
/-- Elementary divisor-squared mean bound:
`∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ N * (1 + Real.log N) ^ 3` for all `N ≥ 1`. -/
lemma sum_divisors_card_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  -- Helper 1: `∑_{b=1}^M d(b) ≤ M * (1 + log M)`
  have hsum_d : ∀ M : ℕ, 1 ≤ M →
      ∑ b ∈ Finset.Icc 1 M, (b.divisors.card : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
    intro M hM
    have hswap : ∑ b ∈ Finset.Icc 1 M, (b.divisors.card : ℝ) =
        ∑ c ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun b => c ∣ b)).card : ℝ) := by
      have h1 : ∀ b ∈ Finset.Icc 1 M, (b.divisors.card : ℝ) =
          ∑ c ∈ Finset.Icc 1 M, if c ∣ b then (1 : ℝ) else 0 := by
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have hbM : b ≤ M := (Finset.mem_Icc.mp hb).2
        have hdiv_eq : b.divisors = (Finset.Icc 1 M).filter (fun c => c ∣ b) := by
          ext c
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hcb, _⟩
            have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hcb (by omega)
            have hcM : c ≤ M := (Nat.le_of_dvd (by omega) hcb).trans hbM
            exact ⟨⟨hc1, hcM⟩, hcb⟩
          · rintro ⟨_, hcb⟩; exact ⟨hcb, by omega⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hdiv_eq]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    have hcard : ∀ c ∈ Finset.Icc 1 M,
        (((Finset.Icc 1 M).filter (fun b => c ∣ b)).card : ℝ) ≤ (M : ℝ) / (c : ℝ) := by
      intro c hc
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hsub : (Finset.Icc 1 M).filter (fun b => c ∣ b) ⊆
          (Finset.Icc 1 (M / c)).image (fun k => c * k) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb
        obtain ⟨k, rfl⟩ := hb.2
        rw [Finset.mem_image]
        refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; have hk : k = 0 := by omega
          subst hk; simp at hb
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [hb.1.2])
      have hle : ((Finset.Icc 1 M).filter (fun b => c ∣ b)).card ≤ M / c :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      calc (((Finset.Icc 1 M).filter (fun b => c ∣ b)).card : ℝ)
          ≤ ((M / c : ℕ) : ℝ) := Nat.cast_le.mpr hle
        _ ≤ (M : ℝ) / (c : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
            exact_mod_cast Nat.div_mul_le_self M c
    calc ∑ c ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun b => c ∣ b)).card : ℝ)
        ≤ ∑ c ∈ Finset.Icc 1 M, (M : ℝ) / (c : ℝ) := Finset.sum_le_sum hcard
      _ = (M : ℝ) * ∑ c ∈ Finset.Icc 1 M, (1 : ℝ) / (c : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log hM) (Nat.cast_nonneg M)
  -- Helper 2: `∑_{a=1}^N d(a) / a ≤ (1 + log N)^2`
  have hsum_d_div : ∑ a ∈ Finset.Icc 1 N, (a.divisors.card : ℝ) / (a : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by
    have h1 : ∑ a ∈ Finset.Icc 1 N, (a.divisors.card : ℝ) / (a : ℝ) =
        ∑ a ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 N, if c ∣ a then (1 : ℝ) / (a : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
      have hdiv_eq : a.divisors = (Finset.Icc 1 N).filter (fun c => c ∣ a) := by
        ext c
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hca, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hca (by omega), (Nat.le_of_dvd (by omega) hca).trans haN⟩, hca⟩
        · rintro ⟨_, hca⟩; exact ⟨hca, by omega⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div, hdiv_eq]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ c ∈ Finset.Icc 1 N,
        ∑ a ∈ Finset.Icc 1 N, (if c ∣ a then (1 : ℝ) / (a : ℝ) else 0) ≤
        ((1 : ℝ) / (c : ℝ)) * ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / (e : ℝ) := by
      intro c hc
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      rw [← Finset.sum_filter]
      have hsub : (Finset.Icc 1 N).filter (fun a => c ∣ a) ⊆
          (Finset.Icc 1 N).image (fun e => c * e) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        obtain ⟨e, rfl⟩ := ha.2
        rw [Finset.mem_image]
        refine ⟨e, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra he0; push Not at he0; have he : e = 0 := (by omega); subst he; simp at ha
        · nlinarith [ha.1.2]
      calc ∑ a ∈ (Finset.Icc 1 N).filter (fun a => c ∣ a), (1 : ℝ) / (a : ℝ)
          ≤ ∑ a ∈ (Finset.Icc 1 N).image (fun e => c * e), (1 : ℝ) / (a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / ((c * e : ℕ) : ℝ) := by
            rw [Finset.sum_image]
            intro x _ y _ hxy; exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
        _ = ((1 : ℝ) / (c : ℝ)) * ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / (e : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_; push_cast; ring
    calc ∑ c ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 N, (if c ∣ a then (1 : ℝ) / (a : ℝ) else 0)
        ≤ ∑ c ∈ Finset.Icc 1 N, ((1 : ℝ) / (c : ℝ)) * ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum hinner
      _ = (∑ c ∈ Finset.Icc 1 N, (1 : ℝ) / (c : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_le_one_add_log hN) 2
  -- Main step: `∑_{n=1}^N d(n)^2 = ∑_{a=1}^N ∑_{b ≤ N/a} d(a * b) ≤ ∑_{a=1}^N d(a) * ∑_{b ≤ N/a} d(b)`!
  have hdecomp : ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), ((a * b).divisors.card : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 N, if a ∣ n then (n.divisors.card : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hdiv_eq : n.divisors = (Finset.Icc 1 N).filter (fun a => a ∣ n) := by
        ext a
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨han, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos han (by omega), (Nat.le_of_dvd (by omega) han).trans hnN⟩, han⟩
        · rintro ⟨_, han⟩; exact ⟨han, by omega⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sq, hdiv_eq]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n / a) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨k, rfl⟩ := hn.2
      rw [Nat.mul_div_cancel_left k (by omega)]
      refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [hn.1.2])⟩
      by_contra hk0; push Not at hk0; have hk : k = 0 := (by omega); subst hk; simp at hn
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1' := (Finset.mem_filter.mp hn₁).2
      have h2' := (Finset.mem_filter.mp hn₂).2
      calc n₁ = a * (n₁ / a) := (Nat.mul_div_cancel' h1').symm
        _ = a * (n₂ / a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' h2'
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨a * b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right a b⟩,
        Nat.mul_div_cancel_left b (by omega)⟩
      · nlinarith [hb.1]
      · exact (Nat.le_div_iff_mul_le (by omega)).mp hb.2 |> fun h => by linarith
    · intro n hn
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
  rw [hdecomp]
  have hinner_le : ∀ a ∈ Finset.Icc 1 N,
      ∑ b ∈ Finset.Icc 1 (N / a), ((a * b).divisors.card : ℝ) ≤
      ((a.divisors.card : ℝ) / (a : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
    have hM1 : 1 ≤ N / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hM_le : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast Nat.div_mul_le_self N a
    have hlog_le : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.div_le_self N a))
    calc ∑ b ∈ Finset.Icc 1 (N / a), ((a * b).divisors.card : ℝ)
        ≤ ∑ b ∈ Finset.Icc 1 (N / a), (a.divisors.card : ℝ) * (b.divisors.card : ℝ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          exact_mod_cast divisors_card_mul_le ha1 (Finset.mem_Icc.mp hb).1
      _ = (a.divisors.card : ℝ) * ∑ b ∈ Finset.Icc 1 (N / a), (b.divisors.card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (a.divisors.card : ℝ) * (((N / a : ℕ) : ℝ) * (1 + Real.log ((N / a : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_d (N / a) hM1) (Nat.cast_nonneg _)
      _ ≤ (a.divisors.card : ℝ) * (((N : ℝ) / (a : ℝ)) * (1 + Real.log (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul hM_le (by linarith) (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hM1)])
            (by positivity)
      _ = ((a.divisors.card : ℝ) / (a : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by ring
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), ((a * b).divisors.card : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, ((a.divisors.card : ℝ) / (a : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ))) :=
        Finset.sum_le_sum hinner_le
    _ = (∑ a ∈ Finset.Icc 1 N, (a.divisors.card : ℝ) / (a : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 + Real.log (N : ℝ)) ^ 2 * ((N : ℝ) * (1 + Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hsum_d_div (by positivity)
    _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by ring
end RHDirect.Stage10ZeroDensity

namespace RHDirect.Stage11BombieriVinogradov
/-- Truncated Möbius convolution weight `c_U(k) = ∑_{d ∣ k, d ≤ U} μ(d)` in Vaughan's identity. -/
def vaughanMollifier (U k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ)
end RHDirect.Stage11BombieriVinogradov

namespace RHDirect.Stage11BombieriVinogradov
/-- Small-range cutoff term `a₀(n) = 1_{n ≤ V} Λ(n)` in Vaughan's identity. -/
def vaughanA0 (V n : ℕ) : ℝ :=
  if n ≤ V then Λ n else 0
end RHDirect.Stage11BombieriVinogradov

namespace RHDirect.Stage11BombieriVinogradov
/-- First Type I term `a₁(n) = ∑_{d ∣ n, d ≤ U} μ(d) log(n / d)` in Vaughan's identity. -/
def vaughanA1 (U n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ U),
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)
end RHDirect.Stage11BombieriVinogradov

namespace RHDirect.Stage11BombieriVinogradov
/-- Second Type I term `a₂(n) = ∑_{d ∣ n, d ≤ U} μ(d) ∑_{m ∣ (n/d), m ≤ V} Λ(m)` in Vaughan's identity. -/
def vaughanA2 (U V n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ U),
    (ArithmeticFunction.moebius d : ℝ) * ∑ m ∈ (n / d).divisors.filter (· ≤ V), Λ m
end RHDirect.Stage11BombieriVinogradov

namespace RHDirect.Stage11BombieriVinogradov
/-- Type II bilinear term `a₃(n) = ∑_{m ∣ n, m > V, n/m > U} Λ(m) c_U(n/m)` in Vaughan's identity. -/
def vaughanA3 (U V n : ℕ) : ℝ :=
  ∑ m ∈ n.divisors.filter (fun m => V < m ∧ U < n / m),
    Λ m * vaughanMollifier U (n / m)
end RHDirect.Stage11BombieriVinogradov

namespace RHDirect.Stage11BombieriVinogradov
theorem vaughanMollifier_one {U : ℕ} (hU : 1 ≤ U) : vaughanMollifier U 1 = 1 := by
  unfold vaughanMollifier
  have hfilt : (1 : ℕ).divisors.filter (· ≤ U) = {1} := by
    ext d
    simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hU⟩⟩
  rw [hfilt, Finset.sum_singleton]
  simp
end RHDirect.Stage11BombieriVinogradov

namespace RHDirect.Stage11BombieriVinogradov
theorem vaughanMollifier_eq_zero_of_le {U k : ℕ} (hk2 : 2 ≤ k) (hkU : k ≤ U) :
    vaughanMollifier U k = 0 := by
  unfold vaughanMollifier
  have hfilt : k.divisors.filter (· ≤ U) = k.divisors :=
    Finset.filter_true_of_mem fun d hd =>
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hkU
  rw [hfilt]
  have hZ : ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
    have hmul := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) k
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, if_neg (by omega)] at hmul
    rw [← hmul, Nat.sum_divisorsAntidiagonal
      (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hq : k / d ≠ 0 := by
      have hdvd := Nat.dvd_of_mem_divisors hd
      exact Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd (by omega) hdvd⟩
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hq]
  exact_mod_cast hZ
end RHDirect.Stage11BombieriVinogradov

namespace RHDirect.Stage11BombieriVinogradov
theorem abs_vaughanMollifier_le_divisors (U k : ℕ) :
    |vaughanMollifier U k| ≤ (k.divisors.card : ℝ) := by
  unfold vaughanMollifier
  calc |∑ d ∈ k.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ k.divisors.filter (· ≤ U), |(ArithmeticFunction.moebius d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ k.divisors.filter (· ≤ U), (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
          simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          simp
    _ = ((k.divisors.filter (· ≤ U)).card : ℝ) := by simp
    _ ≤ (k.divisors.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
end RHDirect.Stage11BombieriVinogradov

namespace RHDirect.Stage11BombieriVinogradov
/-- **Unconditional Vaughan's Identity (1977)** for all `U ≥ 1`, `V : ℕ`, and `n ≥ 1`:
`Λ(n) = a₀(n) + a₁(n) - a₂(n) - a₃(n)`. -/
theorem vaughan_identity {U V n : ℕ} (hU : 1 ≤ U) (hn : 1 ≤ n) :
    Λ n = vaughanA0 V n + vaughanA1 U n - vaughanA2 U V n - vaughanA3 U V n := by
  have hn0 : n ≠ 0 := by omega
  -- Step 1: `a₁(n) - a₂(n) = ∑_{d ∣ n, d ≤ U} μ(d) ∑_{m ∣ (n/d), m > V} Λ(m)`
  have hdiff : vaughanA1 U n - vaughanA2 U V n =
      ∑ d ∈ n.divisors.filter (· ≤ U),
        (ArithmeticFunction.moebius d : ℝ) * ∑ m ∈ (n / d).divisors.filter (fun m => V < m), Λ m := by
    unfold vaughanA1 vaughanA2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← mul_sub]
    congr 1
    have hlog : Real.log ((n / d : ℕ) : ℝ) = ∑ m ∈ (n / d).divisors, Λ m :=
      ArithmeticFunction.vonMangoldt_sum.symm
    rw [hlog, ← Finset.sum_filter_add_sum_filter_not (n / d).divisors (· ≤ V)]
    have hnot : (n / d).divisors.filter (fun m => ¬ m ≤ V) =
        (n / d).divisors.filter (fun m => V < m) := by
      ext m; simp
    rw [hnot]
    ring
  -- Step 2: Swap `(d, m)` to `∑_{m ∣ n, m > V} Λ(m) * c_U(n/m)`
  have hswap :
      ∑ d ∈ n.divisors.filter (· ≤ U),
          (ArithmeticFunction.moebius d : ℝ) * ∑ m ∈ (n / d).divisors.filter (fun m => V < m), Λ m =
        ∑ m ∈ n.divisors.filter (fun m => V < m), Λ m * vaughanMollifier U (n / m) := by
    have hL :
        ∑ d ∈ n.divisors.filter (· ≤ U),
            (ArithmeticFunction.moebius d : ℝ) * ∑ m ∈ (n / d).divisors.filter (fun m => V < m), Λ m =
          ∑ d ∈ n.divisors.filter (· ≤ U), ∑ m ∈ n.divisors.filter (fun m => V < m),
            if d * m ∣ n then (ArithmeticFunction.moebius d : ℝ) * Λ m else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hm_dvd, hnd_ne⟩, hVm⟩
        have hdm : d * m ∣ n := by
          obtain ⟨r, hr⟩ := hm_dvd
          exact ⟨r, by rw [← Nat.mul_div_cancel' hdvd, hr]; ring⟩
        exact ⟨⟨⟨(dvd_mul_left m d).trans hdm, hn0⟩, hVm⟩, hdm⟩
      · rintro ⟨⟨⟨_, _⟩, hVm⟩, hdm⟩
        have hnd_ne : n / d ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨hdpos.ne', Nat.le_of_dvd hn hdvd⟩
        have hm_dvd : m ∣ n / d := by
          obtain ⟨r, hr⟩ := hdm
          refine ⟨r, ?_⟩
          have h1 : d * (n / d) = d * (m * r) := by
            rw [Nat.mul_div_cancel' hdvd, hr]; ring
          exact Nat.eq_of_mul_eq_mul_left hdpos h1
        exact ⟨⟨hm_dvd, hnd_ne⟩, hVm⟩
    have hR :
        ∑ m ∈ n.divisors.filter (fun m => V < m), Λ m * vaughanMollifier U (n / m) =
          ∑ m ∈ n.divisors.filter (fun m => V < m), ∑ d ∈ n.divisors.filter (· ≤ U),
            if d * m ∣ n then (ArithmeticFunction.moebius d : ℝ) * Λ m else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_dvd : m ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
      have hmpos : 0 < m := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1
      unfold vaughanMollifier
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun d _ => mul_comm _ _
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd_dvd, _⟩, hdU⟩
        have hdm : d * m ∣ n := by
          obtain ⟨r, hr⟩ := hd_dvd
          exact ⟨r, by rw [← Nat.mul_div_cancel' hm_dvd, hr]; ring⟩
        exact ⟨⟨⟨(dvd_mul_right d m).trans hdm, hn0⟩, hdU⟩, hdm⟩
      · rintro ⟨⟨⟨_, _⟩, hdU⟩, hdm⟩
        have hnm_ne : n / m ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨hmpos.ne', Nat.le_of_dvd hn hm_dvd⟩
        have hd_dvd : d ∣ n / m := by
          obtain ⟨r, hr⟩ := hdm
          refine ⟨r, ?_⟩
          have h1 : m * (n / m) = m * (d * r) := by
            rw [Nat.mul_div_cancel' hm_dvd, hr]; ring
          exact Nat.eq_of_mul_eq_mul_left hmpos h1
        exact ⟨⟨hd_dvd, hnm_ne⟩, hdU⟩
    rw [hL, Finset.sum_comm, ← hR]
  -- Step 3: Split `m ∣ n, m > V` by `n/m = 1`, `2 ≤ n/m ≤ U`, `n/m > U`
  have hsplit :
      ∑ m ∈ n.divisors.filter (fun m => V < m), Λ m * vaughanMollifier U (n / m) =
        (Λ n - vaughanA0 V n) + vaughanA3 U V n := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (n.divisors.filter (fun m => V < m)) (fun m => U < n / m)]
    have hA3 :
        ∑ m ∈ (n.divisors.filter (fun m => V < m)).filter (fun m => U < n / m),
            Λ m * vaughanMollifier U (n / m) = vaughanA3 U V n := by
      unfold vaughanA3
      congr 1; ext m; simp [and_assoc]
    have hsmall :
        ∑ m ∈ (n.divisors.filter (fun m => V < m)).filter (fun m => ¬ U < n / m),
            Λ m * vaughanMollifier U (n / m) = Λ n - vaughanA0 V n := by
      by_cases hVn : V < n
      · have hn_mem : n ∈ (n.divisors.filter (fun m => V < m)).filter (fun m => ¬ U < n / m) := by
          simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨⟨dvd_rfl, hn0⟩, hVn⟩, by rw [Nat.div_self hn]; omega⟩
        rw [Finset.sum_eq_single n]
        · rw [Nat.div_self hn, vaughanMollifier_one hU, mul_one]
          unfold vaughanA0; rw [if_neg (by omega)]; ring
        · intro m hm hmn
          simp only [Finset.mem_filter, Nat.mem_divisors] at hm
          have hq_ge2 : 2 ≤ n / m := by
            have hm_le : m ≤ n := Nat.le_of_dvd hn hm.1.1.1
            have hm_lt : m < n := lt_of_le_of_ne hm_le hmn
            have hmul := Nat.mul_div_cancel' hm.1.1.1
            have hq0 : n / m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
            have hq1 : n / m ≠ 1 := by intro h1; rw [h1, mul_one] at hmul; omega
            rcases Nat.lt_or_ge (n / m) 2 with hlt | hge
            · exfalso
              have hle1 : n / m ≤ 1 := Nat.lt_succ_iff.mp hlt
              rcases Nat.eq_zero_or_pos (n / m) with h0 | hp
              · exact hq0 h0
              · exact hq1 (le_antisymm hle1 hp)
            · exact hge
          rw [vaughanMollifier_eq_zero_of_le hq_ge2 (Nat.not_lt.mp hm.2), mul_zero]
        · intro h; exact absurd hn_mem h
      · have hempty : (n.divisors.filter (fun m => V < m)).filter (fun m => ¬ U < n / m) = ∅ := by
          ext m; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
          rintro ⟨⟨⟨hmn, _⟩, hVm⟩, _⟩
          have := Nat.le_of_dvd hn hmn
          omega
        rw [hempty, Finset.sum_empty]
        unfold vaughanA0; rw [if_pos (by omega)]; ring
    rw [hA3, hsmall, add_comm]
  linarith
end RHDirect.Stage11BombieriVinogradov

end
