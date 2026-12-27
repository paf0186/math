/- Source: claude-lean-analytic, Young/Explicit3/Count.lean. -/
/-
The weighted count `∫₀¹ A(α) B(2α) conj(C(α)) e(2α) dα` of Appendix A, its bound by the number of
prime pairs, and the injection of those pairs into `RM.pairSet`.
-/
import WithBV.Explicit3.ArcHyp

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov Young.Linear

namespace Young.Explicit3

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

/-- `∫₀¹ Gw = ∑_{p₁, p₂} log p₁ log p₂ [k prime] log k w(k)`, `k = p₁ + 2p₂ + 2`. -/
theorem integral_Gw {lo1 hi1 lo2 hi2 : ℕ} {Y : ℝ} (hY : 0 < Y)
    (hk : ∀ p1 ∈ P1 lo1 hi1, ∀ p2 ∈ P1 lo2 hi2, p1 + 2 * p2 + 2 ≤ ⌊32 * Y⌋₊) :
    ∫ α in (0 : ℝ)..1, Gw lo1 hi1 lo2 hi2 Y α =
      ∑ p1 ∈ P1 lo1 hi1, ∑ p2 ∈ P1 lo2 hi2,
        ((Real.log p1 * Real.log p2 *
          (if (p1 + 2 * p2 + 2).Prime then Real.log ((p1 + 2 * p2 + 2 : ℕ) : ℝ) else 0) *
            wt Y ((p1 + 2 * p2 + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
  set K := ⌊32 * Y⌋₊
  have e : (fun α => Gw lo1 hi1 lo2 hi2 Y α) =
      fun α => ∑ m ∈ range (K + 1), (cw Y m : ℂ) * G lo1 hi1 lo2 hi2 m α := by
    funext α; exact Gw_eq hY _ _ _ _ α
  rw [e, integral_finsetSum (fun m _ => by
    apply Continuous.intervalIntegrable; have := continuous_G lo1 hi1 lo2 hi2 m; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, integral_G, mul_boole]
  simp_rw [sum_ite_eq', mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p1 hp1 => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p2 hp2 => ?_
  set k := p1 + 2 * p2 + 2
  have kK := hk p1 hp1 p2 hp2
  have hK : wt Y (K + 1 : ℕ) = 0 := by
    refine wt_high hY ?_
    have := Nat.lt_floor_add_one (32 * Y)
    push_cast; linarith
  by_cases pk : k.Prime
  · have each : ∀ m ∈ range (K + 1), (cw Y m : ℂ) *
        (if k ∈ primesUpTo m then ((Real.log p1 * Real.log p2 * Real.log k : ℝ) : ℂ) else 0) =
        ((Real.log p1 * Real.log p2 * Real.log k * (if k ≤ m then cw Y m else 0) : ℝ) : ℂ) := by
      intro m _
      have : k ∈ primesUpTo m ↔ k ≤ m := by
        unfold primesUpTo; simp only [mem_filter, mem_range]; constructor
        · rintro ⟨h, _⟩; omega
        · intro h; exact ⟨by omega, pk⟩
      by_cases km : k ≤ m
      · rw [if_pos (this.mpr km), if_pos km]; push_cast; ring
      · rw [if_neg (fun h => km (this.mp h)), if_neg km]; simp
    rw [sum_congr rfl each, ← Complex.ofReal_sum, ← mul_sum,
      sum_cw_ge (by omega) kK hK, if_pos pk]
  · have each : ∀ m ∈ range (K + 1), (cw Y m : ℂ) *
        (if k ∈ primesUpTo m then ((Real.log p1 * Real.log p2 * Real.log k : ℝ) : ℂ) else 0) = 0 := by
      intro m _
      rw [if_neg (show k ∉ primesUpTo m from fun h => pk (mem_filter.mp h).2)]; simp
    rw [sum_congr rfl each, sum_const_zero, if_neg pk]; simp

/-- `Re ∫₀¹ Gw ≤ (log M)³ · #pairs` when every `p₁, p₂, p₁ + 2p₂ + 2` is at most `M`. -/
theorem re_integral_Gw_le {lo1 hi1 lo2 hi2 M : ℕ} {Y : ℝ} (hY : 0 < Y)
    (hk : ∀ p1 ∈ P1 lo1 hi1, ∀ p2 ∈ P1 lo2 hi2, p1 + 2 * p2 + 2 ≤ ⌊32 * Y⌋₊)
    (hM : hi1 + 2 * hi2 + 2 ≤ M) :
    (∫ α in (0 : ℝ)..1, Gw lo1 hi1 lo2 hi2 Y α).re ≤
      Real.log M ^ 3 * ((pairs lo1 hi1 lo2 hi2 M).card : ℝ) := by
  rw [integral_Gw hY hk, Complex.re_sum]
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have L0 : 0 ≤ Real.log M := Real.log_nonneg M1
  have inner : ∀ p1 ∈ P1 lo1 hi1, ∀ p2 ∈ P1 lo2 hi2,
      Real.log p1 * Real.log p2 *
        (if (p1 + 2 * p2 + 2).Prime then Real.log ((p1 + 2 * p2 + 2 : ℕ) : ℝ) else 0) *
          wt Y ((p1 + 2 * p2 + 2 : ℕ) : ℝ) ≤
        Real.log M ^ 3 * (if (p1 + 2 * p2 + 2).Prime ∧ p1 + 2 * p2 + 2 ≤ M then 1 else 0) := by
    intro p1 hp1 p2 hp2
    obtain ⟨⟨_, a2⟩, pr1, _⟩ := by simpa [P1] using hp1
    obtain ⟨⟨_, b2⟩, pr2, _⟩ := by simpa [P1] using hp2
    have lp : ∀ p : ℕ, p.Prime → p ≤ M → 0 ≤ Real.log p ∧ Real.log p ≤ Real.log M :=
      fun p pr h => ⟨Real.log_natCast_nonneg p,
        Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast h)⟩
    obtain ⟨a0, a1⟩ := lp p1 pr1 (by omega)
    obtain ⟨b0, b1⟩ := lp p2 pr2 (by omega)
    have kpos : (0 : ℝ) < ((p1 + 2 * p2 + 2 : ℕ) : ℝ) := by positivity
    have w0 := wt_nonneg Y ((p1 + 2 * p2 + 2 : ℕ) : ℝ)
    have w1 := wt_le_one hY kpos
    by_cases h3 : (p1 + 2 * p2 + 2).Prime
    · rw [if_pos h3, if_pos ⟨h3, by omega⟩]
      obtain ⟨c0, c1⟩ := lp _ h3 (by omega)
      have : Real.log p1 * Real.log p2 ≤ Real.log M * Real.log M := mul_le_mul a1 b1 b0 L0
      have : Real.log p1 * Real.log p2 * Real.log ((p1 + 2 * p2 + 2 : ℕ) : ℝ) ≤
          Real.log M ^ 3 := by
        calc _ ≤ (Real.log M * Real.log M) * Real.log M := mul_le_mul this c1 c0 (by positivity)
          _ = _ := by ring
      have p0 : 0 ≤ Real.log p1 * Real.log p2 * Real.log ((p1 + 2 * p2 + 2 : ℕ) : ℝ) := by
        positivity
      nlinarith
    · rw [if_neg h3, if_neg (fun h => h3 h.1)]; simp
  calc _ ≤ ∑ p1 ∈ P1 lo1 hi1, ∑ p2 ∈ P1 lo2 hi2,
        Real.log M ^ 3 * (if (p1 + 2 * p2 + 2).Prime ∧ p1 + 2 * p2 + 2 ≤ M then 1 else 0) := by
        refine sum_le_sum fun p1 hp1 => ?_
        rw [Complex.re_sum]
        exact sum_le_sum fun p2 hp2 => by
          rw [Complex.ofReal_re]; exact inner p1 hp1 p2 hp2
    _ = _ := by
        simp_rw [← mul_sum]
        congr 1
        rw [pairs, card_filter, sum_product]
        push_cast
        rfl

/-- The prime pairs of the circle method are pairs of `RM.pairSet`. -/
theorem pairs_le_pairSet {Y : ℝ} (hY : 1 ≤ Y) (M : ℕ) :
    (pairs (2 * ⌈Y⌉₊ - 2) (2 * ⌊2 * Y⌋₊ - 1) (2 * ⌈2 * Y⌉₊ - 2) (2 * ⌊3 * Y⌋₊ - 1) M).card ≤
      (RM.pairSet Y).card := by
  have c1 : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have c2 : 1 ≤ ⌈2 * Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  apply card_le_card_of_injOn (fun z => ((z.1 + 1) / 2, (z.2 + 1) / 2))
  · intro z hz
    simp only [pairs, P1, mem_coe, mem_filter, mem_product, mem_Ioc] at hz
    obtain ⟨⟨⟨⟨a1, a2⟩, pr1, m1⟩, ⟨⟨b1, b2⟩, pr2, m2⟩⟩, pr3, _⟩ := hz
    simp only [RM.pairSet, mem_coe, mem_filter, mem_product, mem_Icc, Nat.odd_iff]
    have e1 : 2 * ((z.1 + 1) / 2) - 1 = z.1 := by omega
    have e2 : 2 * ((z.2 + 1) / 2) - 1 = z.2 := by omega
    have e3 : 2 * ((z.1 + 1) / 2 + 2 * ((z.2 + 1) / 2)) - 1 = z.1 + 2 * z.2 + 2 := by omega
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, ?_, ?_, ?_⟩
    · rw [e1]; exact pr1
    · rw [e2]; exact pr2
    · rw [e3]; exact pr3
  · intro z hz w hw h
    simp only [pairs, P1, mem_coe, mem_filter, mem_product, mem_Ioc] at hz hw
    simp only [Prod.mk.injEq] at h
    ext <;> omega

end

end Young.Explicit3
