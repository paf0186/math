/- Source: claude-review-four, Young/Review/CMMainT.lean. -/
import WithBV.Four.CMError

/-!
# Pieces of the main term of (eq:class)
-/

open Finset Filter Real MeasureTheory
namespace Young.Review
open scoped Classical

/-- `∫_p^{p+1} M(t) dt = M(1) (p + 1/2)`. -/
theorem int_Mk (φ : ℝ → ℝ) (X : ℝ) (N : ℕ) (a : ℕ → ℝ) (p : ℕ) :
    ∫ s in (p:ℝ)..(p+1), Mk φ X N a s = Mk φ X N a 1 * ((p:ℝ) + 1/2) := by
  have e : ∀ s, Mk φ X N a s = s * Mk φ X N a 1 := fun s => by unfold Mk; ring
  have : ∫ s in (p:ℝ)..(p+1), Mk φ X N a s = ∫ s in (p:ℝ)..(p+1), s * Mk φ X N a 1 :=
    intervalIntegral.integral_congr (fun s _ => e s)
  rw [this, intervalIntegral.integral_mul_const, integral_id]
  ring

/-- `I = ∫ φ(s) e^{s/Q} ds`. -/
noncomputable def Iphi (X : ℝ) : ℝ := ∫ s, (pB : ℝ → ℝ) s * exp (s / (X / Yof X))

theorem pB_int : Integrable (pB : ℝ → ℝ) :=
  pB.continuous.integrable_of_hasCompactSupport pB.hasCompactSupport

theorem pBexp_int (Q : ℝ) : Integrable (fun s => (pB : ℝ → ℝ) s * exp (s / Q)) :=
  (pB.continuous.mul (continuous_exp.comp (continuous_id.div_const Q))).integrable_of_hasCompactSupport
    pB.hasCompactSupport.mul_right

theorem Iphi_bounds {X : ℝ} (hQ : 8 ≤ X / Yof X) :
    0 ≤ Iphi X ∧ Iphi X ≤ 0.1 ∧ (∫ s, (pB : ℝ → ℝ) s) / 2 ≤ Iphi X := by
  set Q := X / Yof X
  have Q0 : 0 < Q := by linarith
  unfold Iphi
  refine ⟨integral_nonneg fun s => mul_nonneg pB.nonneg (exp_pos _).le, ?_, ?_⟩
  · calc ∫ s, (pB : ℝ → ℝ) s * exp (s / Q) ≤ ∫ s, (pB : ℝ → ℝ) s := by
          refine integral_mono (pBexp_int Q) pB_int fun s => ?_
          by_cases h : (pB : ℝ → ℝ) s = 0
          · simp [h]
          · have := (pB_supp h).2
            have : exp (s / Q) ≤ 1 := by
              rw [exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) Q0.le
            calc (pB : ℝ → ℝ) s * exp (s / Q) ≤ (pB : ℝ → ℝ) s * 1 :=
                  mul_le_mul_of_nonneg_left this pB.nonneg
              _ = _ := mul_one _
      _ ≤ volume.real (Metric.closedBall (-3.18 : ℝ) pB.rOut) := pB.integral_le_measure_closedBall (μ := volume)
      _ = 0.1 := by
          rw [measureReal_def, Real.volume_closedBall]
          simp only [pB]
          rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  · rw [← integral_div]
    refine integral_mono (pB_int.div_const 2) (pBexp_int Q) fun s => ?_
    by_cases h : (pB : ℝ → ℝ) s = 0
    · simp [h]
    · have := (pB_supp h).1
      have h1 : -(1/2:ℝ) ≤ s / Q := by
        rw [le_div_iff₀ Q0]; nlinarith
      have h2 : (1/2:ℝ) ≤ exp (s / Q) := by
        have := add_one_le_exp (s / Q); linarith
      have := pB.nonneg (x := s)
      show (pB : ℝ → ℝ) s / 2 ≤ (pB : ℝ → ℝ) s * exp (s / Q)
      nlinarith

theorem totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p0 s hp0 ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have pp0 : p0.Prime := hs p0 (mem_insert_self p0 s)
    rw [prod_insert hp0, prod_insert hp0, Nat.totient_mul, Nat.totient_prime pp0, ih hs']
    exact Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes pp0 (hs' p hp)).mpr (fun h => hp0 (h ▸ hp))

/-- `φ(8 d) = 4 prod (l - 1)` for a product `d` of odd primes. -/
theorem totient_8d (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime ∧ l ≠ 2) :
    ((8 * ∏ l ∈ T, l).totient : ℝ) = 4 * ∏ l ∈ T, ((l:ℝ) - 1) := by
  have c8 : Nat.Coprime 8 (∏ l ∈ T, l) := by
    apply Nat.Coprime.prod_right; intro l hl
    have : Nat.Coprime 2 l :=
      (Nat.coprime_primes Nat.prime_two (hT l hl).1).mpr (Ne.symm (hT l hl).2)
    exact (show (8:ℕ) = 2^3 by norm_num) ▸ Nat.Coprime.pow_left 3 this
  rw [Nat.totient_mul c8, totient_prod_primes T (fun l hl => (hT l hl).1)]
  have t8 : Nat.totient 8 = 4 := by decide
  rw [t8]; push_cast
  congr 1
  refine prod_congr rfl fun l hl => ?_
  rw [Nat.cast_sub (hT l hl).1.one_lt.le]; simp

/-- `Sk - Mk` is continuous on `[X, 2X]`. -/
theorem E_cont {X : ℝ} (hX : 0 < X) (N r : ℕ) (a : ℕ → ℝ) :
    ContinuousOn (fun t => Sk bB pB X N r a t - Mk pB X N a t) (Set.Icc X (2*X)) := by
  have sub : Set.Icc X (2*X) ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le hX ht.1
  refine ContinuousOn.sub (f := Sk bB pB X N r a) (g := Mk pB X N a) ?_ ?_
  · unfold Sk
    refine (continuousOn_finsetSum _ fun L _ => continuousOn_finsetSum _ fun q _ => ?_).mono sub
    refine (continuousOn_const.mul (kern_cont X L q) (f := fun _ => a L * lam q)).congr
      (fun s _ => ?_)
    show _ = a L * lam q * kern X L q s
    unfold kern; ring
  · have hc : Continuous (fun t : ℝ => t * Mk pB X N a 1) := continuous_id.mul continuous_const
    exact hc.continuousOn.congr (fun t _ => by
      show Mk pB X N a t = t * Mk pB X N a 1
      unfold Mk; ring)

end Young.Review
