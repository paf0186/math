/- Source: claude-lean-analytic, Young/Explicit3/SApprox.lean. -/
/-
The single-arc approximation of `S N` from a uniform bound on the progression errors, cut out
of `single_arc_S_approx` (Young/Circle/VinogradovMajorArcEval.lean, ported from
nil-commits/Arithmetica4 @7761646c, Apache-2.0) so that an explicit error can be supplied.
The helper lemmas are copies of that file's private lemmas.
-/
import WithBV.Circle.VinogradovMajorArcEval

open Real Complex Finset

namespace RHDirect.Vinogradov.Explicit

open RHDirect.Vinogradov

noncomputable section

/-- Step difference bound: `‖e ((n + 1) * β) - e (n * β)‖ ≤ 2 * π * |β|`. -/
lemma norm_e_step_diff (n : ℕ) (β : ℝ) :
    ‖e (((n + 1 : ℕ) : ℝ) * β) - e ((n : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  have h1 : e (((n + 1 : ℕ) : ℝ) * β) - e ((n : ℝ) * β) =
      e ((n : ℝ) * β) * (e β - 1) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, e_add]
    ring
  rw [h1, norm_mul, norm_e, one_mul]
  exact norm_e_sub_one_le β

/-- For a non-coprime residue `r < q` (`q ≠ 0`), at most one prime `p` has `p % q = r`,
and any such prime satisfies `p ≤ q`, giving `‖thetaAP_twist q r N β‖ ≤ log q`. -/
lemma norm_thetaAP_twist_noncoprime_le {q r N : ℕ} (β : ℝ) (hq : q ≠ 0)
    (hr : r < q) (hncop : ¬ Nat.Coprime r q) :
    ‖thetaAP_twist q r N β‖ ≤ Real.log (q : ℝ) := by
  rw [thetaAP_twist_fiber q r N β hr]
  set s := ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => p % q = r)
  have huniq : ∀ p ∈ s, p = if r = 0 then q else r := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp_mod : p % q = r := (Finset.mem_filter.mp hp).2
    have hnotcop_pq : ¬ Nat.Coprime p q := by
      intro hcop
      apply hncop
      rw [← hp_mod, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
      exact hcop.symm
    have hpdvd : p ∣ q := by
      by_contra hndvd
      exact hnotcop_pq (hp_prime.coprime_iff_not_dvd.mpr hndvd)
    have hp_le : p ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpdvd
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      have hqdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      exact Nat.dvd_antisymm hpdvd hqdvd
    · simp only [hr0, ↓reduceIte]
      have hp_lt : p < q := by
        rcases eq_or_lt_of_le hp_le with rfl | hlt
        · simp [Nat.mod_self] at hp_mod; omega
        · exact hlt
      rw [Nat.mod_eq_of_lt hp_lt] at hp_mod
      exact hp_mod
  have hsub : s ⊆ {if r = 0 then q else r} := fun p hp => Finset.mem_singleton.mpr (huniq p hp)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  by_cases hs : s = ∅
  · rw [hs, Finset.sum_empty, norm_zero]
    exact Real.log_nonneg hq1
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hseq : s = {p₀} := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_singleton]
        rw [huniq p hp, huniq p₀ hp₀]
      · intro hp
        rw [Finset.mem_singleton] at hp
        rwa [hp]
    rw [hseq, Finset.sum_singleton, norm_mul, norm_e, mul_one, Complex.norm_real]
    have hp₀_prime : p₀.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).2
    have hp₀_le : p₀ ≤ q := by
      have := huniq p₀ hp₀
      split_ifs at this <;> omega
    have hlog_nn : 0 ≤ Real.log (p₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hp₀_prime.one_lt.le)
    rw [Real.norm_of_nonneg hlog_nn]
    exact Real.log_le_log (by exact_mod_cast hp₀_prime.pos) (by exact_mod_cast hp₀_le)

/-- Trivial upper bound: `0 ≤ chebyshevThetaAP q r n ≤ n * log n` (for `n ≥ 1`, and `≤ n * log N` for `n ≤ N`). -/
lemma chebyshevThetaAP_le_mul_log {q r n N : ℕ} (hn : n ≤ N) (hN : 1 ≤ N) :
    Stage2DirichletAP.chebyshevThetaAP q r n ≤ (n : ℝ) * Real.log (N : ℝ) := by
  unfold Stage2DirichletAP.chebyshevThetaAP
  rw [Nat.floor_natCast]
  have h0 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h0, Finset.sum_insert (by simp)]
  simp only [Nat.not_prime_zero, false_and, ↓reduceIte, zero_add]
  calc ∑ k ∈ Finset.Icc 1 n, (if k.Prime ∧ k ≡ r [MOD q] then Real.log (k : ℝ) else 0)
      ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2.trans hn
        split_ifs
        · exact Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkN)
        · exact Real.log_nonneg (by exact_mod_cast hN)
    _ = (n : ℝ) * Real.log (N : ℝ) := by
        simp [Nat.card_Icc]

lemma chebyshevThetaAP_nonneg (q r n : ℕ) :
    0 ≤ Stage2DirichletAP.chebyshevThetaAP q r n := by
  unfold Stage2DirichletAP.chebyshevThetaAP
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)
  · exact le_rfl


/-- `‖S N (a/q + β) - (μ(q)/φ(q)) v N β‖ ≤ 10 T² (1 + M)` when `q ≤ T`, `N |β| ≤ T` and every
progression error `|θ(n; q, r) - n/φ(q)|`, `n ≤ N`, `r` coprime to `q`, is at most `M`. -/
theorem S_approx_of_err {N q a : ℕ} {β T M : ℝ} (hq0 : q ≠ 0) (ha : Nat.Coprime a q)
    (T1 : 1 ≤ T) (qT : (q : ℝ) ≤ T) (βT : N * |β| ≤ T) (M0 : 0 ≤ M)
    (err : ∀ r, Nat.Coprime r q → ∀ n ≤ N,
      |Stage2DirichletAP.chebyshevThetaAP q r n - n / q.totient| ≤ M) :
    ‖S N ((a : ℝ) / (q : ℝ) + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * v N β‖ ≤
      10 * T ^ 2 * (1 + M) := by
  -- the exact identity
  rw [S_single_arc_approx N a q β hq0 ha, add_assoc, add_sub_cancel_left]
  have hX : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖e (((r : ℝ) * a) / q) *
        (-(1 : ℂ) / (q.totient : ℂ) +
          ((Stage2DirichletAP.chebyshevThetaAP q r N : ℂ) - (N : ℂ) / (q.totient : ℂ)) *
            e ((N : ℝ) * β) -
          ∑ n ∈ Finset.range N,
            ((Stage2DirichletAP.chebyshevThetaAP q r n : ℂ) - (n : ℂ) / (q.totient : ℂ)) *
              (e (((n + 1) : ℝ) * β) - e ((n : ℝ) * β)))‖ ≤ 1 + M + 2 * Real.pi * T * M := by
    intro r hr
    have hrc := (Finset.mem_filter.mp hr).2
    rw [norm_mul, norm_e, one_mul]
    have tq : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have a1 : ‖-(1 : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_neg, norm_one, Complex.norm_natCast]
      exact div_le_one_of_le₀ tq (by positivity)
    have cast : ∀ n : ℕ, ((Stage2DirichletAP.chebyshevThetaAP q r n : ℂ) - (n : ℂ) / (q.totient : ℂ)) =
        ((Stage2DirichletAP.chebyshevThetaAP q r n - n / q.totient : ℝ) : ℂ) := by
      intro n; push_cast; ring
    have a2 : ‖((Stage2DirichletAP.chebyshevThetaAP q r N : ℂ) - (N : ℂ) / (q.totient : ℂ)) *
        e ((N : ℝ) * β)‖ ≤ M := by
      rw [norm_mul, norm_e, mul_one, cast, Complex.norm_real, Real.norm_eq_abs]
      exact err r hrc N le_rfl
    have a3 : ‖∑ n ∈ Finset.range N,
        ((Stage2DirichletAP.chebyshevThetaAP q r n : ℂ) - (n : ℂ) / (q.totient : ℂ)) *
          (e (((n + 1) : ℝ) * β) - e ((n : ℝ) * β))‖ ≤ 2 * Real.pi * T * M := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _n ∈ Finset.range N, M * (2 * Real.pi * |β|) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, cast, Complex.norm_real, Real.norm_eq_abs]
            have := norm_e_step_diff n β
            push_cast at this
            exact mul_le_mul (err r hrc n (Finset.mem_range.mp hn).le) this (norm_nonneg _) M0
        _ = 2 * Real.pi * (N * |β|) * M := by rw [Finset.sum_const, Finset.card_range]; simp; ring
        _ ≤ 2 * Real.pi * T * M := by gcongr
    calc _ ≤ ‖-(1 : ℂ) / (q.totient : ℂ)‖ + ‖((Stage2DirichletAP.chebyshevThetaAP q r N : ℂ) -
            (N : ℂ) / (q.totient : ℂ)) * e ((N : ℝ) * β)‖ + ‖∑ n ∈ Finset.range N,
            ((Stage2DirichletAP.chebyshevThetaAP q r n : ℂ) - (n : ℂ) / (q.totient : ℂ)) *
              (e (((n + 1) : ℝ) * β) - e ((n : ℝ) * β))‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have hY : ∀ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ‖e (((r : ℝ) * a) / q) * thetaAP_twist q r N β‖ ≤ T := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    rw [norm_mul, norm_e, one_mul]
    refine (norm_thetaAP_twist_noncoprime_le β hq0 (Finset.mem_range.mp hr1) hr2).trans ?_
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < q by exact_mod_cast (show 0 < q by omega))
    linarith
  have cardq : ∀ P : ℕ → Prop, [DecidablePred P] → (((Finset.range q).filter P).card : ℝ) ≤ T :=
    fun P _ => by
      have := Finset.card_filter_le (Finset.range q) P
      rw [Finset.card_range] at this
      exact (Nat.cast_le.mpr this).trans qT
  have bound : ‖(∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        e (((r : ℝ) * a) / q) *
        (-(1 : ℂ) / (q.totient : ℂ) +
          ((Stage2DirichletAP.chebyshevThetaAP q r N : ℂ) - (N : ℂ) / (q.totient : ℂ)) *
            e ((N : ℝ) * β) -
          ∑ n ∈ Finset.range N,
            ((Stage2DirichletAP.chebyshevThetaAP q r n : ℂ) - (n : ℂ) / (q.totient : ℂ)) *
              (e (((n + 1) : ℝ) * β) - e ((n : ℝ) * β)))) +
      ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
        e (((r : ℝ) * a) / q) * thetaAP_twist q r N β‖ ≤
        T * (1 + M + 2 * Real.pi * T * M) + T * T := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hX).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (cardq _) (by positivity)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hY).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (cardq _) (by positivity)
  refine bound.trans ?_
  have pi7 : Real.pi < 4 := Real.pi_lt_four
  have TT : T * (1 + M + 2 * Real.pi * T * M) + T * T ≤ 10 * T ^ 2 * (1 + M) := by
    have a1 : T ≤ T ^ 2 := by nlinarith
    have a2 : T * M ≤ T ^ 2 * M := mul_le_mul_of_nonneg_right a1 M0
    have a4 : 0 ≤ T ^ 2 * M := by positivity
    have a3 : Real.pi * (T ^ 2 * M) ≤ 4 * (T ^ 2 * M) := mul_le_mul_of_nonneg_right pi7.le a4
    have ex : T * (1 + M + 2 * Real.pi * T * M) + T * T =
        T + T * M + 2 * (Real.pi * (T ^ 2 * M)) + T ^ 2 := by ring
    have ex2 : 10 * T ^ 2 * (1 + M) = 10 * T ^ 2 + 10 * (T ^ 2 * M) := by ring
    rw [ex, ex2]
    linarith
  exact TT

end

end RHDirect.Vinogradov.Explicit
