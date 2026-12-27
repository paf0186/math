/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.ReviewB2
import WithBV.Sharp.ReviewEuler
import WithBV.Sharp.ReviewMoments

/-!
# The second moment of smaller-full.tex Appendix B

Proves `ReviewMoments.MomentHyp` from `ArithLS` via (B1), (B2) and the
Euler-product certificates. `BridgeArithLS` supplies the sieve theorem.
The large primes of two colliding triples are counted along `q`
(step `2Δ L'/h`, length `Z/Y`) rather than along `n` as in the paper; this
gives a smaller coefficient.
-/

open Finset ReviewSieve ReviewB2

namespace ReviewSecond

/-- The large primes `q` for `(u,v)` that meet a partner `q'` for `(u',v')` at the same `n`. -/
noncomputable def Npair (W : ℝ) (l u v u' v' : ℕ) : Finset ℕ :=
  (ReviewMoments.progPrimes W (2 ^ (l + 1)) (ReviewMoments.resid l u v)).filter
    (fun q : ℕ => ((ReviewMoments.progPrimes W (2 ^ (l + 1)) (ReviewMoments.resid l u' v')).filter
      (fun q' => q * (u + 2 * v) + 2 * v = q' * (u' + 2 * v') + 2 * v')).Nonempty)

lemma value_mod (l u v q : ℕ) (hL : Odd (u + 2 * v))
    (hq : q % 2 ^ (l + 1) = ReviewMoments.resid l u v % 2 ^ (l + 1)) :
    ((q * (u + 2 * v) + 2 * v : ℕ) : ZMod (2 ^ (l + 1))) = (u : ZMod (2 ^ (l + 1))) := by
  set n := 2 ^ (l + 1)
  have : NeZero n := ⟨by positivity⟩
  have hq' : (q : ZMod n) = ((ReviewMoments.resid l u v : ℕ) : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff' q _ n).mpr hq
  have hcop : Nat.Coprime (u + 2 * v) n := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hL)
  have hinv := ZMod.coe_mul_inv_eq_one (u + 2 * v) hcop
  rw [Nat.cast_add, Nat.cast_mul, hq']
  unfold ReviewMoments.resid
  rw [ZMod.natCast_zmod_val]
  push_cast at hinv ⊢
  linear_combination (2 * (u : ZMod n)) * hinv

lemma odd_of_dvd_odd {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a := hb.of_dvd_nat h

/-- A collision forces `u ≡ u' (mod 2Δh)` and `v ≡ v' (mod h)`, `h = (L, L')`. -/
lemma Npair_cong {W : ℝ} {l u v u' v' : ℕ} (hL : Odd (u + 2 * v)) (hL' : Odd (u' + 2 * v'))
    (hne : (Npair W l u v u' v').Nonempty) :
    ((2 ^ (l + 1) * Nat.gcd (u + 2 * v) (u' + 2 * v') : ℕ) : ℤ) ∣ (u : ℤ) - u' ∧
    (Nat.gcd (u + 2 * v) (u' + 2 * v') : ℤ) ∣ (v : ℤ) - v' := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hq1, q', hq'f⟩ := mem_filter.mp hq
  obtain ⟨hq', he⟩ := mem_filter.mp hq'f
  simp only [ReviewMoments.progPrimes, mem_filter] at hq1 hq'
  have m1 := value_mod l u v q hL hq1.2.2
  have m2 := value_mod l u' v' q' hL' hq'.2.2
  rw [he] at m1
  have hn : ((2 ^ (l + 1) : ℕ) : ℤ) ∣ (u : ℤ) - u' := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mp (m1.symm.trans m2)
    have := (Nat.modEq_iff_dvd).mp this
    rw [← dvd_neg]; simpa using this
  set h := Nat.gcd (u + 2 * v) (u' + 2 * v')
  have hodd : Odd h := odd_of_dvd_odd (Nat.gcd_dvd_left _ _) hL
  have h1 : (h : ℤ) ∣ ((u + 2 * v : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have h2 : (h : ℤ) ∣ ((u' + 2 * v' : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have heZ : (q : ℤ) * ((u + 2 * v : ℕ) : ℤ) + 2 * v = q' * ((u' + 2 * v' : ℕ) : ℤ) + 2 * v' := by
    exact_mod_cast he
  have h2v : (h : ℤ) ∣ 2 * ((v : ℤ) - v') := by
    have : 2 * ((v : ℤ) - v') = q' * ((u' + 2 * v' : ℕ) : ℤ) - q * ((u + 2 * v : ℕ) : ℤ) := by
      linarith
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  have hc2 : IsCoprime (h : ℤ) 2 := by
    have := Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hodd)
    simpa using this
  have hv : (h : ℤ) ∣ (v : ℤ) - v' := hc2.dvd_of_dvd_mul_left h2v
  have hu : (h : ℤ) ∣ (u : ℤ) - u' := by
    have : (u : ℤ) - u' = (((u + 2 * v : ℕ) : ℤ) - ((u' + 2 * v' : ℕ) : ℤ)) - 2 * ((v : ℤ) - v') := by
      push_cast; ring
    rw [this]; exact dvd_sub (dvd_sub h1 h2) (dvd_mul_of_dvd_right hv _)
  have hcop : IsCoprime ((2 ^ (l + 1) : ℕ) : ℤ) (h : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd))
  refine ⟨?_, hv⟩
  push_cast at hn hcop ⊢
  exact hcop.mul_dvd hn hu

lemma FK_two_pow (k : ℕ) : FK (2 ^ k) = 1 := by
  unfold FK
  rw [Finset.prod_eq_one]
  intro p hp
  obtain ⟨hp1, hp5⟩ := mem_filter.mp hp
  have := Nat.prime_of_mem_primeFactors hp1
  have h2 : p ∣ 2 ^ k := Nat.dvd_of_mem_primeFactors hp1
  have := (Nat.prime_dvd_prime_iff_eq this Nat.prime_two).mp (this.dvd_of_dvd_pow h2)
  omega

lemma FK_two_pow_mul (k n : ℕ) (hn : n ≠ 0) : FK (2 ^ k * n) ≤ FK n := by
  have := FK_mul_le (2 ^ k) n (by positivity) hn
  rwa [FK_two_pow, one_mul] at this

set_option maxHeartbeats 1000000 in
/-- The large-prime pair count for one quadruple, by (B1) along `q`. -/
theorem Npair_card (ls : ArithLS) (l u v u' v' : ℕ) (W : ℝ)
    (hL : Odd (u + 2 * v)) (hL' : Odd (u' + 2 * v')) (hvv : v ≠ v')
    (U : ℕ) (hUdef : U = (⌊2 * W⌋₊ - ⌊W⌋₊) /
      (2 ^ (l + 1) * ((u' + 2 * v') / Nat.gcd (u + 2 * v) (u' + 2 * v'))) + 1)
    (hU : (10 : ℝ) ^ 8 ≤ Real.log U) (hX : Real.sqrt U ≤ ⌊W⌋₊) :
    ((Npair W l u v u' v').card : ℝ) ≤
      73 * U * (FK (u + 2 * v) * FK (u' + 2 * v') * FK ((v : ℤ) - v').natAbs) ^ 2 /
        Real.log U ^ 2 := by
  set L := u + 2 * v with hLdef
  set L' := u' + 2 * v' with hL'def
  set h := Nat.gcd L L' with hhdef
  set n : ℕ := 2 ^ (l + 1) with hndef
  have hlog : 0 < Real.log U := by linarith
  have hF : 0 ≤ (FK L * FK L' * FK ((v : ℤ) - v').natAbs) := by
    have := FK_pos L; have := FK_pos L'; have := FK_pos ((v : ℤ) - v').natAbs; positivity
  rcases (Npair W l u v u' v').eq_empty_or_nonempty with hE | hne
  · rw [hE, card_empty, Nat.cast_zero]; positivity
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨hq01, q0', hq0'f⟩ := mem_filter.mp hq0
  obtain ⟨hq0', he0⟩ := mem_filter.mp hq0'f
  have hL0 : 0 < L := hL.pos
  have hL'0 : 0 < L' := hL'.pos
  have hh0 : 0 < h := Nat.gcd_pos_of_pos_left _ hL0
  have hn0 : 0 < n := by positivity
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right L L'
  obtain ⟨c', hc'⟩ := Nat.gcd_dvd_left L L'
  have hcdiv : L' / h = c := by rw [hc]; exact Nat.mul_div_cancel_left c hh0
  have hc'div : L / h = c' := by rw [hc']; exact Nat.mul_div_cancel_left c' hh0
  rw [hcdiv] at hUdef
  have hcop : Nat.Coprime c c' := by
    have := Nat.coprime_div_gcd_div_gcd (m := L) (n := L') hh0
    rw [hcdiv, hc'div] at this; exact this.symm
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc; omega
    · exact h0
  have hc'0 : 0 < c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · rw [h0, mul_zero] at hc'; omega
    · exact h0
  have hcodd : Odd c := odd_of_dvd_odd (Dvd.intro_left _ hc.symm) hL'
  have hcZ : (L' : ℤ) = h * c := by exact_mod_cast hc
  have hc'Z : (L : ℤ) = h * c' := by exact_mod_cast hc'
  set s : ℕ := n * c with hsdef
  set s2 : ℕ := n * c' with hs2def
  have hs0 : 0 < s := Nat.mul_pos hn0 hc0
  have hs20 : 0 < s2 := Nat.mul_pos hn0 hc'0
  have he0Z : (q0 : ℤ) * L + 2 * v = q0' * L' + 2 * v' := by exact_mod_cast he0
  set det : ℤ := (s : ℤ) * q0' - (s2 : ℤ) * q0 with hdetdef
  have hdeth : det * h = n * (2 * ((v : ℤ) - v')) := by
    simp only [hdetdef, hsdef, hs2def]; push_cast
    linear_combination (-(n : ℤ)) * he0Z - (n : ℤ) * q0' * hcZ + (n : ℤ) * q0 * hc'Z
  have hdet0 : det ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdeth
    have hv0 : (v : ℤ) - v' ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hvv)
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
    exact (mul_ne_zero hn' (mul_ne_zero two_ne_zero hv0)) hdeth.symm
  set a : Fin 2 → ℤ := ![(s : ℤ), (s2 : ℤ)] with hadef
  set b : Fin 2 → ℤ := ![(q0 : ℤ), (q0' : ℤ)] with hbdef
  set K : ℕ := ((s : ℤ) * s2 * det).natAbs with hKdef
  have hK0 : K ≠ 0 := by
    simp only [hKdef, Int.natAbs_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hs0.ne') (by exact_mod_cast hs20.ne')) hdet0
  have hgood : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ K →
      (∀ i, ¬ (p : ℤ) ∣ a i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)) := by
    intro p _ _ hpK
    have hK : ∀ t : ℤ, t ∣ (s : ℤ) * s2 * det → ¬ (p : ℤ) ∣ t := by
      intro t ht hpt
      exact hpK (Int.natCast_dvd.mp (dvd_trans hpt ht))
    refine ⟨fun i => ?_, fun i i' hii => ?_⟩
    · fin_cases i
      · exact hK _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      · exact hK _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · fin_cases i <;> fin_cases i'
      · exact absurd rfl hii
      · apply hK; refine Dvd.intro ((s : ℤ) * s2) ?_; simp [hadef, hbdef, hdetdef]; ring
      · apply hK; refine Dvd.intro (-(s : ℤ) * s2) ?_; simp [hadef, hbdef, hdetdef]; ring
      · exact absurd rfl hii
  -- members are `q0 + s x` with partner `q0' + s2 x`
  have key : ∀ q ∈ Npair W l u v u' v', ∃ x : ℤ, (q : ℤ) = s * x + q0 ∧
      ∃ q' ∈ ReviewMoments.progPrimes W (2 ^ (l + 1)) (ReviewMoments.resid l u' v'),
        (q' : ℤ) = s2 * x + q0' := by
    intro q hq
    obtain ⟨hq1, q', hq'f⟩ := mem_filter.mp hq
    obtain ⟨hq', he⟩ := mem_filter.mp hq'f
    have hq1' := hq1
    simp only [ReviewMoments.progPrimes, mem_filter, mem_Ioc] at hq1 hq01
    have heZ : (q : ℤ) * L + 2 * v = q' * L' + 2 * v' := by exact_mod_cast he
    have hn1 : (n : ℤ) ∣ (q : ℤ) - q0 := by
      have : q % n = q0 % n := by rw [hq1.2.2, hq01.2.2]
      have := (Nat.modEq_iff_dvd).mp this.symm
      simpa using this
    have hrel : ((q : ℤ) - q0) * c' = ((q' : ℤ) - q0') * c := by
      have hh : (h : ℤ) ≠ 0 := by exact_mod_cast hh0.ne'
      have : (((q : ℤ) - q0) * c' - ((q' : ℤ) - q0') * c) * h = 0 := by
        linear_combination heZ - he0Z - ((q : ℤ) - q0) * hc'Z + ((q' : ℤ) - q0') * hcZ
      have := (mul_eq_zero.mp this).resolve_right hh
      linarith
    have hd1 : (c : ℤ) ∣ (q : ℤ) - q0 := by
      have hcp : IsCoprime (c : ℤ) (c' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      apply hcp.dvd_of_dvd_mul_right
      rw [hrel]; exact dvd_mul_left _ _
    have hcopn : IsCoprime (n : ℤ) (c : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hcodd))
    obtain ⟨x, hx⟩ : (s : ℤ) ∣ (q : ℤ) - q0 := by
      simp only [hsdef]; push_cast; exact hcopn.mul_dvd hn1 hd1
    refine ⟨x, by linarith, q', hq', ?_⟩
    have hcZ0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hx' : (q : ℤ) - q0 = (n : ℤ) * c * x := by rw [hx, hsdef]; push_cast; ring
    have hs2' : (s2 : ℤ) = n * c' := by rw [hs2def]; push_cast; ring
    have : ((q' : ℤ) - q0' - s2 * x) * c = 0 := by
      rw [hs2']; linear_combination -hrel + (c' : ℤ) * hx'
    have := (mul_eq_zero.mp this).resolve_right hcZ0
    linarith
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs0.ne'
  set M : ℤ := ((⌊W⌋₊ : ℤ) - q0) / s with hMdef
  have hsub : (Npair W l u v u' v').card ≤ (formSet a b M U (Real.sqrt U)).card := by
    apply Finset.card_le_card_of_injOn (fun q : ℕ => ((q : ℤ) - q0) / s)
    · intro q hq
      obtain ⟨x, hqx, q', hq', hq'x⟩ := key q hq
      have hq1 := (mem_filter.mp hq).1
      simp only [ReviewMoments.progPrimes, mem_filter, mem_Ioc] at hq1 hq'
      have hxdef : ((q : ℤ) - q0) / s = x := by
        rw [hqx, add_sub_cancel_right]; exact Int.mul_ediv_cancel_left x hs'
      simp only [Finset.mem_coe]
      rw [hxdef]
      simp only [formSet, mem_filter, mem_Ioc]
      have hsq : Real.sqrt U < (q : ℝ) := by
        have : (⌊W⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast hq1.1.1
        linarith
      have hsq' : Real.sqrt U < (q' : ℝ) := by
        have : (⌊W⌋₊ : ℝ) + 1 ≤ q' := by exact_mod_cast hq'.1.1
        linarith
      have hsx : (s : ℤ) * x = (q : ℤ) - q0 := by linarith
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- M < x
        have h1 : (⌊W⌋₊ : ℤ) < q := by exact_mod_cast hq1.1.1
        have h2 : M * s ≤ (⌊W⌋₊ : ℤ) - q0 := Int.ediv_mul_le _ hs'
        by_contra hc; push_neg at hc
        have : x * s ≤ M * s := mul_le_mul_of_nonneg_right hc (by positivity)
        nlinarith
      · -- x ≤ M + U
        have h1 : (q : ℤ) ≤ ⌊2 * W⌋₊ := by exact_mod_cast hq1.1.2
        have hfl : ⌊W⌋₊ ≤ ⌊2 * W⌋₊ := by
          have : (⌊W⌋₊ : ℤ) < ⌊2 * W⌋₊ := by
            have : (⌊W⌋₊ : ℤ) < q := by exact_mod_cast hq1.1.1
            linarith
          omega
        have hdm := Int.ediv_mul_add_emod ((⌊W⌋₊ : ℤ) - q0) s
        have hmod := Int.emod_lt_of_pos ((⌊W⌋₊ : ℤ) - q0) (show (0 : ℤ) < s by exact_mod_cast hs0)
        have hmod0 := Int.emod_nonneg ((⌊W⌋₊ : ℤ) - q0) hs'
        have hUZ : ((U : ℕ) : ℤ) = ((⌊2 * W⌋₊ : ℤ) - ⌊W⌋₊) / s + 1 := by
          rw [hUdef]; push_cast [hfl]; rfl
        rw [hUZ]
        have key2 : (x - M - 1) * s ≤ (⌊2 * W⌋₊ : ℤ) - ⌊W⌋₊ := by nlinarith
        have := (Int.le_ediv_iff_mul_le (by exact_mod_cast hs0)).mpr key2
        linarith
      · intro i
        fin_cases i
        · simp only [hadef, hbdef, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          rw [← hqx]
          refine ⟨by exact_mod_cast hq1.2.1.pos, by simpa using hq1.2.1, by exact_mod_cast hsq⟩
        · simp only [hadef, hbdef, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [← hq'x]
          refine ⟨by exact_mod_cast hq'.2.1.pos, by simpa using hq'.2.1, by exact_mod_cast hsq'⟩
    · intro q1 hq1 q2 hq2 heq
      simp only at heq
      obtain ⟨x1, hx1, -⟩ := key q1 hq1
      obtain ⟨x2, hx2, -⟩ := key q2 hq2
      rw [hx1, hx2, add_sub_cancel_right, add_sub_cancel_right, Int.mul_ediv_cancel_left _ hs',
        Int.mul_ediv_cancel_left _ hs'] at heq
      have : (q1 : ℤ) = q2 := by rw [hx1, hx2, heq]
      exact_mod_cast this
  have hB1 := B1 ls 2 (Or.inr rfl) K hK0 a b hgood M U hU
  -- F(K) ≤ F(L) F(L') F(v - v')
  have hFK : FK K ≤ FK L * FK L' * FK ((v : ℤ) - v').natAbs := by
    set d := ((v : ℤ) - v').natAbs
    have hd0 : d ≠ 0 := by
      simp only [d, Int.natAbs_ne_zero, sub_ne_zero]; exact_mod_cast hvv
    have hKdvd : K ∣ 2 ^ (3 * (l + 1) + 1) * (L * L' * d) := by
      have hKh : (K : ℤ) * (h : ℤ) ^ 3 = ((2 ^ (3 * (l + 1) + 1) * (L * L' * d) : ℕ) : ℤ) := by
        have hKabs : (K : ℤ) = |(s : ℤ) * s2 * det| := Int.natCast_natAbs _
        have hdabs : (d : ℤ) = |(v : ℤ) - v'| := Int.natCast_natAbs _
        have hpos : (0 : ℤ) ≤ (h : ℤ) ^ 3 := by positivity
        rw [hKabs, ← abs_of_nonneg hpos, ← abs_mul]
        have : (s : ℤ) * s2 * det * (h : ℤ) ^ 3 =
            ((s : ℤ) * h) * ((s2 : ℤ) * h) * (det * h) := by ring
        rw [this, hdeth]
        have e1 : (s : ℤ) * h = n * L' := by simp only [hsdef]; push_cast; rw [hcZ]; ring
        have e2 : (s2 : ℤ) * h = n * L := by simp only [hs2def]; push_cast; rw [hc'Z]; ring
        rw [e1, e2]
        have hn : (n : ℤ) = 2 ^ (l + 1) := by simp [hndef]
        rw [hn, show (2 : ℤ) ^ (l + 1) * (L' : ℤ) * (2 ^ (l + 1) * (L : ℤ)) * (2 ^ (l + 1) * (2 * ((v : ℤ) - v'))) =
          (2 ^ (3 * (l + 1) + 1) * ((L : ℤ) * L')) * ((v : ℤ) - v') by ring]
        rw [abs_mul, abs_of_nonneg (by positivity), ← hdabs]; push_cast; ring
      have : (K : ℤ) ∣ ((2 ^ (3 * (l + 1) + 1) * (L * L' * d) : ℕ) : ℤ) := ⟨_, hKh.symm⟩
      exact_mod_cast this
    have hX0 : L * L' * d ≠ 0 := by positivity
    calc FK K ≤ FK (2 ^ (3 * (l + 1) + 1) * (L * L' * d)) := FK_mono _ _ (by positivity) hKdvd
      _ ≤ FK (L * L' * d) := FK_two_pow_mul _ _ hX0
      _ ≤ FK (L * L') * FK d := FK_mul_le _ _ (by positivity) hd0
      _ ≤ FK L * FK L' * FK d := by
          apply mul_le_mul_of_nonneg_right (FK_mul_le _ _ hL0.ne' hL'0.ne') (FK_pos d).le
  have hFK2 : FK K ^ 2 ≤ (FK L * FK L' * FK ((v : ℤ) - v').natAbs) ^ 2 :=
    pow_le_pow_left₀ (FK_pos K).le hFK 2
  calc ((Npair W l u v u' v').card : ℝ) ≤ (formSet a b M U (Real.sqrt U)).card := by
        exact_mod_cast hsub
    _ ≤ 73 * U * FK K ^ 2 / Real.log U ^ 2 := by simpa using hB1
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hFK2 (by positivity)

end ReviewSecond
