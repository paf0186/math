/- Source: claude-review-base, Expand.lean. -/
import Young.SieveWeight

/-! Young 2612.08633, Lemma 5.2, first half: expansion of `G(|x - z|)^J` over
squarefree divisors, split at a cutoff `E`. -/

open Finset
namespace Young.Sieve

/-- Distance on ℕ. -/
def dist' (x z : ℕ) : ℕ := x - z + (z - x)

lemma dvd_dist'_iff {e x z : ℕ} : e ∣ dist' x z ↔ x ≡ z [MOD e] := by
  unfold dist'
  rcases le_total z x with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    exact (Nat.modEq_iff_dvd' h).symm.trans ⟨fun h' => h'.symm, fun h' => h'.symm⟩
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    exact (Nat.modEq_iff_dvd' h).symm

/-- Sum over squarefree divisors of a product over prime factors. -/
theorem sum_sqfree_divisors (f : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∑ e ∈ n.divisors with Squarefree e, ∏ p ∈ e.primeFactors, f p
      = ∏ p ∈ n.primeFactors, (1 + f p) := by
  rw [prod_one_add]
  have hs : ∀ s ∈ n.primeFactors.powerset, ∀ p ∈ s, p.Prime := fun s hs p hp =>
    Nat.prime_of_mem_primeFactors (mem_powerset.1 hs hp)
  refine sum_nbij' Nat.primeFactors (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, Nat.mem_divisors] at he
    exact mem_powerset.2 (Nat.primeFactors_mono he.1.1 hn)
  · intro s h
    have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.1 h)).trans
      (Nat.prod_primeFactors_dvd n)
    refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd, hn⟩, ?_⟩
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.1 <|
        (Nat.coprime_primes (hs s h p hp) (hs s h q hq)).2 hpq)
      fun p hp => (hs s h p hp).prime.squarefree
  · intro e he
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.1 he).2
  · intro s h
    exact Nat.primeFactors_prod (hs s h)
  · intro e _
    rfl

/-- The large divisors of one point contribute at most `(1+B)^ω(d)/E`. -/
theorem tail_le (J : ℕ) {d : ℕ} (hd : d ≠ 0) {E : ℕ} (hE : 0 < E) :
    ∑ e ∈ d.divisors with Squarefree e ∧ E < e, coeff J e
      ≤ (1 + 4*5^J : ℝ) ^ #d.primeFactors / E := by
  have hE' : (0:ℝ) < E := by exact_mod_cast hE
  calc _ ≤ ∑ e ∈ d.divisors with Squarefree e ∧ E < e, (4*5^J : ℝ) ^ #e.primeFactors / E := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨-, sq, lt⟩ := mem_filter.1 he
        have he0 : (0:ℝ) < e := by exact_mod_cast (show 0 < e by omega)
        refine (coeff_le J sq).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) hE' (by exact_mod_cast lt.le)
    _ ≤ ∑ e ∈ d.divisors with Squarefree e, (4*5^J : ℝ) ^ #e.primeFactors / E := by
        refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => by positivity)
        obtain ⟨h1, h2, -⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨h1, h2⟩
    _ = (∑ e ∈ d.divisors with Squarefree e, ∏ p ∈ e.primeFactors, (4*5^J : ℝ)) / E := by
        rw [sum_div]; simp
    _ = _ := by rw [sum_sqfree_divisors _ hd]; simp

/-- Expansion with cutoff: the point `x = z` (weight one), the small divisors
counted by congruence classes, and the large-divisor tail. -/
theorem expand_le (J : ℕ) (S : Finset ℕ) (z : ℕ) {E : ℕ} (hE : 0 < E) :
    ∑ x ∈ S, G (dist' x z) ^ J
      ≤ 1 + ∑ e ∈ Icc 1 E with Squarefree e, coeff J e * #{x ∈ S | x ≡ z [MOD e]}
        + ∑ x ∈ S, (1 + 4*5^J : ℝ) ^ #(dist' x z).primeFactors / E := by
  classical
  have hsplit := sum_filter_add_sum_filter_not S (fun x => x = z) (fun x => G (dist' x z) ^ J)
  rw [← hsplit]
  have one : ∑ x ∈ S with x = z, G (dist' x z) ^ J ≤ 1 := by
    rcases Finset.eq_empty_or_nonempty (S.filter fun x => x = z) with h | h
    · rw [h]; simp
    · have : S.filter (fun x => x = z) = {z} := by
        ext x; simp only [mem_filter, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; obtain ⟨y, hy⟩ := h; have := (mem_filter.1 hy); exact ⟨this.2 ▸ this.1, rfl⟩
      rw [this, sum_singleton]
      simp [dist', G]
  have rest : ∑ x ∈ S with ¬x = z, G (dist' x z) ^ J
      ≤ ∑ x ∈ S with ¬x = z, (∑ e ∈ Icc 1 E with Squarefree e,
          if x ≡ z [MOD e] then coeff J e else 0)
        + ∑ x ∈ S with ¬x = z, (1 + 4*5^J : ℝ) ^ #(dist' x z).primeFactors / E := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hne : dist' x z ≠ 0 := by
      have := (mem_filter.1 hx).2; unfold dist'; omega
    have small : ∑ e ∈ (dist' x z).divisors with Squarefree e ∧ ¬E < e, coeff J e
        ≤ ∑ e ∈ Icc 1 E with Squarefree e, if x ≡ z [MOD e] then coeff J e else 0 := by
      have key : ∑ e ∈ (dist' x z).divisors with Squarefree e ∧ ¬E < e, coeff J e
          = ∑ e ∈ Icc 1 E with Squarefree e ∧ e ∣ dist' x z, coeff J e := by
        refine sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨⟨h1, -⟩, h2, h3⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero hne), by omega⟩, h2, h1⟩
        · rintro ⟨⟨-, h1⟩, h2, h3⟩
          exact ⟨⟨h3, hne⟩, h2, by omega⟩
      rw [key, ← filter_filter, sum_filter]
      refine sum_le_sum fun e _ => ?_
      by_cases h : e ∣ dist' x z
      · rw [if_pos (dvd_dist'_iff.1 h), if_pos h]
      · rw [if_neg h]; split_ifs <;> simp [coeff_nonneg]
    have split := sum_filter_add_sum_filter_not ((dist' x z).divisors.filter Squarefree)
      (fun e => E < e) (coeff J)
    rw [filter_filter, filter_filter] at split
    rw [G_pow_eq_sum J hne, ← split]
    linarith [tail_le J hne hE]
  have swap : ∑ x ∈ S with ¬x = z, (∑ e ∈ Icc 1 E with Squarefree e,
        if x ≡ z [MOD e] then coeff J e else 0)
      ≤ ∑ e ∈ Icc 1 E with Squarefree e, coeff J e * #{x ∈ S | x ≡ z [MOD e]} := by
    rw [sum_comm]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_filter]
    refine mul_le_mul_of_nonneg_left ?_ (coeff_nonneg J e)
    exact_mod_cast card_le_card fun x hx => by
      simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
  have tailS : ∑ x ∈ S with ¬x = z, (1 + 4*5^J : ℝ) ^ #(dist' x z).primeFactors / E
      ≤ ∑ x ∈ S, (1 + 4*5^J : ℝ) ^ #(dist' x z).primeFactors / E :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  linarith

end Young.Sieve
