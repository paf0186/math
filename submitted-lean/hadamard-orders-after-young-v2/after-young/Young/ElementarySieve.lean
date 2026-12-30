import Young.SieveLog
import Young.SieveGram
import Young.SieveSubsets
import Young.SieveEnergy

open Finset
namespace Young.Sieve

theorem sifted_bound {j D N : ℕ} {P : Finset ℕ} {bad : ℕ → Finset ℕ}
    (ok : ∀ p ∈ P, Allowed bad j p) (hi : j ≤ 2)
    (T : Finset (Finset ℕ)) (sub : ∀ S ∈ T, S ⊆ P) (empty : ∅ ∈ T)
    (small : ∀ S ∈ T, period S ≤ D) (room : D^4 ≤ N)
    (A : Finset ℕ) (inside : A ⊆ range N) (avoid : ∀ a ∈ A, ∀ p ∈ P, a%p ∉ bad p) :
    (A.card:ℝ)*(∑ S ∈ T, W j S) ≤ 2*N := by
  have good (S) (h : S ∈ T) : ∀ p ∈ S, Allowed bad j p := fun p hp => ok p (sub S h hp)
  have bd := energy_bound T N (probe bad j) (W j) ((D:ℝ)^2) A inside
    (fun S h a ha => probe_value fun p hp => avoid a ha p (sub S h hp))
    (fun S hs U hu => probe_gram (good S hs) (good U hu) hi (small S hs) (small U hu) N)
  have count := subset_count P (fun p hp => (ok p hp).1) D T sub small
  have err : (T.card:ℝ)^2 * (D:ℝ)^2 ≤ N := by
    exact_mod_cast (show T.card^2 * D^2 ≤ N by
      apply le_trans _ room
      rw [show 4 = 2+2 by rfl,pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left count _))
  have one : 1 ≤ ∑ S ∈ T, W j S := by
    have hh := single_le_sum (f := W j) (fun S hs => W_nonneg (fun p hp => by
      have := (good S hs p hp).2.1; omega)) empty
    simpa [W] using hh
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le one)
  nlinarith only [bd,err,mul_le_mul_of_nonneg_left one (Nat.cast_nonneg N (α := ℝ))]

theorem elementary_sieve {n j K N : ℕ} (hn : 5 ≤ n) (kp : 0 < K)
    (lo : 1 ≤ j) (hi : j ≤ 2) (room : n^32 ≤ N)
    (bad : ℕ → Finset ℕ) (ok : ∀ p ∈ sievePrimes n, ¬p ∣ K → Allowed bad j p)
    (A : Finset ℕ) (inside : A ⊆ range N)
    (avoid : ∀ a ∈ A, ∀ p ∈ sievePrimes n, ¬p ∣ K → a%p ∉ bad p) :
    (A.card:ℝ)*(Real.log n/3)^j ≤ 4*N*G K := by
  let P := (sievePrimes n).filter (fun p => ¬p ∣ K)
  let T := P.powerset.filter fun S => (∑ p ∈ (S : Finset ℕ), Real.log p) ≤ 8*Real.log n
  have valid : ∀ p ∈ P, Allowed bad j p :=
    fun p hp => (mem_filter.mp hp).elim (ok p)
  have sub : ∀ S ∈ T, S ⊆ P := fun S hs => mem_powerset.mp (mem_filter.mp hs).1
  have empty : ∅ ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (Real.log_natCast_nonneg n)⟩
  have small : ∀ S ∈ T, period S ≤ n^8 := fun S hs =>
    product_small (by omega) S (fun p hp => (valid p (sub S hs hp)).1) (mem_filter.mp hs).2
  have b := sifted_bound valid hi T sub empty small (by rwa [← pow_mul]) A inside
    (fun a ha p hp => (mem_filter.mp hp).elim (avoid a ha p))
  apply le_trans (mul_le_mul_of_nonneg_left (log_denominator hn kp lo hi le_rfl)
    (Nat.cast_nonneg A.card))
  change (A.card:ℝ)*(2*G K*(∑ S ∈ T, W j S)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left b (G_nonneg K)]

end Young.Sieve
