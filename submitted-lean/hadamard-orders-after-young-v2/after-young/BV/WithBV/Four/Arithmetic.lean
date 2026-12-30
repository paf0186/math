import WithBV.ArithSieve
import WithBV.Four.LargeSieve

/-!
Use the arithmetic large sieve on the same integers in (-1, N-1].
Sending each subset of sieving primes to its product embeds the
denominator sum in the sum over squarefree moduli.
-/

open Finset
namespace Young.Review.LS

private theorem residue_count (S E : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (he : ∀ e ∈ E, e < p) (hs : ∀ n ∈ S, n % p ∉ E) :
    ((S.image (fun n : ℕ => (n : ℤ))).image fun n => n % (p : ℤ)).card ≤ p - E.card := by
  have sub : ((S.image (fun n : ℕ => (n : ℤ))).image fun n => n % (p : ℤ)) ⊆
      ((range p) \ E).image (fun n : ℕ => (n : ℤ)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨n % p, mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt n hp),
      hs n hn⟩, by simp⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_sdiff_of_subset (show E ⊆ range p from fun e h => mem_range.mpr (he e h)), card_range]

open scoped Classical in
theorem arithLargeSieve36 : ArithLargeSieveWith 36 := by
  intro N Q P E S hP hS
  let ω : ℕ → ℕ := fun p => if p ∈ P then (E p).card else 0
  let A := S.image (fun n : ℕ => (n : ℤ))
  have hA : ∀ n ∈ A, (-1 : ℤ) < n ∧ n ≤ -1 + (N : ℤ) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have := (hS m hm).1
    omega
  have hw : ∀ p : ℕ, p.Prime → p ≤ Q →
      ω p < p ∧ (A.image fun n => n % (p : ℤ)).card ≤ p - ω p := by
    intro p pr _
    by_cases hp : p ∈ P
    · rw [show ω p = (E p).card from if_pos hp]
      exact ⟨(hP p hp).2.2.2, residue_count S (E p) pr.pos (hP p hp).2.2.1
        (fun n hn => (hS n hn).2 p hp)⟩
    · rw [show ω p = 0 from if_neg hp]
      exact ⟨pr.pos, residue_count S ∅ pr.pos (by simp) (by simp)⟩
  let U := P.powerset.filter (fun T => ∏ p ∈ T, p ≤ Q)
  let prodP := fun T : Finset ℕ => ∏ p ∈ T, p
  have subP : ∀ T ∈ U, T ⊆ P := fun T h => mem_powerset.mp (mem_filter.mp h).1
  have primes : ∀ T ∈ U, ∀ p ∈ T, Nat.Prime p :=
    fun T h p hp => (hP p (subP T h hp)).1
  have pos : ∀ T ∈ U, 0 < prodP T := fun T h =>
    prod_pos fun p hp => (primes T h p hp).pos
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have e : U = ∅ := eq_empty_iff_forall_notMem.mpr fun T h =>
      (pos T h).not_ge (mem_filter.mp h).2
    change _ * (∑ T ∈ U, _) ≤ _
    rw [e, sum_empty, mul_zero]
    positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun n h => Nat.not_lt_zero _ (hS n h).1
    rw [e, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have ls := Sieve2.arith_large_sieve A (-1) hA hQ hN ω hw
  rw [show A.card = S.card from card_image_of_injective _ Nat.cast_injective] at ls
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ls
  have fac : ∀ T ∈ U, (prodP T).primeFactors = T :=
    fun T h => Nat.primeFactors_prod (primes T h)
  have inj : Set.InjOn prodP (↑U : Set (Finset ℕ)) := by
    intro T h T' h' he
    exact (fac T h).symm.trans ((congrArg Nat.primeFactors he).trans (fac T' h'))
  have sub : U.image prodP ⊆ (Icc 1 Q).filter Squarefree := by
    intro q hq
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hq
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos T hT, (mem_filter.mp hT).2⟩, ?_⟩
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hn => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (primes T hT p hp) (primes T hT q hq)).mpr hn))
      fun p hp => (primes T hT p hp).prime.squarefree
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Sieve2.hfac ω) sub ?_)
  · rw [sum_image inj]
    exact le_of_eq (sum_congr rfl fun T hT => by
      rw [Sieve2.hfac, fac T hT]
      exact prod_congr rfl fun p hp => by simp [ω, subP T hT hp])
  · intro q hq _
    apply prod_nonneg
    intro p hp
    obtain ⟨pr, dv, q0⟩ := Nat.mem_primeFactors.mp hp
    have pq := (Nat.le_of_dvd (Nat.pos_of_ne_zero q0) dv).trans
      (mem_Icc.mp (mem_filter.mp hq).1).2
    have lt : (ω p : ℝ) < p := by exact_mod_cast (hw p pr pq).1
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr lt.le)

end Young.Review.LS
