/- Source: claude-young-review, Review/Elementary.lean. -/
import Mathlib

/-!
# Elementary inequalities used in the sieve and Mellin steps

* `multichoose_sq_le`: `d_k(p^a)^2 <= d_{k^2}(p^a)`, the prime power case of
  `d_k(m)^2 <= d_{k^2}(m)` (almost.tex Section 4, four-density.tex
  Section 4), by the surjection from `k x k` arrays to their margins.
* `G`, `G_mul_le`, `one_le_G`: the sieve factor `G(k) = prod_{p | k}(1+4/p)`
  and its submultiplicativity.
* `inv_one_sub_four_le`: `(1-4/l)^(-1) <= (1+4/l)^2` for `l >= 7`
  (four-second.tex, the four-form large sieve).
* `amgm8`: `prod_{i<8} a_i <= (1/8) sum a_i^8`, the step bounding `G(D)^6`
  by the average of `G(f)^48` (four-second.tex).
-/

open Finset

namespace Review.Elementary

/-- Pairs of multisets of size `a` with the same total are the margins of a
multiset of pairs, so `multichoose(k, a)^2 <= multichoose(k^2, a)`. -/
theorem multichoose_sq_le (k a : ℕ) : (Nat.multichoose k a) ^ 2 ≤ Nat.multichoose (k * k) a := by
  classical
  let f : Sym (Fin k × Fin k) a → Sym (Fin k) a × Sym (Fin k) a :=
    fun s => (s.map Prod.fst, s.map Prod.snd)
  have surj : Function.Surjective f := by
    rintro ⟨s, t⟩
    let l1 := (s : Multiset (Fin k)).toList
    let l2 := (t : Multiset (Fin k)).toList
    have h1 : l1.length = a := by simp [l1, Multiset.length_toList]
    have h2 : l2.length = a := by simp [l2, Multiset.length_toList]
    let m : Multiset (Fin k × Fin k) := (l1.zip l2 : List _)
    have hm : Multiset.card m = a := by simp [m, List.length_zip, h1, h2]
    refine ⟨⟨m, hm⟩, ?_⟩
    have e1 : (l1.zip l2).map Prod.fst = l1 := List.map_fst_zip (by omega)
    have e2 : (l1.zip l2).map Prod.snd = l2 := List.map_snd_zip (by omega)
    simp only [f, Prod.mk.injEq]
    constructor
    · apply Sym.coe_injective
      show Multiset.map Prod.fst m = (s : Multiset (Fin k))
      rw [Multiset.map_coe, e1, Multiset.coe_toList]
    · apply Sym.coe_injective
      show Multiset.map Prod.snd m = (t : Multiset (Fin k))
      rw [Multiset.map_coe, e2, Multiset.coe_toList]
  have := Fintype.card_le_of_surjective f surj
  rw [Fintype.card_prod, Sym.card_sym_eq_multichoose, Sym.card_sym_eq_multichoose,
    Fintype.card_prod, Fintype.card_fin] at this
  simpa [sq] using this

/-- `d_k(p^a) = multichoose k a` counts compositions of `a` into `k` parts;
in binomial form the inequality reads
`C(a+k-1, a)^2 <= C(a+k^2-1, a)`. -/
theorem choose_sq_le (k a : ℕ) (hk : 0 < k) :
    ((a + k - 1).choose a) ^ 2 ≤ (a + k * k - 1).choose a := by
  have := multichoose_sq_le k a
  rwa [Nat.multichoose_eq, Nat.multichoose_eq, show k + a - 1 = a + k - 1 by omega,
    show k * k + a - 1 = a + k * k - 1 by omega] at this

/-- The sieve factor `G(k) = prod_{p | k} (1 + 4/p)`. -/
noncomputable def G (k : ℕ) : ℝ := ∏ p ∈ k.primeFactors, (1 + 4 / (p : ℝ))

theorem one_le_G (k : ℕ) : 1 ≤ G k := by
  unfold G
  exact Finset.one_le_prod₀ fun p _ => by
    have : (0 : ℝ) ≤ 4 / p := by positivity
    linarith

theorem G_mono {a b : ℕ} (h : a.primeFactors ⊆ b.primeFactors) : G a ≤ G b := by
  unfold G
  rw [← prod_sdiff h]
  have one : ∀ p ∈ b.primeFactors \ a.primeFactors, (1 : ℝ) ≤ 1 + 4 / (p : ℝ) := by
    intro p _; have : (0 : ℝ) ≤ 4 / p := by positivity
    linarith
  have pos : (0 : ℝ) ≤ ∏ p ∈ a.primeFactors, (1 + 4 / (p : ℝ)) :=
    prod_nonneg fun p _ => by positivity
  exact le_mul_of_one_le_left pos (Finset.one_le_prod₀ one)

theorem G_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : G (a * b) ≤ G a * G b := by
  classical
  unfold G
  rw [Nat.primeFactors_mul ha hb]
  have one : ∀ p ∈ a.primeFactors ∪ b.primeFactors, (1 : ℝ) ≤ 1 + 4 / (p : ℝ) := by
    intro p _; have : (0 : ℝ) ≤ 4 / p := by positivity
    linarith
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 + 4 / (p : ℝ))
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 + 4 / (p : ℝ))) *
          ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 + 4 / (p : ℝ)) :=
        le_mul_of_one_le_right (prod_nonneg fun p hp => by linarith [one p hp])
          (Finset.one_le_prod₀ fun p hp => one p (mem_union_left _ (mem_inter.mp hp).1))
    _ = _ := prod_union_inter

/-- `G` only depends on the prime divisors, so `G(p) = 1 + 4/p` for a prime
and `G(2^j m) <= 3 G(m)`. -/
theorem G_prime {p : ℕ} (hp : p.Prime) : G p = 1 + 4 / (p : ℝ) := by
  simp [G, hp.primeFactors]

/-- four-second.tex: `(1 - 4/l)^(-1) <= (1 + 4/l)^2` once `l >= 7`. -/
theorem inv_one_sub_four_le (l : ℝ) (hl : 7 ≤ l) : (1 - 4 / l)⁻¹ ≤ (1 + 4 / l) ^ 2 := by
  have hl0 : 0 < l := by linarith
  have h1 : 0 < 1 - 4 / l := by rw [sub_pos, div_lt_one hl0]; linarith
  rw [inv_le_iff_one_le_mul₀ h1]
  have : (1 + 4 / l) ^ 2 * (1 - 4 / l) = 1 + (4 * l ^ 2 - 16 * l - 64) / l ^ 3 := by
    field_simp; ring
  rw [this]
  have : 0 ≤ (4 * l ^ 2 - 16 * l - 64) / l ^ 3 := by
    apply div_nonneg _ (by positivity); nlinarith
  linarith

/-- The same inequality fails at `l = 5`, so the restriction to `l >= 7`
(the draft uses `l >= 11`) is needed. -/
theorem inv_one_sub_four_fails_at_five : ¬ ((1 - 4 / (5 : ℝ))⁻¹ ≤ (1 + 4 / 5) ^ 2) := by
  norm_num

/-- AM-GM in the form used for `G(D)^6`:
`prod_{i<8} a_i <= (1/8) sum_{i<8} a_i^8` for nonnegative `a_i`. -/
theorem amgm8 (a : Fin 8 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ (∑ i, a i ^ 8) / 8 := by
  have key := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (w := fun _ : Fin 8 => (1 : ℝ) / 8) (z := fun i => a i ^ 8)
    (fun _ _ => by norm_num) (by simp) (fun i _ => by positivity)
  have lhs : ∏ i, (a i ^ 8) ^ ((1 : ℝ) / 8) = ∏ i, a i := by
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i)]; norm_num
  rw [lhs] at key
  calc ∏ i, a i ≤ ∑ i, (1 : ℝ) / 8 * a i ^ 8 := key
    _ = (∑ i, a i ^ 8) / 8 := by rw [← mul_sum]; ring

/-- Consequence used for `G(D)^6` with `D` a product of eight nonzero
factors: `G(D)^6 <= (1/8) sum G(f_i)^48`. -/
theorem G_eight (f : Fin 8 → ℕ) (hf : ∀ i, f i ≠ 0) :
    G (∏ i, f i) ^ 6 ≤ (∑ i, G (f i) ^ 48) / 8 := by
  have sub : G (∏ i, f i) ≤ ∏ i, G (f i) := by
    have gen : ∀ s : Finset (Fin 8), G (∏ i ∈ s, f i) ≤ ∏ i ∈ s, G (f i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [G]
      | insert j s hj ih =>
        rw [prod_insert hj, prod_insert hj]
        have h0 : ∏ i ∈ s, f i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hf i
        calc G (f j * ∏ i ∈ s, f i) ≤ G (f j) * G (∏ i ∈ s, f i) := G_mul_le (hf j) h0
          _ ≤ G (f j) * ∏ i ∈ s, G (f i) :=
            mul_le_mul_of_nonneg_left ih (by linarith [one_le_G (f j)])
    exact gen univ
  have pos : 0 ≤ G (∏ i, f i) := by linarith [one_le_G (∏ i, f i)]
  calc G (∏ i, f i) ^ 6 ≤ (∏ i, G (f i)) ^ 6 := pow_le_pow_left₀ pos sub 6
    _ = ∏ i, G (f i) ^ 6 := (prod_pow _ _ _).symm
    _ ≤ (∑ i, (G (f i) ^ 6) ^ 8) / 8 :=
        amgm8 (fun i => G (f i) ^ 6) fun i => by have := one_le_G (f i); positivity
    _ = (∑ i, G (f i) ^ 48) / 8 := by congr 1; refine sum_congr rfl fun i _ => ?_; ring

end Review.Elementary
