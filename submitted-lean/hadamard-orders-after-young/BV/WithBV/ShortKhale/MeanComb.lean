/- Source: claude-short-khale, WithBV/ShortKhale/MeanComb.lean. -/
import Mathlib

/-!
# Counting factorizations: `d_k(m)^2 ≤ d_{k^2}(m)` and the harmonic bound

`tcount ι M m` counts tuples `n : ι → [1, M]` with product `m`. Two
factorizations of `m` into `k` factors are the row and column products of a
`k × k` matrix with product `m`, so `tcount (Fin k) M m ^ 2 ≤
tcount (Fin k × Fin k) M m` for `m ≤ M`. Also
`Σ_{m ≤ M} tcount ι M m / m ≤ (1 + log M)^|ι|`.
-/

open Finset

namespace ShortKhale

/-- Tuples `ι → [1, M]`. -/
def tup (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => Icc 1 M

/-- Number of tuples in `[1, M]^ι` with product `m`. -/
def tcount (ι : Type*) [Fintype ι] [DecidableEq ι] (M m : ℕ) : ℕ :=
  ((tup ι M).filter fun n => ∏ i, n i = m).card

lemma prod_update_div {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℕ) (i : ι) (p : ℕ)
    (hp : p ∣ u i) : (∏ i', Function.update u i (u i / p) i') * p = ∏ i', u i' := by
  rw [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase,
    ← mul_prod_erase univ u (mem_univ i), mul_comm (u i / p), mul_assoc,
    Nat.div_mul_cancel hp, mul_comm]

/-- Two factorizations are the row and column products of one matrix. -/
lemma exists_matrix (k : ℕ) : ∀ m : ℕ, ∀ u v : Fin k → ℕ, (∀ i, 0 < u i) → (∀ j, 0 < v j) →
    ∏ i, u i = m → ∏ j, v j = m →
    ∃ A : Fin k → Fin k → ℕ, (∀ i j, 0 < A i j) ∧ (∀ i, ∏ j, A i j = u i) ∧
      ∀ j, ∏ i, A i j = v j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro u v hu hv hum hvm
  by_cases hm1 : m = 1
  · subst hm1
    have hu1 : ∀ i, u i = 1 := fun i =>
      Nat.eq_one_of_dvd_one (hum ▸ dvd_prod_of_mem u (mem_univ i))
    have hv1 : ∀ j, v j = 1 := fun j =>
      Nat.eq_one_of_dvd_one (hvm ▸ dvd_prod_of_mem v (mem_univ j))
    exact ⟨fun _ _ => 1, fun _ _ => one_pos, fun i => by simp [hu1], fun j => by simp [hv1]⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp hum
    exact (hu i).ne' hi
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨i, -, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime u).mp (hum ▸ hpm)
  obtain ⟨j, -, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime v).mp (hvm ▸ hpm)
  set u' := Function.update u i (u i / p)
  set v' := Function.update v j (v j / p)
  have hu' : ∀ i', 0 < u' i' := by
    intro i'
    by_cases h : i' = i
    · subst h; simp only [u', Function.update_self]
      exact Nat.div_pos (Nat.le_of_dvd (hu _) hpi) hp.pos
    · simp only [u', Function.update_of_ne h]; exact hu i'
  have hv' : ∀ j', 0 < v' j' := by
    intro j'
    by_cases h : j' = j
    · subst h; simp only [v', Function.update_self]
      exact Nat.div_pos (Nat.le_of_dvd (hv _) hpj) hp.pos
    · simp only [v', Function.update_of_ne h]; exact hv j'
  have hum' : ∏ i', u' i' = m / p := by
    rw [Nat.eq_div_iff_mul_eq_left hp.ne_zero hpm]; exact ((prod_update_div u i p hpi).trans hum).symm
  have hvm' : ∏ j', v' j' = m / p := by
    rw [Nat.eq_div_iff_mul_eq_left hp.ne_zero hpm]; exact ((prod_update_div v j p hpj).trans hvm).symm
  have hlt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
  obtain ⟨A', hA'0, hA'r, hA'c⟩ := ih (m / p) hlt u' v' hu' hv' hum' hvm'
  refine ⟨fun i' j' => A' i' j' * (if i' = i ∧ j' = j then p else 1), fun i' j' => ?_,
    fun i' => ?_, fun j' => ?_⟩
  · dsimp only; have := hA'0 i' j'; split_ifs <;> simp [this, hp.pos]
  · dsimp only
    rw [prod_mul_distrib, hA'r i']
    by_cases h : i' = i
    · subst h
      simp only [true_and]
      rw [prod_ite_eq' univ j (fun _ => p), if_pos (mem_univ j)]
      simp only [u', Function.update_self]
      exact Nat.div_mul_cancel hpi
    · simp [h, u', Function.update_of_ne h]
  · dsimp only
    rw [prod_mul_distrib, hA'c j']
    by_cases h : j' = j
    · subst h
      simp only [and_true]
      rw [prod_ite_eq' univ i (fun _ => p), if_pos (mem_univ i)]
      simp only [v', Function.update_self]
      exact Nat.div_mul_cancel hpj
    · simp [h, v', Function.update_of_ne h]

/-- `d_k(m)^2 ≤ d_{k^2}(m)` for `m ≤ M`. -/
lemma tcount_sq_le (k M m : ℕ) (hmM : m ≤ M) :
    tcount (Fin k) M m ^ 2 ≤ tcount (Fin k × Fin k) M m := by
  classical
  set S := (tup (Fin k) M).filter fun n => ∏ i, n i = m
  set T := (tup (Fin k × Fin k) M).filter fun n => ∏ i, n i = m
  have hcard : tcount (Fin k) M m ^ 2 = (S ×ˢ S).card := by
    rw [card_product, sq]; rfl
  rw [hcard]
  refine card_le_card_of_surjOn (fun A => ((fun i => ∏ j, A (i, j)), fun j => ∏ i, A (i, j)))
    ?_
  rintro ⟨u, v⟩ huv
  rw [Finset.mem_coe, mem_product] at huv
  simp only [S, mem_filter, tup, Fintype.mem_piFinset, mem_Icc] at huv
  obtain ⟨⟨hu, hum⟩, ⟨hv, hvm⟩⟩ := huv
  obtain ⟨A, hA0, hAr, hAc⟩ := exists_matrix k m u v (fun i => (hu i).1) (fun j => (hv j).1)
    hum hvm
  refine ⟨fun x => A x.1 x.2, ?_, ?_⟩
  · simp only [T, mem_filter, tup, Fintype.mem_piFinset, mem_Icc, coe_filter, Set.mem_ofPred_eq]
    have hprod : ∏ x : Fin k × Fin k, A x.1 x.2 = m := by
      rw [Fintype.prod_prod_type]; simp_rw [hAr]; exact hum
    refine ⟨fun x => ⟨hA0 _ _, ?_⟩, hprod⟩
    have hd : A x.1 x.2 ∣ m := hprod ▸ dvd_prod_of_mem (fun x : Fin k × Fin k => A x.1 x.2)
      (mem_univ x)
    have hm0 : 0 < m := hprod ▸ prod_pos fun x _ => hA0 x.1 x.2
    exact (Nat.le_of_dvd hm0 hd).trans hmM
  · simp only [Prod.mk.injEq]
    exact ⟨funext fun i => hAr i, funext fun j => hAc j⟩

/-- `Σ_{m ∈ [1, M]} tcount ι M m / m ≤ (1 + log M)^|ι|`. -/
lemma sum_tcount_div_le (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) :
    ∑ m ∈ Icc 1 M, (tcount ι M m : ℝ) / m ≤ (1 + Real.log M) ^ Fintype.card ι := by
  have h1 : ∑ m ∈ Icc 1 M, (tcount ι M m : ℝ) / m ≤
      ∑ n ∈ tup ι M, ∏ i, (1 / (n i : ℝ)) := by
    have : ∀ m ∈ Icc 1 M, (tcount ι M m : ℝ) / m =
        ∑ n ∈ (tup ι M).filter (fun n => ∏ i, n i = m), ∏ i, (1 / (n i : ℝ)) := by
      intro m _
      rw [tcount, card_eq_sum_ones, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun n hn => ?_
      rw [(mem_filter.mp hn).2.symm]
      push_cast
      rw [prod_div_distrib, prod_const_one]
    rw [sum_congr rfl this, ← sum_biUnion]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨m, -, hm⟩ := mem_biUnion.mp hn
        exact (mem_filter.mp hm).1
      · intros; exact prod_nonneg fun i _ => by positivity
    · intro m _ m' _ hne
      simp only [Function.onFun]
      rw [disjoint_filter]
      intro n _ h1 h2
      exact hne (h1.symm.trans h2)
  refine h1.trans ?_
  have h2 : ∑ n ∈ tup ι M, ∏ i, (1 / (n i : ℝ)) =
      ∏ _i : ι, ∑ x ∈ Icc 1 M, (1 / (x : ℝ)) := by
    rw [prod_univ_sum]; rfl
  rw [h2, prod_const, card_univ]
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
  · have h := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [one_div] using h

/-- The square sum bound used for the moment of `P`. -/
lemma sum_tcount_sq_div_le (k M : ℕ) :
    ∑ m ∈ Icc 1 M, (tcount (Fin k) M m : ℝ) ^ 2 / m ≤ (1 + Real.log M) ^ (k * k) := by
  have h := sum_tcount_div_le (Fin k × Fin k) M
  rw [Fintype.card_prod, Fintype.card_fin] at h
  refine le_trans (sum_le_sum fun m hm => ?_) h
  have := tcount_sq_le k M m (mem_Icc.mp hm).2
  gcongr
  exact_mod_cast this

end ShortKhale
