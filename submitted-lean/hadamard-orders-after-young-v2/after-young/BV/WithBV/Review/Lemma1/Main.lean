/- Source: claude-young-review, Review/Lemma1/Main.lean. -/
import WithBV.Review.Lemma1.Count

/-!
# The main term: Chinese remainder factorization of period sums

For coprime `q1, q2` and functions periodic modulo `q1` and `q2`,
`sum_{[0, q1 q2)^7} A B = (sum_{[0,q1)^7} A)(sum_{[0,q2)^7} B)`.
-/

open Finset Real

namespace Review.Lemma1

/-- `F` is periodic modulo `q` in each coordinate. -/
def Per (q : ℕ) (F : (Fin 7 → ℤ) → ℂ) : Prop := ∀ x, F x = F (fun k => x k % q)

theorem crt_sum (q1 q2 : ℕ) (h1 : 1 ≤ q1) (h2 : 1 ≤ q2) (hc : Nat.Coprime q1 q2)
    (A B : (Fin 7 → ℤ) → ℂ) (hA : Per q1 A) (hB : Per q2 B) :
    ∑ t ∈ perBox (q1 * q2), A t * B t = (∑ u ∈ perBox q1, A u) * (∑ v ∈ perBox q2, B v) := by
  rw [sum_mul_sum, ← sum_product']
  have hq1 : (0 : ℤ) < q1 := by exact_mod_cast h1
  have hq2 : (0 : ℤ) < q2 := by exact_mod_cast h2
  -- the inverse: coordinatewise Chinese remainder
  set crt : ℤ → ℤ → ℤ := fun u v => (Nat.chineseRemainder hc u.toNat v.toNat : ℕ)
  have crt_spec : ∀ u v : ℤ, 0 ≤ u → u < q1 → 0 ≤ v → v < q2 →
      0 ≤ crt u v ∧ crt u v < q1 * q2 ∧ crt u v % q1 = u ∧ crt u v % q2 = v := by
    intro u v u0 u1 v0 v1
    have hcr := Nat.chineseRemainder hc u.toNat v.toNat
    have m1 := (Nat.chineseRemainder hc u.toNat v.toNat).2.1
    have m2 := (Nat.chineseRemainder hc u.toNat v.toNat).2.2
    have lt := Nat.chineseRemainder_lt_mul hc u.toNat v.toNat (by omega) (by omega)
    refine ⟨by positivity, by simp only [crt]; exact_mod_cast lt, ?_, ?_⟩
    · simp only [crt]
      have : ((Nat.chineseRemainder hc u.toNat v.toNat : ℕ) % q1 : ℕ) = u.toNat % q1 := m1
      rw [Nat.mod_eq_of_lt (show u.toNat < q1 by omega)] at this
      have := congrArg (fun n : ℕ => (n : ℤ)) this
      push_cast at this
      rw [Int.toNat_of_nonneg u0] at this; exact this
    · simp only [crt]
      have : ((Nat.chineseRemainder hc u.toNat v.toNat : ℕ) % q2 : ℕ) = v.toNat % q2 := m2
      rw [Nat.mod_eq_of_lt (show v.toNat < q2 by omega)] at this
      have := congrArg (fun n : ℕ => (n : ℤ)) this
      push_cast at this
      rw [Int.toNat_of_nonneg v0] at this; exact this
  refine sum_nbij' (fun t => ((fun k => t k % q1), (fun k => t k % q2)))
    (fun uv k => crt (uv.1 k) (uv.2 k)) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [mem_product, perBox, Fintype.mem_piFinset, mem_Ico]
    exact ⟨fun k => ⟨Int.emod_nonneg _ hq1.ne', Int.emod_lt_of_pos _ hq1⟩,
      fun k => ⟨Int.emod_nonneg _ hq2.ne', Int.emod_lt_of_pos _ hq2⟩⟩
  · intro uv huv
    simp only [mem_product, perBox, Fintype.mem_piFinset, mem_Ico] at huv ⊢
    intro k
    obtain ⟨a, b, -, -⟩ := crt_spec _ _ (huv.1 k).1 (huv.1 k).2 (huv.2 k).1 (huv.2 k).2
    push_cast; exact ⟨a, b⟩
  · intro t ht
    simp only [perBox, Fintype.mem_piFinset, mem_Ico] at ht
    funext k
    obtain ⟨a, b, c, d⟩ := crt_spec (t k % q1) (t k % q2) (Int.emod_nonneg _ hq1.ne')
      (Int.emod_lt_of_pos _ hq1) (Int.emod_nonneg _ hq2.ne') (Int.emod_lt_of_pos _ hq2)
    -- uniqueness modulo q1 q2
    have e1 : crt (t k % q1) (t k % q2) ≡ t k [ZMOD q1] := by
      unfold Int.ModEq; rw [c]
    have e2 : crt (t k % q1) (t k % q2) ≡ t k [ZMOD q2] := by
      unfold Int.ModEq; rw [d]
    have e := (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hc)).mp ⟨e1, e2⟩
    have := ht k
    unfold Int.ModEq at e
    push_cast at this b
    rw [Int.emod_eq_of_lt a b, Int.emod_eq_of_lt this.1 this.2] at e
    exact e
  · intro uv huv
    simp only [mem_product, perBox, Fintype.mem_piFinset, mem_Ico] at huv
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · exact (crt_spec _ _ (huv.1 k).1 (huv.1 k).2 (huv.2 k).1 (huv.2 k).2).2.2.1
    · exact (crt_spec _ _ (huv.1 k).1 (huv.1 k).2 (huv.2 k).1 (huv.2 k).2).2.2.2
  · intro t _
    rw [hA t, hB t]

theorem Per_of_dvd {q q' : ℕ} (hq : q ∣ q') {F : (Fin 7 → ℤ) → ℂ} (hF : Per q F) : Per q' F := by
  intro x
  rw [hF x, hF (fun k => x k % q')]
  congr 1; funext k
  exact (Int.emod_emod_of_dvd _ (by exact_mod_cast hq)).symm

theorem Per_mul {q : ℕ} {F G : (Fin 7 → ℤ) → ℂ} (hF : Per q F) (hG : Per q G) :
    Per q (fun x => F x * G x) := fun x => by simp only; rw [← hF x, ← hG x]

theorem Per_prod {q : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin 7 → ℤ) → ℂ)
    (hF : ∀ i ∈ s, Per q (F i)) : Per q (fun x => ∏ i ∈ s, F i x) := by
  intro x; exact prod_congr rfl fun i hi => hF i hi x

/-- Iterated Chinese remainder factorization over a set of primes. -/
theorem crt_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (q : ℕ) (hq : 1 ≤ q)
    (hcop : ∀ p ∈ s, Nat.Coprime q p) (A : (Fin 7 → ℤ) → ℂ) (hA : Per q A)
    (G : ℕ → (Fin 7 → ℤ) → ℂ) (hG : ∀ p ∈ s, Per p (G p)) :
    ∑ t ∈ perBox (q * ∏ p ∈ s, p), A t * ∏ p ∈ s, G p t =
      (∑ u ∈ perBox q, A u) * ∏ p ∈ s, ∑ v ∈ perBox p, G p v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p0 s hp0 ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have pp0 := hs p0 (mem_insert_self p0 s)
    have cop0 : Nat.Coprime (q * ∏ p ∈ s, p) p0 := by
      apply Nat.Coprime.mul_left (hcop p0 (mem_insert_self p0 s))
      apply Nat.Coprime.prod_left
      intro p hp
      exact (Nat.coprime_primes (hs' p hp) pp0).mpr (fun h => hp0 (h ▸ hp))
    have q1pos : 1 ≤ q * ∏ p ∈ s, p := Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (by omega) (prod_ne_zero_iff.mpr fun p hp => (hs' p hp).ne_zero))
    simp only [prod_insert hp0]
    rw [mul_comm p0, ← mul_assoc]
    have e : ∀ t, A t * (G p0 t * ∏ p ∈ s, G p t) = (A t * ∏ p ∈ s, G p t) * G p0 t :=
      fun t => by ring
    simp only [e]
    rw [crt_sum _ _ q1pos pp0.one_lt.le cop0 _ _ ?_ (hG p0 (mem_insert_self p0 s)),
      ih hs' (fun p hp => hcop p (mem_insert_of_mem hp)) (fun p hp => hG p (mem_insert_of_mem hp))]
    · ring
    · apply Per_mul (Per_of_dvd (dvd_mul_right q _) hA)
      apply Per_prod
      intro p hp
      exact Per_of_dvd ((dvd_prod_of_mem _ hp).mul_left q) (hG p (mem_insert_of_mem hp))

/-- The local weight: `(1 - 1/p)^(-1) 1[p does not divide n]` when on, else `1`. -/
noncomputable def gp (p : ℕ) (on : Bool) (n : ℤ) : ℝ :=
  if on then (if (p : ℤ) ∣ n then 0 else (1 - 1 / (p : ℝ))⁻¹) else 1

theorem gp_per (p : ℕ) (on : Bool) (n : ℤ) : gp p on n = gp p on (n % p) := by
  unfold gp
  congr 2
  apply propext
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]

theorem psiZ_mod (p : ℕ) (x : Fin 7 → ℤ) (j : Fin 18) :
    psiZ Review.Almost.Mf x j % p = psiZ Review.Almost.Mf (fun k => x k % p) j % p := by
  have hd : (p : ℤ) ∣ psiZ Review.Almost.Mf (fun k => x k % p) j - psiZ Review.Almost.Mf x j := by
    unfold psiZ
    rw [sub_sub_sub_cancel_right, ← sum_sub_distrib]
    apply dvd_sum; intro l _
    rw [← mul_sub]
    show (p : ℤ) ∣ Review.Almost.Mf j l * (x l % p - x l)
    rw [Int.emod_def, sub_sub_cancel_left]
    exact Dvd.dvd.mul_left (Dvd.dvd.neg_right (dvd_mul_right _ _)) _
  exact (Int.modEq_iff_dvd.mpr hd)

/-- The local factor at `p` as a function of the box point. -/
noncomputable def Gloc (p : ℕ) (on : Fin 18 → Bool) (x : Fin 7 → ℤ) : ℂ :=
  ∏ j, (gp p (on j) (psiZ Review.Almost.Mf x j) : ℂ)

theorem Gloc_per (p : ℕ) (on : Fin 18 → Bool) : Per p (Gloc p on) := by
  intro x; unfold Gloc
  refine prod_congr rfl fun j _ => ?_
  rw [gp_per, psiZ_mod, ← gp_per]

/-- The local average is the local factor `Ealm` of Forms18Of. -/
theorem local_avg (p : ℕ) (hp : p.Prime) (on : Fin 18 → Bool) :
    ((p : ℂ) ^ 7)⁻¹ * ∑ t ∈ perBox p, Gloc p on t =
      (Review.Almost.Ealm p (univ.filter fun j => on j = true) : ℂ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold Review.Almost.Ealm
  rw [dif_pos hp]
  unfold Review.LocalFactor.Eloc
  push_cast
  rw [div_eq_inv_mul]
  congr 1
  refine sum_nbij' (fun t k => ((t k : ℤ) : ZMod p)) (fun x k => (((x k).val : ℕ) : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro t _; exact mem_univ _
  · intro x _
    simp only [perBox, Fintype.mem_piFinset, mem_Ico]
    intro k; exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (x k)⟩
  · intro t ht
    simp only [perBox, Fintype.mem_piFinset, mem_Ico] at ht
    funext k
    have := ht k
    rw [ZMod.val_intCast, Int.emod_eq_of_lt this.1 this.2]
  · intro x _; funext k; simp
  · intro t _
    unfold Gloc
    rw [prod_filter]
    refine prod_congr rfl fun j _ => ?_
    have e : (((psiZ Review.Almost.Mf t j : ℤ) : ZMod p)) =
        Review.LocalFactor.ψ (Review.Almost.Aalm p) (Review.Almost.Calm p) j
          (fun k => ((t k : ℤ) : ZMod p)) := by
      simp [Review.LocalFactor.ψ, psiZ, Review.Almost.Aalm, Review.Almost.Calm, sub_eq_add_neg]
    rw [← e]
    unfold gp
    cases on j
    · simp
    · simp only [if_true]
      by_cases hd : (p : ℤ) ∣ psiZ Review.Almost.Mf t j
      · rw [if_pos hd, if_neg (by rw [not_not, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd)]
        simp
      · rw [if_neg hd, if_pos (by rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd)]
        push_cast; ring

/-- At most `k` points of `[0, k m)` lie in one class modulo `m`. -/
theorem ap_count (k m : ℕ) (hm : 1 ≤ m) (c : ℤ) :
    ∑ u ∈ Ico 0 ((k * m : ℕ) : ℤ), (if (m : ℤ) ∣ u - c then (1 : ℝ) else 0) ≤ k := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have : ((Ico 0 ((k * m : ℕ) : ℤ)).filter fun u => (m : ℤ) ∣ u - c).card ≤ (Ico (0 : ℤ) k).card := by
    refine card_le_card_of_injOn (fun u => u / m) ?_ ?_
    · intro u hu
      obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hu).1
      push_cast at h2
      refine mem_Ico.mpr ⟨Int.ediv_nonneg h1 hm'.le, ?_⟩
      rw [Int.ediv_lt_iff_lt_mul hm']; linarith
    · intro u hu u' hu' e
      have d1 := (mem_filter.mp hu).2
      have d2 := (mem_filter.mp hu').2
      have hmod : u % m = u' % m := by
        have : (m : ℤ) ∣ u' - u := by
          have := dvd_sub d2 d1; rwa [sub_sub_sub_cancel_right] at this
        exact Int.modEq_iff_dvd.mpr this
      have h1 := Int.emod_add_mul_ediv u m
      have h2 := Int.emod_add_mul_ediv u' m
      simp only at e
      rw [e, hmod] at h1
      linarith
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at this
  exact_mod_cast this

end Review.Lemma1
