/- Source: claude-review-cutoff, ReviewB2.lean. -/
import WithBV.Sharp.ReviewSieve
import Mathlib.Data.Nat.Prime.Int

/-!
# (B2) and the second moment of smaller-full.tex Appendix B (claude-review-cutoff)

Part 1: the weight `F` and (B1) on arithmetic progressions.
-/

open Real Finset

namespace ReviewB2

open ReviewSieve

lemma FK_one_le (n : ℕ) : 1 ≤ FK n := by
  unfold FK
  apply Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl
  intro p hp
  simp only [mem_filter] at hp
  have : (5 : ℝ) ≤ p := by exact_mod_cast hp.2
  rw [le_div_iff₀ (by linarith)]; linarith

lemma FK_pos (n : ℕ) : 0 < FK n := lt_of_lt_of_le zero_lt_one (FK_one_le n)

lemma ratio_one_le (p : ℕ) (hp : 5 ≤ p) : 1 ≤ (p : ℝ) / (p - 1) := by
  have : (5 : ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]; linarith

lemma FK_mono (a b : ℕ) (hb : b ≠ 0) (h : a ∣ b) : FK a ≤ FK b := by
  unfold FK
  have hsub : a.primeFactors.filter (fun p => 5 ≤ p) ⊆ b.primeFactors.filter (fun p => 5 ≤ p) :=
    Finset.filter_subset_filter _ (Nat.primeFactors_mono h hb)
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ p ∈ b.primeFactors.filter (fun p => 5 ≤ p) \ a.primeFactors.filter (fun p => 5 ≤ p),
      ((p : ℝ) / (p - 1)) :=
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun p hp => ratio_one_le p (mem_filter.mp (mem_sdiff.mp hp).1).2)
  have h2 : 0 ≤ ∏ p ∈ a.primeFactors.filter (fun p => 5 ≤ p), ((p : ℝ) / (p - 1)) :=
    Finset.prod_nonneg (fun p hp => le_trans zero_le_one (ratio_one_le p (mem_filter.mp hp).2))
  nlinarith

lemma FK_mul_le (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : FK (a * b) ≤ FK a * FK b := by
  unfold FK
  rw [Nat.primeFactors_mul ha hb, Finset.filter_union]
  rw [← Finset.prod_union_inter]
  have h1 : 1 ≤ ∏ p ∈ a.primeFactors.filter (fun p => 5 ≤ p) ∩ b.primeFactors.filter (fun p => 5 ≤ p),
      ((p : ℝ) / (p - 1)) :=
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun p hp => ratio_one_le p (mem_filter.mp (mem_inter.mp hp).1).2)
  have h2 : 0 ≤ ∏ p ∈ a.primeFactors.filter (fun p => 5 ≤ p) ∪ b.primeFactors.filter (fun p => 5 ≤ p),
      ((p : ℝ) / (p - 1)) :=
    Finset.prod_nonneg (fun p hp => le_trans zero_le_one (ratio_one_le p (by
      rcases mem_union.mp hp with h | h <;> exact (mem_filter.mp h).2)))
  nlinarith

/-- (B1) on an arithmetic progression `x ≡ c (mod ℓ)` inside `(M0, M0+B]`. -/
theorem B1P (ls : ArithLS) (j : ℕ) (hj : j = 1 ∨ j = 2) (K : ℕ) (hK : K ≠ 0) (a b : Fin j → ℤ)
    (hgood : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ K →
      (∀ i, ¬ (p : ℤ) ∣ a i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)))
    (M0 c : ℤ) (B ℓ : ℕ) (hℓ : 0 < ℓ) (X : ℝ)
    (hU : (10 : ℝ) ^ 8 ≤ Real.log ((B / ℓ + 1 : ℕ) : ℝ))
    (hX : Real.sqrt ((B / ℓ + 1 : ℕ) : ℝ) ≤ X) :
    (((Ioc M0 (M0 + B)).filter (fun x => x ≡ c [ZMOD ℓ] ∧ ∀ i, 0 < a i * x + b i ∧
        (a i * x + b i).natAbs.Prime ∧ X < ((a i * x + b i : ℤ) : ℝ))).card : ℝ) ≤
      (if j = 1 then 6.1 else 73) * ((B / ℓ + 1 : ℕ) : ℝ) * (FK K * FK ℓ) ^ j /
        Real.log ((B / ℓ + 1 : ℕ) : ℝ) ^ j := by
  set U : ℕ := B / ℓ + 1
  set S := (Ioc M0 (M0 + B)).filter (fun x => x ≡ c [ZMOD ℓ] ∧ ∀ i, 0 < a i * x + b i ∧
        (a i * x + b i).natAbs.Prime ∧ X < ((a i * x + b i : ℤ) : ℝ))
  set a' : Fin j → ℤ := fun i => a i * ℓ
  set b' : Fin j → ℤ := fun i => a i * c + b i
  set M' : ℤ := (M0 - c) / ℓ
  have hℓz : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  -- the y-image lies in the sieved set of B1
  have hsub : S.image (fun x => (x - c) / ℓ) ⊆ formSet a' b' M' U (Real.sqrt U) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [S, mem_filter, mem_Ioc] at hx
    obtain ⟨⟨hx1, hx2⟩, hxc, hforms⟩ := hx
    have hdvd : (ℓ : ℤ) ∣ x - c := (Int.ModEq.dvd hxc.symm)
    obtain ⟨y, hy⟩ := hdvd
    have hyq : (x - c) / ℓ = y := by rw [hy]; exact Int.mul_ediv_cancel_left _ hℓz.ne'
    rw [hyq]
    simp only [formSet, mem_filter, mem_Ioc]
    have hxeq : x = c + ℓ * y := by linarith
    -- bounds on y
    have hM' : (ℓ : ℤ) * M' ≤ M0 - c := Int.mul_ediv_self_le hℓz.ne'
    have hM'' : M0 - c < ℓ * (M' + 1) := by
      have := Int.lt_mul_ediv_self_add (x := M0 - c) hℓz; linarith
    have hBl : (B : ℤ) < ℓ * ((B / ℓ : ℕ) + 1) := by
      have := Nat.lt_mul_div_succ B hℓ
      exact_mod_cast (show (B : ℤ) < ℓ * ((B / ℓ + 1 : ℕ) : ℤ) by exact_mod_cast this)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- M' < y
      by_contra h; push_neg at h
      have : (ℓ : ℤ) * y ≤ ℓ * M' := mul_le_mul_of_nonneg_left h hℓz.le
      linarith
    · -- y ≤ M' + U
      by_contra h; push_neg at h
      have h' : M' + (U : ℤ) + 1 ≤ y := h
      have : (ℓ : ℤ) * (M' + U + 1) ≤ ℓ * y := mul_le_mul_of_nonneg_left h' hℓz.le
      simp only [U] at this
      push_cast at this hBl
      nlinarith
    · intro i
      obtain ⟨h1, h2, h3⟩ := hforms i
      have e : a' i * y + b' i = a i * x + b i := by simp only [a', b']; rw [hxeq]; ring
      rw [e]
      refine ⟨h1, h2, lt_of_le_of_lt hX h3⟩
  have hinj : Set.InjOn (fun x => (x - c) / ℓ) S := by
    intro x hx z hz hxz
    have hx' := (mem_filter.mp (Finset.mem_coe.mp hx)).2.1
    have hz' := (mem_filter.mp (Finset.mem_coe.mp hz)).2.1
    have h1 : (ℓ : ℤ) ∣ x - c := Int.ModEq.dvd hx'.symm
    have h2 : (ℓ : ℤ) ∣ z - c := Int.ModEq.dvd hz'.symm
    have hxz' : (x - c) / ℓ = (z - c) / ℓ := hxz
    have := congrArg (fun t => (ℓ : ℤ) * t) hxz'
    simp only [Int.mul_ediv_cancel' h1, Int.mul_ediv_cancel' h2] at this
    linarith
  have hcard : (S.card : ℝ) ≤ (formSet a' b' M' U (Real.sqrt U)).card := by
    rw [← Finset.card_image_of_injOn hinj]; exact_mod_cast card_le_card hsub
  have hK' : K * ℓ ≠ 0 := Nat.mul_ne_zero hK hℓ.ne'
  have hgood' : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ K * ℓ →
      (∀ i, ¬ (p : ℤ) ∣ a' i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a' i * b' i' - a' i' * b' i)) := by
    intro p hp h5 hpK
    have hpK1 : ¬ p ∣ K := fun h => hpK (dvd_mul_of_dvd_left h ℓ)
    have hpl : ¬ (p : ℤ) ∣ ℓ := by
      intro h; apply hpK; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp h) K
    obtain ⟨g1, g2⟩ := hgood p hp h5 hpK1
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨fun i h => ?_, fun i i' hne h => ?_⟩
    · rcases hpz.dvd_or_dvd h with h | h
      · exact g1 i h
      · exact hpl h
    · have e : a' i * b' i' - a' i' * b' i = ℓ * (a i * b i' - a i' * b i) := by
        simp only [a', b']; ring
      rw [e] at h
      rcases hpz.dvd_or_dvd h with h | h
      · exact hpl h
      · exact g2 i i' hne h
  have hb1 := B1 ls j hj (K * ℓ) hK' a' b' hgood' M' U hU
  refine hcard.trans (hb1.trans ?_)
  have hFK := FK_mul_le K ℓ hK hℓ.ne'
  have hpow : FK (K * ℓ) ^ j ≤ (FK K * FK ℓ) ^ j := pow_le_pow_left₀ (FK_pos _).le hFK j
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have hlog : 0 < Real.log U ^ j := by
    apply pow_pos; linarith
  apply div_le_div_of_nonneg_right _ hlog.le
  apply mul_le_mul_of_nonneg_left hpow
  split_ifs <;> positivity


/-! ## (B2) algebra: expansion of `F^r` and subset sums -/

/-- `f_p = p/(p-1)`. -/
noncomputable def fp (p : ℕ) : ℝ := (p : ℝ) / (p - 1)

/-- Primes `≥ 5` dividing `n`. -/
def P5 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => 5 ≤ p)

lemma FK_eq (n : ℕ) : FK n = ∏ p ∈ P5 n, fp p := rfl

/-- `F(n)^r = Σ_{T ⊆ P5(n)} Π_{p∈T} (f_p^r − 1)`. -/
lemma FK_pow_expand (n r : ℕ) :
    FK n ^ r = ∑ T ∈ (P5 n).powerset, ∏ p ∈ T, (fp p ^ r - 1) := by
  rw [FK_eq, ← Finset.prod_pow, ← Finset.prod_one_add]
  apply prod_congr rfl; intro p _; ring

/-- Subset sum of a product: `Σ_{T ⊆ P} Π_{p∈T} φ p = Π_{p∈P} (1 + φ p)`. -/
lemma subset_sum (P : Finset ℕ) (φ : ℕ → ℝ) :
    ∑ T ∈ P.powerset, ∏ p ∈ T, φ p = ∏ p ∈ P, (1 + φ p) := (Finset.prod_one_add P).symm

lemma fp_ge_one (p : ℕ) (hp : 5 ≤ p) : 1 ≤ fp p := ratio_one_le p hp

lemma fp_pow_sub_nonneg (p r : ℕ) (hp : 5 ≤ p) : 0 ≤ fp p ^ r - 1 := by
  have := one_le_pow₀ (n := r) (fp_ge_one p hp); linarith

/-- `p (f_p^r − 1) ≤ 15` for `p ≥ 5`, `r ≤ 6`. -/
lemma p_fp_pow_le (p r : ℕ) (hp : 5 ≤ p) (hr : r ≤ 6) : (p : ℝ) * (fp p ^ r - 1) ≤ 15 := by
  have h1 : fp p ^ r ≤ fp p ^ 6 := pow_le_pow_right₀ (fp_ge_one p hp) hr
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  suffices h : (p : ℝ) * (fp p ^ 6 - 1) ≤ 15 by nlinarith
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hp
  set x : ℝ := (y : ℝ) with hx
  have x0 : 0 ≤ x := by positivity
  unfold fp; push_cast
  have h4 : (5 : ℝ) + x - 1 = x + 4 := by ring
  rw [h4, div_pow, div_sub_one (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
  have key : 15 * (x + 4) ^ 6 - (5 + x) * ((5 + x) ^ 6 - (x + 4) ^ 6) =
      9 * x ^ 6 + 195 * x ^ 5 + 1705 * x ^ 4 + 7565 * x ^ 3 + 17319 * x ^ 2 + 17601 * x + 3795 := by
    ring
  have : 0 ≤ 9 * x ^ 6 + 195 * x ^ 5 + 1705 * x ^ 4 + 7565 * x ^ 3 + 17319 * x ^ 2 + 17601 * x + 3795 := by
    positivity
  linarith


/-- `G_r(T) = Π_{p∈T} (f_p^r − 1)`. -/
noncomputable def Gr (r : ℕ) (T : Finset ℕ) : ℝ := ∏ p ∈ T, (fp p ^ r - 1)

lemma Gr_nonneg (r : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, 5 ≤ p) : 0 ≤ Gr r T :=
  Finset.prod_nonneg (fun p hp => fp_pow_sub_nonneg p r (hT p hp))

/-- Pointwise split at `E0`: small divisors plus a tail. -/
lemma pointwise_split (n r : ℕ) (E0 : ℝ) (hE0 : 0 < E0) :
    FK n ^ r ≤ ∑ T ∈ (P5 n).powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) ≤ E0), Gr r T +
      (∏ p ∈ P5 n, (1 + (p : ℝ) * (fp p ^ r - 1))) / E0 := by
  have h5 : ∀ T ∈ (P5 n).powerset, ∀ p ∈ T, 5 ≤ p := by
    intro T hT p hp
    exact (mem_filter.mp (mem_powerset.mp hT hp)).2
  rw [FK_pow_expand, ← Finset.sum_filter_add_sum_filter_not (P5 n).powerset
    (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) ≤ E0)]
  refine add_le_add (le_of_eq (by simp [Gr])) ?_
  -- large T: G(T) ≤ G(T) ΠT / E0
  have hbig : ∀ T ∈ (P5 n).powerset.filter (fun T => ¬ ((∏ p ∈ T, p : ℕ) : ℝ) ≤ E0),
      ∏ p ∈ T, (fp p ^ r - 1) ≤ (∏ p ∈ T, ((p : ℝ) * (fp p ^ r - 1))) / E0 := by
    intro T hT
    simp only [mem_filter, not_le] at hT
    rw [le_div_iff₀ hE0, Finset.prod_mul_distrib]
    have hg : 0 ≤ ∏ p ∈ T, (fp p ^ r - 1) := Gr_nonneg r T (h5 T hT.1)
    have : (∏ p ∈ T, (p : ℝ)) = ((∏ p ∈ T, p : ℕ) : ℝ) := by push_cast; rfl
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right hT.2.le hg
  refine (sum_le_sum hbig).trans ?_
  rw [← Finset.sum_div, ← subset_sum]
  apply div_le_div_of_nonneg_right _ hE0.le
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro T hT _
  exact Finset.prod_nonneg (fun p hp => mul_nonneg (Nat.cast_nonneg _)
    (fp_pow_sub_nonneg p r (h5 T hT p hp)))

/-- The tail factor: `Π_{p|n, p≥5} (1 + p(f_p^r − 1)) ≤ 16^(16^1000) n^(1/1000)`. -/
lemma tail_pointwise (n r : ℕ) (hn : n ≠ 0) (hr : r ≤ 6) :
    ∏ p ∈ P5 n, (1 + (p : ℝ) * (fp p ^ r - 1)) ≤
      (16 : ℝ) ^ (16 ^ 1000 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
  set P0 : ℕ := 16 ^ 1000
  rw [← Finset.prod_filter_mul_prod_filter_not (P5 n) (fun p => p < P0)]
  have hfac : ∀ p ∈ P5 n, 1 + (p : ℝ) * (fp p ^ r - 1) ≤ 16 := by
    intro p hp
    have := p_fp_pow_le p r (mem_filter.mp hp).2 hr; linarith
  have hfac0 : ∀ p ∈ P5 n, 0 ≤ 1 + (p : ℝ) * (fp p ^ r - 1) := by
    intro p hp
    have := fp_pow_sub_nonneg p r (mem_filter.mp hp).2
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    nlinarith
  apply mul_le_mul
  · -- at most P0 small primes, each factor ≤ 16
    calc ∏ p ∈ (P5 n).filter (fun p => p < P0), (1 + (p : ℝ) * (fp p ^ r - 1))
        ≤ ∏ p ∈ (P5 n).filter (fun p => p < P0), (16 : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => hfac0 p (mem_filter.mp hp).1)
            (fun p hp => hfac p (mem_filter.mp hp).1)
      _ = 16 ^ ((P5 n).filter (fun p => p < P0)).card := by rw [prod_const]
      _ ≤ 16 ^ P0 := by
          apply pow_le_pow_right₀ (by norm_num)
          have : (P5 n).filter (fun p => p < P0) ⊆ range P0 := by
            intro p hp; simp only [mem_filter] at hp; exact mem_range.mpr hp.2
          exact (card_le_card this).trans (by simp)
  · -- large primes: factor ≤ 16 ≤ p^(1/1000), and Π p ≤ n
    have hlarge : ∀ p ∈ (P5 n).filter (fun p => ¬ p < P0),
        1 + (p : ℝ) * (fp p ^ r - 1) ≤ (p : ℝ) ^ ((1 : ℝ) / 1000) := by
      intro p hp
      simp only [mem_filter, not_lt] at hp
      refine (hfac p hp.1).trans ?_
      have hp0 : (P0 : ℝ) ≤ p := by exact_mod_cast hp.2
      calc (16 : ℝ) = ((P0 : ℝ)) ^ ((1 : ℝ) / 1000) := by
            simp only [P0]; push_cast
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 1000) :=
            Real.rpow_le_rpow (by positivity) hp0 (by norm_num)
    calc ∏ p ∈ (P5 n).filter (fun p => ¬ p < P0), (1 + (p : ℝ) * (fp p ^ r - 1))
        ≤ ∏ p ∈ (P5 n).filter (fun p => ¬ p < P0), (p : ℝ) ^ ((1 : ℝ) / 1000) :=
          Finset.prod_le_prod₀ (fun p hp => hfac0 p (mem_filter.mp hp).1) hlarge
      _ = (∏ p ∈ (P5 n).filter (fun p => ¬ p < P0), (p : ℝ)) ^ ((1 : ℝ) / 1000) :=
          (Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p) _)
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
          apply Real.rpow_le_rpow (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) _ (by norm_num)
          have hd : (∏ p ∈ (P5 n).filter (fun p => ¬ p < P0), p) ∣ n := by
            refine (Finset.prod_dvd_prod_of_subset _ _ (fun p => p)
              ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans ?_
            exact Nat.prod_primeFactors_dvd n
          have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
          have h2 : ((∏ p ∈ (P5 n).filter (fun p => ¬ p < P0), p : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
          push_cast at h2; exact h2
  · exact Finset.prod_nonneg (fun p hp => hfac0 p (mem_filter.mp hp).1)
  · positivity


/-- The sieved progression with the extra condition `x ≠ z`. -/
noncomputable def Sset {j : ℕ} (a b : Fin j → ℤ) (M0 c z : ℤ) (B m : ℕ) (X : ℝ) : Finset ℤ :=
  (Ioc M0 (M0 + B)).filter (fun x => x ≡ c [ZMOD m] ∧ x ≠ z ∧ ∀ i, 0 < a i * x + b i ∧
    (a i * x + b i).natAbs.Prime ∧ X < ((a i * x + b i : ℤ) : ℝ))

/-- `R_T = Π_{p ∈ T, p ∤ m} p`. -/
def RT (m : ℕ) (T : Finset ℕ) : ℕ := ∏ p ∈ T.filter (fun p => ¬ p ∣ m), p

lemma RT_pos (m : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : 0 < RT m T :=
  Finset.prod_pos (fun p hp => (hT p (mem_filter.mp hp).1).pos)

lemma RT_coprime (m : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : Nat.Coprime m (RT m T) := by
  apply Nat.Coprime.prod_right
  intro p hp
  simp only [mem_filter] at hp
  exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (hT p hp.1)).mpr hp.2))

lemma FK_RT (m : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    FK (RT m T) = ∏ p ∈ T.filter (fun p => ¬ p ∣ m), fp p := by
  unfold FK RT
  rw [Nat.primeFactors_prod (fun p hp => (hT p (mem_filter.mp hp).1).1)]
  apply prod_congr _ (fun _ _ => rfl)
  ext p; simp only [mem_filter]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, (hT p h.1).2⟩

/-- Count for one divisor set `T`: the `x` with `Π T ∣ x − z` lie in one class
modulo `m R_T`. -/
theorem count_T (ls : ArithLS) (j : ℕ) (hj : j = 1 ∨ j = 2) (K : ℕ) (hK : K ≠ 0) (a b : Fin j → ℤ)
    (hgood : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ K →
      (∀ i, ¬ (p : ℤ) ∣ a i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)))
    (M0 c z : ℤ) (B m : ℕ) (hm : 0 < m) (X : ℝ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hU : (10 : ℝ) ^ 8 ≤ Real.log ((B / (m * RT m T) + 1 : ℕ) : ℝ))
    (hX : Real.sqrt ((B / (m * RT m T) + 1 : ℕ) : ℝ) ≤ X) :
    (((Sset a b M0 c z B m X).filter (fun x => ∀ p ∈ T, (p : ℤ) ∣ x - z)).card : ℝ) ≤
      (if j = 1 then 6.1 else 73) * ((B / (m * RT m T) + 1 : ℕ) : ℝ) *
        (FK K * FK (m * RT m T)) ^ j / Real.log ((B / (m * RT m T) + 1 : ℕ) : ℝ) ^ j := by
  set A := (Sset a b M0 c z B m X).filter (fun x => ∀ p ∈ T, (p : ℤ) ∣ x - z)
  set ℓ := m * RT m T
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => (hT p hp).1
  have hℓ : 0 < ℓ := Nat.mul_pos hm (RT_pos m T hTp)
  have hbound : 0 ≤ (if j = 1 then (6.1 : ℝ) else 73) * ((B / ℓ + 1 : ℕ) : ℝ) *
      (FK K * FK ℓ) ^ j / Real.log ((B / ℓ + 1 : ℕ) : ℝ) ^ j := by
    have : 0 < Real.log ((B / ℓ + 1 : ℕ) : ℝ) := by linarith
    have := FK_pos K; have := FK_pos ℓ
    split_ifs <;> positivity
  rcases A.eq_empty_or_nonempty with h | ⟨x1, hx1⟩
  · rw [h, card_empty, Nat.cast_zero]; exact hbound
  have hx1' := mem_filter.mp hx1
  -- every element of A is ≡ x1 mod ℓ
  have hsub : A ⊆ (Ioc M0 (M0 + B)).filter (fun x => x ≡ x1 [ZMOD ℓ] ∧ ∀ i, 0 < a i * x + b i ∧
      (a i * x + b i).natAbs.Prime ∧ X < ((a i * x + b i : ℤ) : ℝ)) := by
    intro x hx
    have hx' := mem_filter.mp hx
    have hxS := mem_filter.mp hx'.1
    have hx1S := mem_filter.mp hx1'.1
    simp only [mem_filter]
    refine ⟨hxS.1, ?_, hxS.2.2.2⟩
    -- m ∣ x - x1 and R ∣ x - x1, coprime
    have h1 : (m : ℤ) ∣ x - x1 := by
      have := (hxS.2.1.trans hx1S.2.1.symm); exact (Int.ModEq.dvd this.symm)
    have h2 : (RT m T : ℤ) ∣ x - x1 := by
      have hR : ∀ p ∈ T.filter (fun p => ¬ p ∣ m), (p : ℤ) ∣ x - x1 := by
        intro p hp
        have hp' := (mem_filter.mp hp).1
        have := dvd_sub (hx'.2 p hp') (hx1'.2 p hp')
        rwa [show x - z - (x1 - z) = x - x1 by ring] at this
      unfold RT; push_cast
      apply Finset.prod_dvd_of_coprime
      · intro p hp q hq hpq
        exact Int.isCoprime_iff_gcd_eq_one.mpr (by
          rw [Int.gcd_natCast_natCast]
          exact (Nat.coprime_primes (hTp p (mem_filter.mp hp).1) (hTp q (mem_filter.mp hq).1)).mpr hpq)
      · exact hR
    have hcop : IsCoprime (m : ℤ) (RT m T : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact RT_coprime m T hTp)
    have hmul := hcop.mul_dvd h1 h2
    have hd : ((ℓ : ℕ) : ℤ) ∣ x1 - x := by
      simp only [ℓ]; push_cast
      rw [show x1 - x = -(x - x1) by ring]
      exact (dvd_neg).mpr hmul
    exact Int.modEq_iff_dvd.mpr hd
  have hc := card_le_card hsub
  have hb := B1P ls j hj K hK a b hgood M0 x1 B ℓ hℓ X hU hX
  exact (by exact_mod_cast hc : (A.card : ℝ) ≤ _).trans hb


lemma fp_pow_sub_le_three (p r : ℕ) (hp : 5 ≤ p) (hr : r ≤ 6) : fp p ^ r - 1 ≤ 3 := by
  have h := p_fp_pow_le p r hp hr
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 := fp_pow_sub_nonneg p r hp
  nlinarith

lemma fp_le (p : ℕ) (hp : 5 ≤ p) : fp p ≤ 5 / 4 := by
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold fp; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Per-prime weight `φ(p) = (f_p^r − 1)·(1 if p ∣ m, f_p^j/p otherwise)`. -/
noncomputable def phiw (j r m p : ℕ) : ℝ :=
  (fp p ^ r - 1) * (if p ∣ m then 1 else fp p ^ j / p)

lemma Gr_RT (j r m : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    Gr r T * FK (RT m T) ^ j / (RT m T : ℝ) = ∏ p ∈ T, phiw j r m p := by
  rw [FK_RT m T hT, RT]; push_cast
  unfold Gr phiw
  rw [← Finset.prod_pow, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  apply prod_congr rfl; intro p _
  split_ifs <;> simp [mul_div_assoc]

/-- **(B2)** with explicit error terms. `Eprod = Π_{5≤p≤E0} (1 + (f_p^r−1) f_p^j/p)`. -/
theorem B2 (ls : ArithLS) (j : ℕ) (hj : j = 1 ∨ j = 2) (K : ℕ) (hK : K ≠ 0) (a b : Fin j → ℤ)
    (hgood : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ K →
      (∀ i, ¬ (p : ℤ) ∣ a i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)))
    (M0 c z : ℤ) (B m : ℕ) (hm : 0 < m) (X : ℝ) (r : ℕ) (hr : r ≤ 6) (E0 lam W : ℝ)
    (hE0 : 1 ≤ E0) (hlam : 0 < lam)
    (hcond : ∀ R : ℕ, 0 < R → (R : ℝ) ≤ E0 →
      lam ≤ Real.log ((B / (m * R) + 1 : ℕ) : ℝ) ∧ (10 : ℝ) ^ 8 ≤ Real.log ((B / (m * R) + 1 : ℕ) : ℝ) ∧
        Real.sqrt ((B / (m * R) + 1 : ℕ) : ℝ) ≤ X)
    (hW : ∀ x ∈ Sset a b M0 c z B m X, (((x - z).natAbs : ℕ) : ℝ) ≤ W) (hW0 : 0 ≤ W) :
    ∑ x ∈ Sset a b M0 c z B m X, FK (x - z).natAbs ^ r ≤
      (if j = 1 then 6.1 else 73) * (FK K * FK m) ^ j / lam ^ j *
        ((B / m : ℝ) * FK m ^ r *
          (∏ p ∈ (Icc 5 ⌊E0⌋₊).filter Nat.Prime, (1 + (fp p ^ r - 1) * fp p ^ j / p)) + E0 ^ 2) +
      (Sset a b M0 c z B m X).card * ((16 : ℝ) ^ (16 ^ 1000 : ℕ) * W ^ ((1 : ℝ) / 1000)) / E0 := by
  set S := Sset a b M0 c z B m X
  set Pp := (Icc 5 ⌊E0⌋₊).filter Nat.Prime
  set Pw := Pp.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) ≤ E0)
  set Cj : ℝ := if j = 1 then 6.1 else 73
  have hCj : 0 < Cj := by simp only [Cj]; split_ifs <;> norm_num
  have hE0p : 0 < E0 := by linarith
  have hPw : ∀ T ∈ Pw, ∀ p ∈ T, p.Prime ∧ 5 ≤ p := by
    intro T hT p hp
    have := mem_powerset.mp (mem_filter.mp hT).1 hp
    simp only [Pp, mem_filter, mem_Icc] at this
    exact ⟨this.2, this.1.1⟩
  have hxz : ∀ x ∈ S, (x - z).natAbs ≠ 0 := by
    intro x hx
    have := (mem_filter.mp hx).2.2.1
    intro h; apply this; have := Int.natAbs_eq_zero.mp h; linarith
  -- pointwise
  have hpt : ∀ x ∈ S, FK (x - z).natAbs ^ r ≤
      ∑ T ∈ Pw.filter (fun T => T ⊆ P5 (x - z).natAbs), Gr r T +
        (16 : ℝ) ^ (16 ^ 1000 : ℕ) * W ^ ((1 : ℝ) / 1000) / E0 := by
    intro x hx
    have h1 := pointwise_split (x - z).natAbs r E0 hE0p
    have h2 := tail_pointwise (x - z).natAbs r (hxz x hx) hr
    have h3 : (((x - z).natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 1000) ≤ W ^ ((1 : ℝ) / 1000) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hW x hx) (by norm_num)
    refine h1.trans (add_le_add (le_of_eq ?_) ?_)
    · apply sum_congr _ (fun _ _ => rfl)
      ext T
      simp only [Pw, Pp, mem_filter, mem_powerset]
      constructor
      · rintro ⟨hT1, hT2⟩
        refine ⟨⟨?_, hT2⟩, hT1⟩
        intro p hp
        have hp' := mem_filter.mp (hT1 hp)
        have hpT : p ≤ ∏ q ∈ T, q := Nat.le_of_dvd
          (Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_filter.mp (hT1 hq)).1).pos))
          (Finset.dvd_prod_of_mem _ hp)
        have : (p : ℝ) ≤ E0 := le_trans (by exact_mod_cast hpT) hT2
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨hp'.2, Nat.le_floor this⟩, Nat.prime_of_mem_primeFactors hp'.1⟩
      · rintro ⟨⟨-, hT2⟩, hT1⟩; exact ⟨hT1, hT2⟩
    · apply div_le_div_of_nonneg_right _ hE0p.le
      refine h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  -- sum over x, swap with T
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hswap : ∑ x ∈ S, ∑ T ∈ Pw.filter (fun T => T ⊆ P5 (x - z).natAbs), Gr r T =
      ∑ T ∈ Pw, Gr r T * ((S.filter (fun x => ∀ p ∈ T, (p : ℤ) ∣ x - z)).card : ℝ) := by
    rw [Finset.sum_comm' (t' := Pw) (s' := fun T => S.filter (fun x => T ⊆ P5 (x - z).natAbs))]
    · apply sum_congr rfl; intro T hT
      rw [sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      refine congrArg Finset.card (Finset.filter_congr ?_); intro x hx
      constructor
      · intro h p hp
        have := (mem_filter.mp (h hp))
        exact Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors this.1)
      · intro h p hp
        simp only [P5, mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨(hPw T hT p hp).1, Int.natCast_dvd.mp (h p hp), hxz x hx⟩, (hPw T hT p hp).2⟩
    · intro x T; simp only [mem_filter]; tauto
  rw [hswap] at hsum
  -- bound each T
  have hT : ∀ T ∈ Pw, Gr r T * ((S.filter (fun x => ∀ p ∈ T, (p : ℤ) ∣ x - z)).card : ℝ) ≤
      Cj * (FK K * FK m) ^ j / lam ^ j *
        ((B / m : ℝ) * ∏ p ∈ T, phiw j r m p + Gr r T * FK (RT m T) ^ j) := by
    intro T hTw
    have hTp := hPw T hTw
    have hR0 := RT_pos m T (fun p hp => (hTp p hp).1)
    have hRE : (RT m T : ℝ) ≤ E0 := by
      have h1 : RT m T ∣ ∏ p ∈ T, p := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      have h2 := Nat.le_of_dvd (Finset.prod_pos (fun p hp => (hTp p hp).1.pos)) h1
      exact le_trans (by exact_mod_cast h2) (mem_filter.mp hTw).2
    obtain ⟨hl1, hl2, hl3⟩ := hcond (RT m T) hR0 hRE
    have hc := count_T ls j hj K hK a b hgood M0 c z B m hm X T hTp hl2 hl3
    have hG := Gr_nonneg r T (fun p hp => (hTp p hp).2)
    set U : ℕ := B / (m * RT m T) + 1
    have hU1 : (U : ℝ) ≤ B / (m * RT m T : ℝ) + 1 := by
      simp only [U]; push_cast
      have := Nat.cast_div_le (α := ℝ) (m := B) (n := m * RT m T); push_cast at this; linarith
    have hFm : FK (m * RT m T) ≤ FK m * FK (RT m T) := FK_mul_le m (RT m T) hm.ne' hR0.ne'
    have hlogU : 0 < Real.log U := by linarith
    have hFF : (FK K * FK (m * RT m T)) ^ j ≤ (FK K * FK m) ^ j * FK (RT m T) ^ j := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by have := FK_pos K; have := FK_pos (m * RT m T); positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hFm (FK_pos K).le
    calc Gr r T * ((S.filter (fun x => ∀ p ∈ T, (p : ℤ) ∣ x - z)).card : ℝ)
        ≤ Gr r T * (Cj * U * (FK K * FK (m * RT m T)) ^ j / Real.log U ^ j) :=
          mul_le_mul_of_nonneg_left hc hG
      _ ≤ Gr r T * (Cj * (B / (m * RT m T : ℝ) + 1) * ((FK K * FK m) ^ j * FK (RT m T) ^ j) / lam ^ j) := by
          apply mul_le_mul_of_nonneg_left _ hG
          have hlj : lam ^ j ≤ Real.log U ^ j := pow_le_pow_left₀ hlam.le hl1 j
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hA : Cj * U * (FK K * FK (m * RT m T)) ^ j ≤
              Cj * (B / (m * RT m T : ℝ) + 1) * ((FK K * FK m) ^ j * FK (RT m T) ^ j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hU1 hCj.le) hFF
              (by have := FK_pos K; have := FK_pos (m * RT m T); positivity)
              (by have := hCj.le; positivity)
          have hB0 : 0 ≤ Cj * (B / (m * RT m T : ℝ) + 1) * ((FK K * FK m) ^ j * FK (RT m T) ^ j) := by
            have := FK_pos K; have := FK_pos m; have := FK_pos (RT m T); positivity
          calc Cj * U * (FK K * FK (m * RT m T)) ^ j * lam ^ j
              ≤ Cj * (B / (m * RT m T : ℝ) + 1) * ((FK K * FK m) ^ j * FK (RT m T) ^ j) * lam ^ j :=
                mul_le_mul_of_nonneg_right hA (by positivity)
            _ ≤ Cj * (B / (m * RT m T : ℝ) + 1) * ((FK K * FK m) ^ j * FK (RT m T) ^ j) * Real.log U ^ j :=
                mul_le_mul_of_nonneg_left hlj hB0
      _ = Cj * (FK K * FK m) ^ j / lam ^ j *
            ((B / m : ℝ) * (Gr r T * FK (RT m T) ^ j / RT m T) + Gr r T * FK (RT m T) ^ j) := by
          have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          have : (RT m T : ℝ) ≠ 0 := by exact_mod_cast hR0.ne'
          push_cast; field_simp
      _ = _ := by rw [Gr_RT j r m T hTp]
  have hsumT := Finset.sum_le_sum hT
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsumT
  -- Σ_T Π φ ≤ Π(1+φ) ≤ F(m)^r Eprod
  have hphi0 : ∀ p ∈ Pp, 0 ≤ phiw j r m p := by
    intro p hp
    simp only [Pp, mem_filter, mem_Icc] at hp
    unfold phiw
    apply mul_nonneg (fp_pow_sub_nonneg p r hp.1.1)
    split_ifs
    · norm_num
    · have : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have := fp_ge_one p hp.1.1
      positivity
  have hE1 : ∑ T ∈ Pw, ∏ p ∈ T, phiw j r m p ≤ FK m ^ r *
      ∏ p ∈ Pp, (1 + (fp p ^ r - 1) * fp p ^ j / p) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun T hT _ => Finset.prod_nonneg (fun p hp => hphi0 p (mem_powerset.mp hT hp)))).trans ?_
    rw [subset_sum, ← Finset.prod_filter_mul_prod_filter_not Pp (fun p => p ∣ m)]
    apply mul_le_mul
    · -- primes dividing m
      calc ∏ p ∈ Pp.filter (fun p => p ∣ m), (1 + phiw j r m p)
          = ∏ p ∈ Pp.filter (fun p => p ∣ m), fp p ^ r := by
            apply prod_congr rfl; intro p hp
            simp only [phiw, if_pos (mem_filter.mp hp).2]; ring
        _ ≤ ∏ p ∈ P5 m, fp p ^ r := by
            apply prod_mono_superset
            · intro p hp
              simp only [Pp, mem_filter, mem_Icc] at hp
              simp only [P5, mem_filter, Nat.mem_primeFactors]
              exact ⟨⟨hp.1.2, hp.2, hm.ne'⟩, hp.1.1.1⟩
            · intro p hp; exact one_le_pow₀ (fp_ge_one p (mem_filter.mp hp).2)
        _ = FK m ^ r := by rw [FK_eq, Finset.prod_pow]
    · calc ∏ p ∈ Pp.filter (fun p => ¬ p ∣ m), (1 + phiw j r m p)
          = ∏ p ∈ Pp.filter (fun p => ¬ p ∣ m), (1 + (fp p ^ r - 1) * fp p ^ j / p) := by
            apply prod_congr rfl; intro p hp
            simp only [phiw, if_neg (mem_filter.mp hp).2]; ring
        _ ≤ _ := prod_mono_superset _ _ _ (Finset.filter_subset _ _) ?_
      intro p hp
      simp only [Pp, mem_filter, mem_Icc] at hp
      have := fp_pow_sub_nonneg p r hp.1.1
      have : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have := fp_ge_one p hp.1.1
      have : 0 ≤ (fp p ^ r - 1) * fp p ^ j / p := by positivity
      linarith
    · exact Finset.prod_nonneg (fun p hp => by
        have := hphi0 p (mem_filter.mp hp).1; linarith)
    · exact le_trans zero_le_one (one_le_pow₀ (FK_one_le m))
  -- Σ_T G F(R)^j ≤ E0²
  have hE2 : ∑ T ∈ Pw, Gr r T * FK (RT m T) ^ j ≤ E0 ^ 2 := by
    have each : ∀ T ∈ Pw, Gr r T * FK (RT m T) ^ j ≤ E0 := by
      intro T hTw
      have hTp := hPw T hTw
      have hj2 : j ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
      calc Gr r T * FK (RT m T) ^ j ≤ ∏ p ∈ T, ((fp p ^ r - 1) * fp p ^ j) := by
            rw [FK_RT m T hTp, Gr, ← Finset.prod_pow, Finset.prod_mul_distrib]
            apply mul_le_mul_of_nonneg_left _ (Gr_nonneg r T (fun p hp => (hTp p hp).2))
            apply prod_mono_superset _ _ _ (Finset.filter_subset _ _)
            intro p hp; exact one_le_pow₀ (fp_ge_one p (hTp p hp).2)
        _ ≤ ∏ p ∈ T, (p : ℝ) := by
            apply Finset.prod_le_prod₀
            · intro p hp
              exact mul_nonneg (fp_pow_sub_nonneg p r (hTp p hp).2)
                (le_trans zero_le_one (one_le_pow₀ (fp_ge_one p (hTp p hp).2)))
            · intro p hp
              have h1 := fp_pow_sub_le_three p r (hTp p hp).2 hr
              have h2 : fp p ^ j ≤ (5 / 4) ^ 2 := by
                calc fp p ^ j ≤ fp p ^ 2 := pow_le_pow_right₀ (fp_ge_one p (hTp p hp).2) hj2
                  _ ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ (by linarith [fp_ge_one p (hTp p hp).2])
                      (fp_le p (hTp p hp).2) 2
              have h0 := fp_pow_sub_nonneg p r (hTp p hp).2
              have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).2
              nlinarith only [h0, h1, h2, hp5]
        _ = ((∏ p ∈ T, p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ E0 := (mem_filter.mp hTw).2
    have hcard : (Pw.card : ℝ) ≤ E0 := by
      have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) Pw := by
        intro T hT T' hT' h
        have e1 := Nat.primeFactors_prod (fun p hp => (hPw T hT p hp).1)
        have e2 := Nat.primeFactors_prod (fun p hp => (hPw T' hT' p hp).1)
        simp only at h
        rw [← e1, ← e2, h]
      have hmap : ∀ T ∈ Pw, (∏ p ∈ T, p) ∈ Icc 1 ⌊E0⌋₊ := by
        intro T hT
        simp only [mem_Icc]
        refine ⟨Finset.prod_pos (fun p hp => (hPw T hT p hp).1.pos), Nat.le_floor ?_⟩
        exact (mem_filter.mp hT).2
      have := Finset.card_le_card_of_injOn _ hmap hinj
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
    calc ∑ T ∈ Pw, Gr r T * FK (RT m T) ^ j ≤ ∑ T ∈ Pw, E0 := sum_le_sum each
      _ = Pw.card * E0 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ E0 * E0 := mul_le_mul_of_nonneg_right hcard hE0p.le
      _ = E0 ^ 2 := by ring
  -- combine
  have hpref : 0 ≤ Cj * (FK K * FK m) ^ j / lam ^ j := by
    have := FK_pos K; have := FK_pos m; positivity
  have hBm : 0 ≤ (B / m : ℝ) := by positivity
  calc ∑ x ∈ S, FK (x - z).natAbs ^ r
      ≤ ∑ T ∈ Pw, Gr r T * ((S.filter (fun x => ∀ p ∈ T, (p : ℤ) ∣ x - z)).card : ℝ) +
          S.card * ((16 : ℝ) ^ (16 ^ 1000 : ℕ) * W ^ ((1 : ℝ) / 1000) / E0) := hsum
    _ ≤ Cj * (FK K * FK m) ^ j / lam ^ j * ((B / m : ℝ) * ∑ T ∈ Pw, ∏ p ∈ T, phiw j r m p +
          ∑ T ∈ Pw, Gr r T * FK (RT m T) ^ j) +
          S.card * ((16 : ℝ) ^ (16 ^ 1000 : ℕ) * W ^ ((1 : ℝ) / 1000) / E0) := by
        exact add_le_add hsumT le_rfl
    _ ≤ Cj * (FK K * FK m) ^ j / lam ^ j * ((B / m : ℝ) * (FK m ^ r *
          ∏ p ∈ Pp, (1 + (fp p ^ r - 1) * fp p ^ j / p)) + E0 ^ 2) +
          S.card * ((16 : ℝ) ^ (16 ^ 1000 : ℕ) * W ^ ((1 : ℝ) / 1000) / E0) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hpref) le_rfl
        exact add_le_add (mul_le_mul_of_nonneg_left hE1 hBm) hE2
    _ = _ := by ring

end ReviewB2
