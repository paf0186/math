/- Source: claude-young-review, Review/Almost/ModelLocal.lean. -/
import WithBV.Review.LocalCount
import WithBV.Review.Forms
import WithBV.Review.Almost.Forms18Of

/-!
# The local factors of the model count (almost.tex Section 5)

`Kn n p` counts pairs `(L, q)` modulo `p` with `q, 2L-1, n-qL-1, 2L-2n+2qL-1`
all nonzero; it equals `LocalCount.K`. The product of the normalized
factors `K_p(n) p^2/(p-1)^4` over `3 <= p <= z` is at least
`(9/32) exp(-9 sum_{p | (n-1)(2n+1)} 1/p)`, and few `n` have a large sum.
-/

open Finset Real

namespace Review.Almost

/-- The local condition at `p`, on natural representatives. -/
def goodN (n p a b : ℕ) : Prop :=
  (b : ZMod p) ≠ 0 ∧ 2 * (a : ZMod p) - 1 ≠ 0 ∧ (n : ZMod p) - (b : ZMod p) * (a : ZMod p) - 1 ≠ 0 ∧
    2 * (a : ZMod p) - 2 * (n : ZMod p) + 2 * (b : ZMod p) * (a : ZMod p) - 1 ≠ 0

instance (n p a b : ℕ) : Decidable (goodN n p a b) := by unfold goodN; infer_instance

noncomputable def Kn (n p : ℕ) : ℕ :=
  ((range p ×ˢ range p).filter fun ab => goodN n p ab.1 ab.2).card

theorem Kn_eq_K (n p : ℕ) [hp : Fact p.Prime] : Kn n p = LocalCount.K (n : ZMod p) := by
  classical
  unfold Kn LocalCount.K
  have p0 : 0 < p := hp.out.pos
  haveI : NeZero p := ⟨p0.ne'⟩
  refine card_nbij' (fun ab => ((ab.1 : ZMod p), (ab.2 : ZMod p))) (fun x => (x.1.val, x.2.val))
    ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ, true_and] at hab ⊢
    exact hab.2
  · intro x hx
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ, true_and, mem_product,
      mem_range] at hx ⊢
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
    unfold goodN; simpa [ZMod.natCast_val, ZMod.cast_id] using hx
  · intro ab hab
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_product, mem_range] at hab
    ext <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt hab.1.1, Nat.mod_eq_of_lt hab.1.2]
  · intro x _
    simp [ZMod.natCast_val, ZMod.cast_id]

theorem Kn3 (n : ℕ) : 1 ≤ Kn n 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [Kn_eq_K]
  obtain ⟨L, q, h⟩ := Review.Forms.almost_K3 (n : ZMod 3)
  unfold LocalCount.K
  apply card_pos.mpr
  exact ⟨(L, q), mem_filter.mpr ⟨mem_univ _, h⟩⟩

/-- `p` divides `(n-1)(2n+1)` exactly when that product vanishes in `ZMod p`. -/
theorem dvd_iff_zero (n p : ℕ) (hn : 1 ≤ n) :
    p ∣ (n - 1) * (2 * n + 1) ↔ ((n : ZMod p) - 1) * (2 * (n : ZMod p) + 1) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub hn]
  rfl

theorem Kn_lower (n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hn : 1 ≤ n) :
    (p - 2) * (p - 3) + (if p ∣ (n - 1) * (2 * n + 1) then 0 else p - 1) ≤ Kn n p := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Kn_eq_K]
  have := LocalCount.K_lower (p := p) (n : ZMod p) h5
  by_cases d : p ∣ (n - 1) * (2 * n + 1)
  · rw [if_pos d]; omega
  · rw [if_neg d]
    rwa [if_pos (fun h => d ((dvd_iff_zero n p hn).mpr h))] at this

/-- The normalized local factor `K_p(n) / (p^2 (1-1/p)^4) = K_p(n) p^2/(p-1)^4`. -/
noncomputable def fK (n p : ℕ) : ℝ := (Kn n p : ℝ) * (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 4

theorem fK_nonneg (n p : ℕ) : 0 ≤ fK n p := by
  unfold fK; positivity

/-- `1 - x >= exp(-3x)` for `0 <= x <= 2/3`. -/
theorem one_sub_ge_exp (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) : exp (-(3 * x)) ≤ 1 - x := by
  have h := add_one_le_exp (3 * x)
  rw [exp_neg]
  calc (exp (3 * x))⁻¹ ≤ (3 * x + 1)⁻¹ := inv_anti₀ (by linarith) h
    _ ≤ 1 - x := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith

theorem fK_bad (n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hn : 1 ≤ n) :
    exp (-(9 / (p : ℝ))) ≤ fK n p := by
  have k := Kn_lower n p hp h5 hn
  have pR : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have kR : ((p : ℝ) - 2) * (p - 3) ≤ Kn n p := by
    have : (p - 2) * (p - 3) ≤ Kn n p := le_trans (Nat.le_add_right _ _) k
    have e : (((p - 2) * (p - 3) : ℕ) : ℝ) = ((p : ℝ) - 2) * (p - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [← e]; exact_mod_cast this
  have bf := Review.Forms.almost_bad_factor p pR
  have ex := one_sub_ge_exp (3 / p) (by positivity) (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have : 3 * (3 / (p : ℝ)) = 9 / p := by ring
  rw [this] at ex
  calc exp (-(9 / (p : ℝ))) ≤ 1 - 3 / p := ex
    _ ≤ (p - 2) * (p - 3) * p ^ 2 / (p - 1) ^ 4 := bf
    _ ≤ fK n p := by
        unfold fK
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right kR (by positivity)

theorem fK_good (n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hn : 1 ≤ n)
    (hd : ¬ p ∣ (n - 1) * (2 * n + 1)) : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ fK n p := by
  have k := Kn_lower n p hp h5 hn
  rw [if_neg hd] at k
  have pR : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have kR : ((p : ℝ) - 2) * (p - 3) + (p - 1) ≤ Kn n p := by
    have e : (((p - 2) * (p - 3) + (p - 1) : ℕ) : ℝ) = ((p : ℝ) - 2) * (p - 3) + (p - 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]; push_cast; ring
    rw [← e]; exact_mod_cast k
  have gf := Review.Forms.almost_generic_factor p (by linarith)
  have p1 : (0 : ℝ) < p - 1 := by linarith
  have : ((p : ℝ) ^ 2 - 4 * p + 1) / ((p : ℝ) - 1) ^ 4 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 - ((p : ℝ) ^ 2 - 4 * p + 1) / ((p : ℝ) - 1) ^ 4 := by linarith
    _ = (((p : ℝ) - 2) * (p - 3) + (p - 1)) * (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 4 := gf.symm
    _ ≤ fK n p := by
        unfold fK
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right kR (by positivity)

theorem primesIn_three (z : ℕ) (hz : 3 ≤ z) : primesIn 3 z = insert 3 (primesIn 5 z) := by
  ext p; simp only [primesIn, mem_filter, mem_Icc, mem_insert]; constructor
  · rintro ⟨⟨a, b⟩, c⟩
    by_cases h3 : p = 3
    · exact Or.inl h3
    · right; refine ⟨⟨?_, b⟩, c⟩
      by_contra h
      have : p = 4 := by omega
      subst this; exact absurd c (by decide)
  · rintro (rfl | ⟨⟨a, b⟩, c⟩)
    · exact ⟨⟨le_rfl, hz⟩, by decide⟩
    · exact ⟨⟨by omega, b⟩, c⟩

theorem mem5 {z p : ℕ} (hp : p ∈ primesIn 5 z) : p.Prime ∧ 5 ≤ p :=
  ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).1⟩

open Classical in
theorem prod_bad (z n : ℕ) (hn : 1 ≤ n) :
    exp (-(9 * ∑ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)), 1 / (p : ℝ))) ≤
      ∏ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)), fK n p := by
  rw [mul_sum, ← sum_neg_distrib, exp_sum]
  apply prod_le_prod₀ (fun p _ => (exp_pos _).le)
  intro p hp
  obtain ⟨pp, p5⟩ := mem5 (mem_filter.mp hp).1
  have e : -(9 * (1 / (p : ℝ))) = -(9 / p) := by ring
  rw [e]; exact fK_bad n p pp p5 hn

open Classical in
theorem sum_good (z n : ℕ) :
    ∑ p ∈ (primesIn 5 z).filter (fun p => ¬ p ∣ (n - 1) * (2 * n + 1)), 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
  set good := (primesIn 5 z).filter (fun p => ¬ p ∣ (n - 1) * (2 * n + 1))
  have inj : Set.InjOn (fun p : ℕ => (p - 1 : ℕ)) good := by
    intro a ha b hb e
    have := (mem5 (mem_filter.mp ha).1).2; have := (mem5 (mem_filter.mp hb).1).2
    simp only at e; omega
  have img : good.image (fun p : ℕ => (p - 1 : ℕ)) ⊆ Ioo 3 z := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have := (mem5 (mem_filter.mp hp).1).2
    have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  calc ∑ p ∈ good, 1 / ((p : ℝ) - 1) ^ 2 =
        ∑ m ∈ good.image (fun p : ℕ => (p - 1 : ℕ)), ((m : ℝ) ^ 2)⁻¹ := by
        rw [sum_image inj]
        refine sum_congr rfl fun p hp => ?_
        have := (mem5 (mem_filter.mp hp).1).2
        rw [Nat.cast_sub (by omega)]; simp
    _ ≤ ∑ m ∈ Ioo 3 z, ((m : ℝ) ^ 2)⁻¹ := sum_le_sum_of_subset_of_nonneg img fun _ _ _ => by positivity
    _ ≤ 2 / ((3 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 3 z
    _ = 1 / 2 := by norm_num

open Classical in
theorem prod_good (z n : ℕ) (hn : 1 ≤ n) :
    1 / 2 ≤ ∏ p ∈ (primesIn 5 z).filter (fun p => ¬ p ∣ (n - 1) * (2 * n + 1)), fK n p := by
  set good := (primesIn 5 z).filter (fun p => ¬ p ∣ (n - 1) * (2 * n + 1))
  have each : ∀ p ∈ good, 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ fK n p := fun p hp =>
    fK_good n p (mem5 (mem_filter.mp hp).1).1 (mem5 (mem_filter.mp hp).1).2 hn (mem_filter.mp hp).2
  have a0 : ∀ p ∈ good, 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := fun p hp => by positivity
  have a1 : ∀ p ∈ good, 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := fun p hp => by
    have : (5 : ℝ) ≤ p := by exact_mod_cast (mem5 (mem_filter.mp hp).1).2
    rw [div_le_one (by nlinarith)]; nlinarith
  calc (1 : ℝ) / 2 ≤ 1 - ∑ p ∈ good, 1 / ((p : ℝ) - 1) ^ 2 := by linarith [sum_good z n]
    _ ≤ ∏ p ∈ good, (1 - 1 / ((p : ℝ) - 1) ^ 2) := one_sub_sum_le_prod good _ a0 a1
    _ ≤ ∏ p ∈ good, fK n p := prod_le_prod₀ (fun p hp => by linarith [a1 p hp]) each

theorem fK3 (n : ℕ) : 9 / 16 ≤ fK n 3 := by
  have h : (1 : ℝ) ≤ Kn n 3 := by exact_mod_cast Kn3 n
  have e : fK n 3 = (Kn n 3 : ℝ) * (9 / 16) := by
    unfold fK; norm_num; ring
  rw [e]; linarith

open Classical in
/-- `prod_{3 <= p <= z} K_p(n)/(p^2(1-1/p)^4) >= (9/32) exp(-9 sum_{p | (n-1)(2n+1)} 1/p)`. -/
theorem prod_lower (z n : ℕ) (hz : 3 ≤ z) (hn : 1 ≤ n) :
    9 / 32 * exp (-(9 * ∑ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)),
      1 / (p : ℝ))) ≤ ∏ p ∈ primesIn 3 z, fK n p := by
  have n3 : 3 ∉ primesIn 5 z := by simp [primesIn]
  rw [primesIn_three z hz, prod_insert n3,
    ← prod_filter_mul_prod_filter_not (primesIn 5 z) (fun p => p ∣ (n - 1) * (2 * n + 1))]
  have f3 : 9 / 16 ≤ fK n 3 := fK3 n
  have hb := prod_bad z n hn
  have hg := prod_good z n hn
  have pb : 0 ≤ ∏ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)), fK n p :=
    prod_nonneg fun p _ => fK_nonneg n p
  set E := exp (-(9 * ∑ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)), 1 / (p : ℝ)))
  set Pb := ∏ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)), fK n p
  set Pg := ∏ p ∈ (primesIn 5 z).filter (fun p => ¬ p ∣ (n - 1) * (2 * n + 1)), fK n p
  have E0 : 0 ≤ E := (exp_pos _).le
  have f0 := fK_nonneg n 3
  calc 9 / 32 * E = 9 / 16 * E * (1 / 2) := by ring
    _ ≤ (fK n 3 * Pb) * Pg := mul_le_mul (mul_le_mul f3 hb E0 f0) hg (by norm_num) (mul_nonneg f0 pb)
    _ = fK n 3 * (Pb * Pg) := by ring

/-- At most `X/p + 2` integers in `[X, 2X]` lie in one class modulo `p`. -/
theorem class_count (X p c : ℕ) (hp : 0 < p) :
    (((Icc X (2 * X)).filter fun n => n % p = c).card : ℝ) ≤ X / p + 2 := by
  classical
  have inj : Set.InjOn (fun n => n / p) ((Icc X (2 * X)).filter fun n => n % p = c) := by
    intro a ha b hb e
    have ea := Nat.div_add_mod a p
    have eb := Nat.div_add_mod b p
    rw [(mem_filter.mp ha).2] at ea
    rw [(mem_filter.mp hb).2] at eb
    simp only at e
    rw [← ea, ← eb, e]
  have maps : ∀ n ∈ (Icc X (2 * X)).filter (fun n => n % p = c), n / p ∈ Icc (X / p) (2 * X / p) := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
  have := card_le_card_of_injOn _ maps inj
  rw [Nat.card_Icc] at this
  have pR : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ((2 * X / p : ℕ) : ℝ) ≤ 2 * X / p := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * X) (n := p); push_cast at this; exact this
  have h2 : (X : ℝ) / p - 1 ≤ ((X / p : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := X) hp
    rw [sub_le_iff_le_add, div_le_iff₀ pR]
    have : (X : ℝ) < (X / p : ℕ) * p + p := by exact_mod_cast this
    linarith
  have h3 : ((2 * X / p + 1 - X / p : ℕ) : ℝ) ≤ (2 * X / p : ℕ) + 1 - (X / p : ℕ) := by
    have : X / p ≤ 2 * X / p + 1 := by
      have := Nat.div_le_div_right (c := p) (show X ≤ 2 * X by omega); omega
    rw [Nat.cast_sub this]; push_cast; rfl
  calc _ ≤ ((2 * X / p + 1 - X / p : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := h3
    _ ≤ 2 * X / p + 1 - (X / p - 1) := by linarith
    _ = X / p + 2 := by ring

open Classical in
/-- Markov: few `n` have a large sum `sum_{p | (n-1)(2n+1), 5 <= p <= z} 1/p`. -/
theorem markov (z X : ℕ) (K : ℝ) (hK : 0 < K) (hzX : z ≤ X) (hX : 1 ≤ X) :
    (((Icc X (2 * X)).filter fun n =>
      K < ∑ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)), 1 / (p : ℝ)).card : ℝ) ≤
      6 * X / K := by
  set S : ℕ → ℝ := fun n => ∑ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)),
    1 / (p : ℝ)
  have S0 : ∀ n, 0 ≤ S n := fun n => sum_nonneg fun p _ => by positivity
  set F := (Icc X (2 * X)).filter fun n => K < S n
  have cardK : (F.card : ℝ) * K ≤ ∑ n ∈ Icc X (2 * X), S n := by
    calc (F.card : ℝ) * K = ∑ _n ∈ F, K := by simp
      _ ≤ ∑ n ∈ F, S n := sum_le_sum fun n hn => (mem_filter.mp hn).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => S0 n
  -- swap and count
  have swap : ∑ n ∈ Icc X (2 * X), S n = ∑ p ∈ primesIn 5 z, (1 / (p : ℝ)) *
      (((Icc X (2 * X)).filter fun n => p ∣ (n - 1) * (2 * n + 1)).card : ℝ) := by
    simp only [S, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun n _ => by split_ifs <;> simp
  have each : ∀ p ∈ primesIn 5 z,
      (((Icc X (2 * X)).filter fun n => p ∣ (n - 1) * (2 * n + 1)).card : ℝ) ≤ 2 * (X / p + 2) := by
    intro p hp
    have pp := (mem_filter.mp hp).2
    have p5 := (mem_Icc.mp (mem_filter.mp hp).1).1
    have sub : (Icc X (2 * X)).filter (fun n => p ∣ (n - 1) * (2 * n + 1)) ⊆
        ((Icc X (2 * X)).filter fun n => n % p = 1) ∪
          ((Icc X (2 * X)).filter fun n => n % p = (p - 1) / 2) := by
      intro n hn
      obtain ⟨hI, hd⟩ := mem_filter.mp hn
      have n1 : 1 ≤ n := by have := (mem_Icc.mp hI).1; omega
      rcases (Nat.Prime.dvd_mul pp).mp hd with d | d
      · refine mem_union_left _ (mem_filter.mpr ⟨hI, ?_⟩)
        have := (Nat.modEq_iff_dvd' n1).mpr d
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] at this; exact this.symm
      · refine mem_union_right _ (mem_filter.mpr ⟨hI, ?_⟩)
        obtain ⟨k, hk⟩ := d
        obtain ⟨r, hr⟩ := pp.odd_of_ne_two (by omega)
        have kodd : Odd k := by
          rcases Nat.even_or_odd k with ⟨j, hj⟩ | h
          · exfalso
            have : (2 * n + 1) % 2 = (p * (j + j)) % 2 := by rw [hk, hj]
            rw [show p * (j + j) = 2 * (p * j) by ring] at this
            omega
          · exact h
        obtain ⟨m, hm⟩ := kodd
        have h2 : 2 * n + 1 = 2 * (p * m) + p := by rw [hk, hm]; ring
        have e2 : n = p * m + r := by
          generalize p * m = t at h2 ⊢; omega
        rw [e2, Nat.mul_add_mod, show (p - 1) / 2 = r by omega]
        exact Nat.mod_eq_of_lt (by omega)
    calc _ ≤ ((((Icc X (2 * X)).filter fun n => n % p = 1) ∪
            ((Icc X (2 * X)).filter fun n => n % p = (p - 1) / 2)).card : ℝ) := by
          exact_mod_cast card_le_card sub
      _ ≤ ((Icc X (2 * X)).filter fun n => n % p = 1).card +
            ((Icc X (2 * X)).filter fun n => n % p = (p - 1) / 2).card := by
          exact_mod_cast card_union_le _ _
      _ ≤ (X / p + 2) + (X / p + 2) := add_le_add (class_count X p 1 pp.pos) (class_count X p _ pp.pos)
      _ = 2 * (X / p + 2) := by ring
  have total : ∑ n ∈ Icc X (2 * X), S n ≤ 6 * X := by
    rw [swap]
    have h1p : ∀ p ∈ primesIn 5 z, (1 : ℝ) ≤ p := fun p hp => by
      exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    calc ∑ p ∈ primesIn 5 z, (1 / (p : ℝ)) *
          (((Icc X (2 * X)).filter fun n => p ∣ (n - 1) * (2 * n + 1)).card : ℝ)
        ≤ ∑ p ∈ primesIn 5 z, (1 / (p : ℝ)) * (2 * (X / p + 2)) :=
          sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (each p hp) (by positivity)
      _ = ∑ p ∈ primesIn 5 z, (2 * X * ((p : ℝ) ^ 2)⁻¹ + 4 * (1 / (p : ℝ))) := by
          refine sum_congr rfl fun p hp => ?_
          have := h1p p hp; field_simp; ring
      _ = 2 * X * ∑ p ∈ primesIn 5 z, ((p : ℝ) ^ 2)⁻¹ + 4 * ∑ p ∈ primesIn 5 z, 1 / (p : ℝ) := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * X * 1 + 4 * X := by
          gcongr
          · calc ∑ p ∈ primesIn 5 z, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo 1 (z + 1), ((i : ℝ) ^ 2)⁻¹ := by
                  apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => by positivity
                  intro p hp; have := mem_Icc.mp (mem_filter.mp hp).1
                  exact mem_Ioo.mpr ⟨by omega, by omega⟩
              _ ≤ 2 / ((1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 (z + 1)
              _ = 1 := by norm_num
          · calc ∑ p ∈ primesIn 5 z, 1 / (p : ℝ) ≤ ∑ _p ∈ primesIn 5 z, (1 : ℝ) :=
                  sum_le_sum fun p hp => by
                    rw [div_le_one (by linarith [h1p p hp])]; exact h1p p hp
              _ = (primesIn 5 z).card := by simp
              _ ≤ z := by
                  have : (primesIn 5 z).card ≤ (Icc 5 z).card := card_le_card (filter_subset _ _)
                  rw [Nat.card_Icc] at this
                  have : (primesIn 5 z).card ≤ z := by omega
                  exact_mod_cast this
              _ ≤ X := by exact_mod_cast hzX
      _ = 6 * X := by ring
  rw [le_div_iff₀ hK]
  linarith

end Review.Almost
