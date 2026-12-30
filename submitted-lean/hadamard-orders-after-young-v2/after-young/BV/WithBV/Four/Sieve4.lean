/- Source: claude-review-four, Young/Review/Sieve4.lean.
   The added parameter tracks the large sieve constant. -/
import WithBV.Four.LargeSieve
import WithBV.Four.Young52

/-!
# Four linear forms in the arithmetic large sieve

For four integer forms `a_i + b_i y` whose slopes and pairwise determinants
are prime to every sieving prime, a set of `y < M` at which all four values
are primes `>= Z` avoids four classes modulo each prime `11 <= l < Z`
not dividing `D`. With the denominator bound this gives
`|S| << M G(D)^2 / (log Z)^4` when `Q^2 <= M`.
-/

open Finset Real
namespace Young.Review.S4
open scoped Classical

/-- The sieving primes: `11 <= l < Z`, `l ∤ D`. -/
noncomputable def SP (Z D : ℕ) : Finset ℕ := (Z.primesBelow).filter (fun l => 11 ≤ l ∧ ¬ l ∣ D)

/-- The four excluded classes modulo `l`. -/
noncomputable def roots (a b : Fin 4 → ℤ) (l : ℕ) : Finset ℕ :=
  univ.image (fun i : Fin 4 => ((-(a i : ZMod l)) * (b i : ZMod l)⁻¹).val)

theorem roots_card (a b : Fin 4 → ℤ) {l : ℕ} (hl : l.Prime)
    (hb : ∀ i, ¬ (l:ℤ) ∣ b i)
    (hdet : ∀ i j, i ≠ j → ¬ (l:ℤ) ∣ (a i * b j - a j * b i)) : (roots a b l).card = 4 := by
  haveI := Fact.mk hl
  unfold roots
  rw [card_image_of_injective _ ?_]
  · simp
  intro i j hij
  by_contra hne
  apply hdet i j hne
  simp only at hij
  have bi : (b i : ZMod l) ≠ 0 := fun h => hb i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have bj : (b j : ZMod l) ≠ 0 := fun h => hb j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have e := ZMod.val_injective l hij
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  field_simp at e
  linear_combination -e

theorem roots_lt (a b : Fin 4 → ℤ) {l : ℕ} (hl : l.Prime) : ∀ e ∈ roots a b l, e < l := by
  haveI := Fact.mk hl
  intro e he
  obtain ⟨i, -, rfl⟩ := mem_image.mp he
  exact ZMod.val_lt _

/-- A value of a form at a point in a root class is divisible by `l`. -/
theorem not_mem_roots (a b : Fin 4 → ℤ) {l : ℕ} (hl : l.Prime) (hb : ∀ i, ¬ (l:ℤ) ∣ b i)
    (y : ℕ) (hy : ∀ i, ¬ (l:ℤ) ∣ (a i + b i * y)) : y % l ∉ roots a b l := by
  haveI := Fact.mk hl
  intro h
  obtain ⟨i, -, hi⟩ := mem_image.mp h
  apply hy i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have bi : (b i : ZMod l) ≠ 0 := fun h => hb i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have : ((y : ZMod l)) = (-(a i : ZMod l)) * (b i : ZMod l)⁻¹ := by
    apply ZMod.val_injective
    rw [hi, ZMod.val_natCast]
  push_cast
  rw [this]
  field_simp
  ring

theorem small_primes {l : ℕ} (hl : l.Prime) (h : l < 11) : l ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  have := hl.two_le
  interval_cases l <;> simp_all <;> exact absurd hl (by decide)

theorem one_add_g4 {l : ℕ} (hl : 5 ≤ l) : 1 + LS.g4 l = (1 - 4/(l:ℝ))⁻¹ := by
  unfold LS.g4
  have h5 : (5:ℝ) ≤ l := by exact_mod_cast hl
  have h0 : (l:ℝ) ≠ 0 := by linarith
  have h4 : (l:ℝ) - 4 ≠ 0 := by linarith
  rw [show (1:ℝ) - 4/l = (l - 4)/l by field_simp, inv_div]
  field_simp; ring

/-- The Euler product over the sieving primes. -/
theorem F_lower (Z D : ℕ) (hZ : 11 ≤ Z) (hD : D ≠ 0) :
    (exp (-1) * log Z * (8/35))^4 / Gf D ^ 2 ≤ ∏ l ∈ SP Z D, (1 + LS.g4 l) := by
  set A := (Z.primesBelow).filter (11 ≤ ·)
  have Apr : ∀ l ∈ A, l.Prime ∧ 11 ≤ l := fun l hl =>
    ⟨Nat.prime_of_mem_primesBelow (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
  have pos : ∀ l ∈ A, 0 < 1 + LS.g4 l := fun l hl => by
    rw [one_add_g4 (by have := (Apr l hl).2; omega)]
    have : (11:ℝ) ≤ l := by exact_mod_cast (Apr l hl).2
    have : 0 < 1 - 4/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  -- split A by divisibility of D
  have hsplit : ∏ l ∈ A, (1 + LS.g4 l) =
      (∏ l ∈ SP Z D, (1 + LS.g4 l)) * ∏ l ∈ A.filter (· ∣ D), (1 + LS.g4 l) := by
    rw [mul_comm, ← prod_filter_mul_prod_filter_not A (· ∣ D)]
    congr 1
    unfold SP A; rw [filter_filter]
  -- the D part is at most G(D)^2
  have hDpart : ∏ l ∈ A.filter (· ∣ D), (1 + LS.g4 l) ≤ Gf D ^ 2 := by
    unfold Gf; rw [← prod_pow]
    calc _ ≤ ∏ l ∈ A.filter (· ∣ D), (1 + 4/(l:ℝ))^2 := by
          refine prod_le_prod₀ (fun l hl => (pos l (mem_filter.mp hl).1).le) fun l hl => ?_
          have h11 : (11:ℝ) ≤ l := by exact_mod_cast (Apr l (mem_filter.mp hl).1).2
          rw [one_add_g4 (by have := (Apr l (mem_filter.mp hl).1).2; omega)]
          have q : 0 < 1 - 4/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
          rw [inv_le_iff_one_le_mul₀ q]
          rw [show (1 + 4/(l:ℝ))^2 * (1 - 4/l) = 1 + 4/l - 16/l^2 - 64/l^3 by ring]
          have a1 : 16/(l:ℝ)^2 ≤ 2/l := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have a2 : 64/(l:ℝ)^3 ≤ 1/l := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos (by linarith : (0:ℝ) < l) (by linarith : (0:ℝ) < l)]
          have : 16/(l:ℝ)^2 + 64/(l:ℝ)^3 ≤ 4/l := by
            have : (2:ℝ)/l + 1/l ≤ 4/l := by
              rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
            linarith
          linarith
      _ ≤ ∏ l ∈ D.primeFactors, (1 + 4/(l:ℝ))^2 := by
          apply prod_le_prod_of_subset_of_one_le₀
          · intro l hl
            obtain ⟨hA, hd⟩ := mem_filter.mp hl
            exact Nat.mem_primeFactors.mpr ⟨(Apr l hA).1, hd, hD⟩
          · intro l _; positivity
          · intro l _ _
            have : (0:ℝ) ≤ 4/(l:ℝ) := by positivity
            nlinarith
  -- the full A part is at least (e^{-1} log Z / (35/8))^4
  have mert := Mertens.prod_lower Z (by omega)
  have hsmall : ∏ l ∈ (Z.primesBelow).filter (· < 11), (1 - 1/(l:ℝ))⁻¹ ≤ 35/8 := by
    calc _ ≤ ∏ l ∈ ({2, 3, 5, 7} : Finset ℕ), (1 - 1/(l:ℝ))⁻¹ := by
          apply prod_le_prod_of_subset_of_one_le₀
          · intro l hl
            obtain ⟨h1, h2⟩ := mem_filter.mp hl
            exact small_primes (Nat.prime_of_mem_primesBelow h1) h2
          · intro l hl
            have h2 : (2:ℝ) ≤ l := by
              have := (Nat.prime_of_mem_primesBelow (mem_filter.mp hl).1).two_le
              exact_mod_cast this
            have q : 0 < 1 - 1/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
            positivity
          · intro l hl _
            have h2 : (2:ℝ) ≤ l := by
              rcases mem_insert.mp hl with h | h
              · rw [h]; norm_num
              rcases mem_insert.mp h with h | h
              · rw [h]; norm_num
              rcases mem_insert.mp h with h | h
              · rw [h]; norm_num
              · rw [mem_singleton.mp h]; norm_num
            have q : 0 < 1 - 1/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
            rw [le_inv_comm₀ zero_lt_one q, inv_one]
            have : 0 ≤ 1/(l:ℝ) := by positivity
            linarith
      _ = 35/8 := by norm_num
  have hAinv : exp (-1) * log Z * (8/35) ≤ ∏ l ∈ A, (1 - 1/(l:ℝ))⁻¹ := by
    have e := prod_filter_mul_prod_filter_not (Z.primesBelow) (· < 11)
      (fun l => (1 - 1/(l:ℝ))⁻¹)
    have hA : (Z.primesBelow).filter (fun l => ¬ l < 11) = A := by
      unfold A; congr 1; ext l; omega
    rw [hA] at e
    have p0 : 0 < ∏ l ∈ (Z.primesBelow).filter (· < 11), (1 - 1/(l:ℝ))⁻¹ := by
      refine prod_pos fun l hl => ?_
      have h2 : (2:ℝ) ≤ l := by
        exact_mod_cast (Nat.prime_of_mem_primesBelow (mem_filter.mp hl).1).two_le
      have q : 0 < 1 - 1/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    have pA : 0 ≤ ∏ l ∈ A, (1 - 1/(l:ℝ))⁻¹ := prod_nonneg fun l hl => by
      have : (11:ℝ) ≤ l := by exact_mod_cast (Apr l hl).2
      have q : 0 < 1 - 1/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    have : exp (-1) * log Z ≤ (35/8) * ∏ l ∈ A, (1 - 1/(l:ℝ))⁻¹ := by
      rw [← e] at mert; nlinarith
    linarith
  have hA4 : (exp (-1) * log Z * (8/35))^4 ≤ ∏ l ∈ A, (1 + LS.g4 l) := by
    calc _ ≤ (∏ l ∈ A, (1 - 1/(l:ℝ))⁻¹)^4 := by
          have : 0 ≤ exp (-1) * log Z * (8/35) := by
            have : 0 ≤ log (Z:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z))
            positivity
          exact pow_le_pow_left₀ this hAinv 4
      _ = ∏ l ∈ A, ((1 - 1/(l:ℝ))^4)⁻¹ := by rw [← prod_pow]; simp [inv_pow]
      _ ≤ ∏ l ∈ A, (1 + LS.g4 l) := by
          refine prod_le_prod₀ (fun l hl => ?_) fun l hl => ?_
          · have : (11:ℝ) ≤ l := by exact_mod_cast (Apr l hl).2
            have q : 0 < 1 - 1/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
            positivity
          · have h11 : (11:ℝ) ≤ l := by exact_mod_cast (Apr l hl).2
            rw [one_add_g4 (by have := (Apr l hl).2; omega)]
            have q4 : 0 < 1 - 4/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
            apply inv_anti₀ q4
            have := one_add_mul_le_pow (a := -(1/(l:ℝ))) (by
              have : 1/(l:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              linarith) 4
            have e : (1:ℝ) + -(1/l) = 1 - 1/l := by ring
            rw [e] at this
            have e2 : (4:ℝ)/l = 4*(1/l) := by ring
            push_cast at this
            linarith
  have G0 : 0 < Gf D ^ 2 := by have := Gf_one_le D; positivity
  have SP0 : 0 ≤ ∏ l ∈ SP Z D, (1 + LS.g4 l) := prod_nonneg fun l hl =>
    (pos l (by unfold SP at hl; exact mem_filter.mpr ⟨(mem_filter.mp hl).1,
      (mem_filter.mp hl).2.1⟩)).le
  rw [div_le_iff₀ G0]
  calc _ ≤ ∏ l ∈ A, (1 + LS.g4 l) := hA4
    _ = _ := hsplit
    _ ≤ (∏ l ∈ SP Z D, (1 + LS.g4 l)) * Gf D ^ 2 := mul_le_mul_of_nonneg_left hDpart SP0

/-- The four-form sieve bound. -/
theorem sieve4_with {K : ℝ} (hK : 0 < K) (ls : LS.ArithLargeSieveWith K) (a b : Fin 4 → ℤ) (M Z Qs D : ℕ) (hZ : 11 ≤ Z)
    (hZQ : Z ≤ Qs) (hD : D ≠ 0)
    (hb : ∀ l, l.Prime → ¬ l ∣ D → ∀ i, ¬ (l:ℤ) ∣ b i)
    (hdet : ∀ l, l.Prime → ¬ l ∣ D → ∀ i j, i ≠ j → ¬ (l:ℤ) ∣ (a i * b j - a j * b i))
    (S : Finset ℕ)
    (hS : ∀ y ∈ S, y < M ∧ ∀ i, (a i + b i * y).natAbs.Prime ∧ (Z:ℤ) ≤ a i + b i * y) :
    (S.card : ℝ) * ((exp (-1) * log Z * (8/35))^4 / Gf D ^ 2 *
      (1 - (∑ l ∈ SP Z D, 4 * log l / l) / log Qs)) ≤ K * (M + Qs^2) := by
  have spr : ∀ l ∈ SP Z D, l.Prime ∧ 11 ≤ l ∧ l < Z ∧ ¬ l ∣ D := by
    intro l hl
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hl
    exact ⟨Nat.prime_of_mem_primesBelow h1, h2, Nat.lt_of_mem_primesBelow h1, h3⟩
  have key := ls M Qs (SP Z D) (roots a b) S
    (fun l hl => by
      obtain ⟨pr, h11, hZl, hnd⟩ := spr l hl
      have c4 := roots_card a b pr (hb l pr hnd) (hdet l pr hnd)
      exact ⟨pr, by omega, roots_lt a b pr, by rw [c4]; omega⟩)
    (fun y hy => by
      obtain ⟨hyM, hval⟩ := hS y hy
      refine ⟨hyM, fun l hl => ?_⟩
      obtain ⟨pr, h11, hZl, hnd⟩ := spr l hl
      apply not_mem_roots a b pr (hb l pr hnd)
      intro i hdvd
      obtain ⟨hp, hge⟩ := hval i
      have pos : 0 ≤ a i + b i * y := le_trans (by positivity) hge
      have e : ((a i + b i * y).natAbs : ℤ) = a i + b i * y := Int.natAbs_of_nonneg pos
      rw [← e] at hdvd hge
      have hd : l ∣ (a i + b i * y).natAbs := by exact_mod_cast hdvd
      have := (Nat.prime_dvd_prime_iff_eq pr hp).mp hd
      have : (Z:ℤ) ≤ l := by rw [this]; exact hge
      omega)
  -- the denominator with four classes is the g4 sum
  have Jeq : ∑ T ∈ (SP Z D).powerset.filter (fun T => ∏ p ∈ T, p ≤ Qs),
      ∏ p ∈ T, ((roots a b p).card : ℝ) / ((p:ℝ) - (roots a b p).card) =
      ∑ T ∈ (SP Z D).powerset.filter (fun T => ∏ p ∈ T, p ≤ Qs), ∏ p ∈ T, LS.g4 p := by
    refine sum_congr rfl fun T hT => prod_congr rfl fun p hp => ?_
    have hpS := mem_powerset.mp (mem_filter.mp hT).1 hp
    obtain ⟨pr, _, _, hnd⟩ := spr p hpS
    rw [roots_card a b pr (hb p pr hnd) (hdet p pr hnd)]
    unfold LS.g4; push_cast; ring
  rw [Jeq] at key
  have jl := LS.J_lower (SP Z D) Qs (by omega) (fun p hp => by have := (spr p hp).2.1; omega)
  have fl := F_lower Z D hZ hD
  set r := (∑ l ∈ SP Z D, 4 * log l / l) / log Qs
  have c0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  have Fl0 : 0 ≤ (exp (-1) * log Z * (8/35))^4 / Gf D ^ 2 := by
    have := Gf_one_le D; positivity
  by_cases hr : 0 ≤ 1 - r
  · have : (exp (-1) * log Z * (8/35))^4 / Gf D ^ 2 * (1 - r) ≤
        ∑ T ∈ (SP Z D).powerset.filter (fun T => ∏ p ∈ T, p ≤ Qs), ∏ p ∈ T, LS.g4 p :=
      le_trans (mul_le_mul_of_nonneg_right fl hr) jl
    exact le_trans (mul_le_mul_of_nonneg_left this c0) key
  · push_neg at hr
    have : (S.card : ℝ) * ((exp (-1) * log Z * (8/35))^4 / Gf D ^ 2 * (1 - r)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos c0 (mul_nonpos_of_nonneg_of_nonpos Fl0 hr.le)
    exact this.trans (by positivity)

theorem sieve4 (ls : LS.ArithLargeSieve) (a b : Fin 4 → ℤ) (M Z Qs D : ℕ) (hZ : 11 ≤ Z)
    (hZQ : Z ≤ Qs) (hD : D ≠ 0)
    (hb : ∀ l, l.Prime → ¬ l ∣ D → ∀ i, ¬ (l:ℤ) ∣ b i)
    (hdet : ∀ l, l.Prime → ¬ l ∣ D → ∀ i j, i ≠ j → ¬ (l:ℤ) ∣ (a i * b j - a j * b i))
    (S : Finset ℕ)
    (hS : ∀ y ∈ S, y < M ∧ ∀ i, (a i + b i * y).natAbs.Prime ∧ (Z:ℤ) ≤ a i + b i * y) :
    (S.card : ℝ) * ((exp (-1) * log Z * (8/35))^4 / Gf D ^ 2 *
      (1 - (∑ l ∈ SP Z D, 4 * log l / l) / log Qs)) ≤ M + Qs^2 := by
  simpa only [one_mul] using sieve4_with one_pos (LS.with_one ls)
    a b M Z Qs D hZ hZQ hD hb hdet S hS

end Young.Review.S4
