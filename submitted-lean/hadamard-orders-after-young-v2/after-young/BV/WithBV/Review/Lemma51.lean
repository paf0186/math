/- Source: claude-review-base, Young/WS/Lemma51.lean. -/
import Young.WS.Count
import WithBV.Review.Published
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Young 2612.08633, Lemma 5.1, as stated by claude-young-review in
`Review.Published.YoungLemma51Two` and `YoungLemma51One`, from the
library's `affine_pair` / `affine_single` (`elementary_sieve`). -/

open Finset Real

namespace Young.Sieve

lemma G_review (k : ℕ) : Review.Elementary.G k = G k := rfl

/-- The sieve level `n = ⌊M^(1/100)⌋` for `M ≥ 2^700`. -/
lemma level {M : ℕ} (hM : 2^700 ≤ M) :
    let n := ⌊(M:ℝ)^(1/100:ℝ)⌋₊
    5 ≤ n ∧ n^32 ≤ M ∧ (n:ℝ) ≤ (M:ℝ)^(1/100:ℝ) ∧ Real.log M / 200 ≤ Real.log n := by
  intro n
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast (Nat.one_le_two_pow).trans hM
  have M0 : (0:ℝ) ≤ M := by linarith
  set y := (M:ℝ)^(1/100:ℝ) with hy
  have y7 : (2:ℝ)^7 ≤ y := by
    have : ((2:ℝ)^(700:ℕ))^(1/100:ℝ) ≤ y :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((700:ℕ):ℝ) * (1/100) = ((7:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at this
  have ny : (n:ℝ) ≤ y := Nat.floor_le (by positivity)
  have yn : y < n + 1 := Nat.lt_floor_add_one y
  have n5 : 5 ≤ n := by
    have : (5:ℝ) < n := by nlinarith
    exact_mod_cast this.le
  refine ⟨n5, ?_, ny, ?_⟩
  · have h32 : (n:ℝ)^32 ≤ y^32 := pow_le_pow_left₀ (by positivity) ny 32
    have e : y^32 = (M:ℝ)^(32/100:ℝ) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul M0]; norm_num
    have le1 : (M:ℝ)^(32/100:ℝ) ≤ M := by
      calc (M:ℝ)^(32/100:ℝ) ≤ (M:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le M1 (by norm_num)
        _ = M := Real.rpow_one _
    exact_mod_cast h32.trans (e ▸ le1)
  · have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have half : y / 2 ≤ n := by linarith
    have ly : Real.log y = Real.log M / 100 := by
      rw [hy, Real.log_rpow (by linarith)]; ring
    have lM : 700 * Real.log 2 ≤ Real.log M := by
      have := Real.log_le_log (by positivity) (show ((2:ℝ)^(700:ℕ)) ≤ M by exact_mod_cast hM)
      rwa [Real.log_pow] at this
    have l2 := Real.log_two_gt_d9
    have := Real.log_le_log (by positivity) half
    rw [Real.log_div (by positivity) (by norm_num), ly] at this
    nlinarith

/-- Small `M`: the trivial count. -/
lemma small_M {M : ℕ} (h2 : 2 ≤ M) (hM : M < 2^700) {c : ℝ} (hc : 1 ≤ c) {j : ℕ} (hj : j ≤ 2) :
    (M:ℝ) ≤ 500000 * ((M:ℝ) / Real.log M ^ j) * c := by
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast h2
  have lpos : 0 < Real.log M := Real.log_pos (by linarith)
  have lle : Real.log M ≤ 700 * Real.log 2 := by
    have h' : ((M:ℕ):ℝ) ≤ ((2^700 : ℕ):ℝ) := Nat.cast_le.mpr hM.le
    rw [Nat.cast_pow, Nat.cast_ofNat] at h'
    have := Real.log_le_log (by linarith) h'
    rwa [Real.log_pow] at this
  clear hM
  have l2 := Real.log_two_lt_d9
  have lj : Real.log M ^ j ≤ 500000 := by
    have l486 : Real.log M ≤ 486 := by nlinarith
    calc Real.log M ^ j ≤ (max 1 (Real.log M)) ^ j := pow_le_pow_left₀ lpos.le (le_max_right _ _) j
      _ ≤ (max 1 (Real.log M)) ^ 2 := pow_le_pow_right₀ (le_max_left _ _) hj
      _ ≤ 486 ^ 2 := pow_le_pow_left₀ (by positivity) (max_le (by norm_num) l486) 2
      _ ≤ 500000 := by norm_num
  have lj0 : 0 < Real.log M ^ j := pow_pos lpos j
  rw [show 500000 * ((M:ℝ) / Real.log M ^ j) * c = (500000 * M * c) / Real.log M ^ j by ring,
    le_div_iff₀ lj0]
  calc (M:ℝ) * Real.log M ^ j ≤ M * 500000 := by gcongr
    _ ≤ 500000 * M * c := by nlinarith

lemma final_arith {c L Ln M Gk : ℝ} (c0 : 0 ≤ c) (hL : L / 200 ≤ Ln) (hL0 : 0 ≤ L)
    (h2 : c * (Ln / 3) ^ 2 ≤ 4 * M * Gk) : c * L ^ 2 ≤ 1440000 * M * Gk := by
  have h1 : (L / 200) ^ 2 ≤ Ln ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  calc c * L ^ 2 = 40000 * (c * (L / 200) ^ 2) := by ring
    _ ≤ 40000 * (c * Ln ^ 2) := by gcongr
    _ = 360000 * (c * (Ln / 3) ^ 2) := by ring
    _ ≤ 360000 * (4 * M * Gk) := by gcongr
    _ = 1440000 * M * Gk := by ring

lemma final_arith1 {c L Ln M Gk : ℝ} (c0 : 0 ≤ c) (hL : L / 200 ≤ Ln) (hL0 : 0 ≤ L)
    (h2 : c * (Ln / 3) ^ 1 ≤ 4 * M * Gk) : c * L ^ 1 ≤ 2400 * M * Gk := by
  calc c * L ^ 1 = 200 * (c * (L / 200)) := by ring
    _ ≤ 200 * (c * Ln) := by gcongr
    _ = 600 * (c * (Ln / 3) ^ 1) := by ring
    _ ≤ 600 * (4 * M * Gk) := by gcongr
    _ = 2400 * M * Gk := by ring

/-- Lemma 5.1 with `j = 2`. -/
theorem youngLemma51Two : Review.Published.YoungLemma51Two := by
  refine ⟨1440000, by norm_num, ?_⟩
  intro a1 b1 a2 b2 s M ha1 ha2 hD hM
  set T := (Ico s (s + M)).filter fun x =>
      (a1 * x + b1).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a1 * x + b1 ∧
      (a2 * x + b2).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a2 * x + b2 with hT
  set K := (a1 * a2 * (a1 * b2 - a2 * b1)).natAbs with hK
  have Kpos : 0 < K := Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero ha1.ne' ha2.ne') hD)
  rw [G_review]
  have G1 : 1 ≤ G K := one_le_G K
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have lpos : 0 < Real.log M := Real.log_pos (by linarith)
  have cardT : T.card ≤ M := (card_filter_le _ _).trans (by simp)
  by_cases hsm : M < 2^700
  · have := small_M hM hsm G1 (j := 2) le_rfl
    calc (T.card : ℝ) ≤ M := by exact_mod_cast cardT
      _ ≤ 500000 * ((M:ℝ) / Real.log M ^ 2) * G K := this
      _ ≤ _ := by gcongr; norm_num
  push Not at hsm
  obtain ⟨n5, room, nle, hlog⟩ := level hsm
  set n := ⌊(M:ℝ)^(1/100:ℝ)⌋₊ with hn
  clear hsm
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero]; have := G_nonneg K; positivity
  set x0 := T.min' hne
  have x0T := T.min'_mem hne
  have x0le : ∀ x ∈ T, x0 ≤ x := fun x hx => T.min'_le x hx
  have memT : ∀ x ∈ T, s ≤ x ∧ x < s + M ∧
      (a1 * x + b1).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a1 * x + b1 ∧
      (a2 * x + b2).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a2 * x + b2 := by
    intro x hx
    obtain ⟨hI, hP⟩ := mem_filter.mp hx
    exact ⟨(mem_Ico.mp hI).1, (mem_Ico.mp hI).2, hP⟩
  have y0 : (0:ℝ) ≤ (M:ℝ)^(1/100:ℝ) := by positivity
  have pos1 : 0 < a1 * x0 + b1 := by
    have h := (memT x0 x0T).2.2.2.1
    have : (0:ℝ) < ((a1 * x0 + b1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have pos2 : 0 < a2 * x0 + b2 := by
    have h := (memT x0 x0T).2.2.2.2.2
    have : (0:ℝ) < ((a2 * x0 + b2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let U := T.image fun x => (x - x0).toNat
  have inj : Set.InjOn (fun x => (x - x0).toNat) T := by
    intro x hx y hy e
    have := x0le x hx; have := x0le y hy
    simp only at e; omega
  have card : U.card = T.card := card_image_of_injOn inj
  have sub : U ⊆ range M := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    have := memT x hx; have := memT x0 x0T
    exact mem_range.mpr (by omega)
  set a := (a1 * x0 + b1).toNat
  set A := a1.toNat
  set b := (a2 * x0 + b2).toNat
  set B := a2.toNat
  have val : ∀ x ∈ T, ((a + A * (x - x0).toNat : ℕ) : ℤ) = a1 * x + b1 ∧
      ((b + B * (x - x0).toNat : ℕ) : ℤ) = a2 * x + b2 := by
    intro x hx
    have := x0le x hx
    constructor
    · push_cast [a, A, Int.toNat_of_nonneg pos1.le, Int.toNat_of_nonneg ha1.le,
        Int.toNat_of_nonneg (show 0 ≤ x - x0 by omega)]; ring
    · push_cast [b, B, Int.toNat_of_nonneg pos2.le, Int.toNat_of_nonneg ha2.le,
        Int.toNat_of_nonneg (show 0 ≤ x - x0 by omega)]; ring
  have good : ∀ t ∈ U, (a + A * t).Prime ∧ n < a + A * t ∧ (b + B * t).Prime ∧ n < b + B * t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨-, -, p1, l1, p2, l2⟩ := memT x hx
    obtain ⟨v1, v2⟩ := val x hx
    have e1 : (a1 * x + b1).natAbs = a + A * (x - x0).toNat := by rw [← v1]; exact Int.natAbs_natCast _
    have e2 : (a2 * x + b2).natAbs = b + B * (x - x0).toNat := by rw [← v2]; exact Int.natAbs_natCast _
    refine ⟨e1 ▸ p1, ?_, e2 ▸ p2, ?_⟩
    · have : (n:ℝ) < ((a + A * (x - x0).toNat : ℕ) : ℝ) := by
        have h : (((a + A * (x - x0).toNat : ℕ) : ℤ) : ℝ) = ((a1 * x + b1 : ℤ) : ℝ) := by rw [v1]
        push_cast at h ⊢; linarith
      exact_mod_cast this
    · have : (n:ℝ) < ((b + B * (x - x0).toNat : ℕ) : ℝ) := by
        have h : (((b + B * (x - x0).toNat : ℕ) : ℤ) : ℝ) = ((a2 * x + b2 : ℤ) : ℝ) := by rw [v2]
        push_cast at h ⊢; linarith
      exact_mod_cast this
  have regular : ∀ p ∈ sievePrimes n, ¬p ∣ K →
      ¬p ∣ A ∧ ¬p ∣ B ∧ ¬ (A * b ≡ B * a [MOD p]) := by
    intro p _ nd
    have KA : K = A * B * (a1 * b2 - a2 * b1).natAbs := by
      have hA : a1.natAbs = A := by
        have h1 := Int.natAbs_of_nonneg ha1.le; have h2 := Int.toNat_of_nonneg ha1.le; omega
      have hB : a2.natAbs = B := by
        have h1 := Int.natAbs_of_nonneg ha2.le; have h2 := Int.toNat_of_nonneg ha2.le; omega
      rw [hK, Int.natAbs_mul, Int.natAbs_mul, hA, hB]
    refine ⟨fun h => nd (KA ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _),
      fun h => nd (KA ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _), fun hm => nd ?_⟩
    have hz := Nat.modEq_iff_dvd.mp hm
    have e : ((B * a : ℕ) : ℤ) - ((A * b : ℕ) : ℤ) = -(a1 * b2 - a2 * b1) := by
      push_cast [a, A, b, B, Int.toNat_of_nonneg pos1.le, Int.toNat_of_nonneg ha1.le,
        Int.toNat_of_nonneg pos2.le, Int.toNat_of_nonneg ha2.le]; ring
    rw [e, dvd_neg] at hz
    have : p ∣ (a1 * b2 - a2 * b1).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hz; rwa [Int.natAbs_natCast] at this
    rw [KA]; exact Dvd.dvd.mul_left this _
  have bound := affine_pair n5 Kpos room regular U sub good
  rw [card] at bound
  have ln0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have GK0 := G_nonneg K
  have key : (T.card : ℝ) * Real.log M ^ 2 ≤ 1440000 * M * G K :=
    final_arith (Nat.cast_nonneg _) hlog lpos.le bound
  rw [show 1440000 * ((M:ℝ) / Real.log M ^ 2) * G K = (1440000 * M * G K) / Real.log M ^ 2 by ring,
    le_div_iff₀ (pow_pos lpos 2)]
  exact key

/-- Lemma 5.1 with `j = 1`. -/
theorem youngLemma51One : Review.Published.YoungLemma51One := by
  refine ⟨500000, by norm_num, ?_⟩
  intro a1 b1 s M ha1 hM
  set T := (Ico s (s + M)).filter fun x =>
      (a1 * x + b1).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a1 * x + b1 with hT
  set K := a1.natAbs with hK
  have Kpos : 0 < K := Int.natAbs_pos.mpr ha1.ne'
  rw [G_review]
  have G1 : 1 ≤ G K := one_le_G K
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have lpos : 0 < Real.log M := Real.log_pos (by linarith)
  have cardT : T.card ≤ M := (card_filter_le _ _).trans (by simp)
  by_cases hsm : M < 2^700
  · have := small_M hM hsm G1 (j := 1) (by norm_num)
    calc (T.card : ℝ) ≤ M := by exact_mod_cast cardT
      _ ≤ 500000 * ((M:ℝ) / Real.log M ^ 1) * G K := this
      _ = _ := by rw [pow_one]
  push Not at hsm
  obtain ⟨n5, room, nle, hlog⟩ := level hsm
  set n := ⌊(M:ℝ)^(1/100:ℝ)⌋₊ with hn
  clear hsm
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero]; have := G_nonneg K; positivity
  set x0 := T.min' hne
  have x0T := T.min'_mem hne
  have x0le : ∀ x ∈ T, x0 ≤ x := fun x hx => T.min'_le x hx
  have memT : ∀ x ∈ T, s ≤ x ∧ x < s + M ∧
      (a1 * x + b1).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a1 * x + b1 := by
    intro x hx
    obtain ⟨hI, hP⟩ := mem_filter.mp hx
    exact ⟨(mem_Ico.mp hI).1, (mem_Ico.mp hI).2, hP⟩
  have y0 : (0:ℝ) ≤ (M:ℝ)^(1/100:ℝ) := by positivity
  have pos1 : 0 < a1 * x0 + b1 := by
    have h := (memT x0 x0T).2.2.2
    have : (0:ℝ) < ((a1 * x0 + b1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let U := T.image fun x => (x - x0).toNat
  have inj : Set.InjOn (fun x => (x - x0).toNat) T := by
    intro x hx y hy e
    have := x0le x hx; have := x0le y hy
    simp only at e; omega
  have card : U.card = T.card := card_image_of_injOn inj
  have sub : U ⊆ range M := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    have := memT x hx; have := memT x0 x0T
    exact mem_range.mpr (by omega)
  set a := (a1 * x0 + b1).toNat
  set A := a1.toNat
  have val : ∀ x ∈ T, ((a + A * (x - x0).toNat : ℕ) : ℤ) = a1 * x + b1 := by
    intro x hx
    have := x0le x hx
    push_cast [a, A, Int.toNat_of_nonneg pos1.le, Int.toNat_of_nonneg ha1.le,
      Int.toNat_of_nonneg (show 0 ≤ x - x0 by omega)]; ring
  have good : ∀ t ∈ U, (a + A * t).Prime ∧ n < a + A * t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨-, -, p1, l1⟩ := memT x hx
    have v1 := val x hx
    have e1 : (a1 * x + b1).natAbs = a + A * (x - x0).toNat := by
      rw [← v1]; exact Int.natAbs_natCast _
    refine ⟨e1 ▸ p1, ?_⟩
    have : (n:ℝ) < ((a + A * (x - x0).toNat : ℕ) : ℝ) := by
      have h : (((a + A * (x - x0).toNat : ℕ) : ℤ) : ℝ) = ((a1 * x + b1 : ℤ) : ℝ) := by rw [v1]
      push_cast at h ⊢; linarith
    exact_mod_cast this
  have hA : K = A := by
    have h1 := Int.natAbs_of_nonneg ha1.le; have h2 := Int.toNat_of_nonneg ha1.le; omega
  have regular : ∀ p ∈ sievePrimes n, ¬p ∣ K → ¬p ∣ A := fun p _ nd h => nd (hA ▸ h)
  have bound := affine_single n5 Kpos room regular U sub good
  rw [card] at bound
  have key : (T.card : ℝ) * Real.log M ^ 1 ≤ 2400 * M * G K :=
    final_arith1 (Nat.cast_nonneg _) hlog lpos.le bound
  rw [pow_one] at key
  rw [show 500000 * ((M:ℝ) / Real.log M) * G K = (500000 * M * G K) / Real.log M by ring,
    le_div_iff₀ lpos]
  have GK0 := G_nonneg K
  have M0 : (0:ℝ) ≤ M := by linarith
  calc (T.card : ℝ) * Real.log M ≤ 2400 * M * G K := key
    _ ≤ 500000 * M * G K := by gcongr; norm_num

end Young.Sieve
