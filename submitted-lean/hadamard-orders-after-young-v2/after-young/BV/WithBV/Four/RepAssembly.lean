/- Source: claude-review-four, Young/Review/RepAssembly.lean. -/
import WithBV.Four.RepCount

/-!
# (replace) from Lemma 5.1 and the two integrals of (holder)

four-density.tex Section 3. The diagonal `k = 0` forces `L = L'`, `h = 0`
and is bounded trivially. Off the diagonal, the pair count from Young's
Lemma 5.1 and Young's inequality with exponents `4/3, 4` reduce (replace)
to the two estimates of (holder).
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- `g 1_{g | 2h} G(L L' k)` with `k = L - L' + 2h != 0`, `g = (L, L')`. -/
noncomputable def wA (L L' : ℕ) (h : ℤ) : ℝ :=
  if (L:ℤ) - L' + 2 * h ≠ 0 ∧ ((Nat.gcd L L' : ℕ) : ℤ) ∣ 2 * h then
    (Nat.gcd L L' : ℝ) * Gf ((L:ℤ) * L' * ((L:ℤ) - L' + 2 * h)).natAbs else 0

/-- First estimate of (holder): `int (g 1_{g|2h} G(LL'k))^{4/3} dmu << 1`,
with `mu = Y^{-3} sum lambda(L-1) lambda(L'-1)` (here over `|h| <= Y`). -/
def HolderGcd : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∑ L ∈ Ls8 (Yof X), ∑ L' ∈ Ls8 (Yof X), ∑ h ∈ Hs (Yof X),
      lam (L-1) * lam (L'-1) * wA L L' h ^ (4/3:ℝ) ≤ C * Yof X ^ 3

/-- Second estimate of (holder): `int |C_z|^4 dmu << 1/z`, `z = (log X)^12`.
`Cc` is `Y C_z` in the draft's notation. -/
def FourthMoment : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∑ L ∈ Ls8 (Yof X), ∑ L' ∈ Ls8 (Yof X), ∑ h ∈ Hs (Yof X),
      lam (L-1) * lam (L'-1) * Cc (log X ^ 12) (Yof X) L L' h ^ 4 ≤
        C * Yof X ^ 7 / log X ^ 12

/-- `prod_{l <= N} (1 - 1/l)^{-1} <= N`. -/
theorem prod_inv_le (N : ℕ) (hN : 1 ≤ N) :
    ∏ l ∈ (range (N+1)).filter Nat.Prime, (1 - 1/(l:ℝ))⁻¹ ≤ N := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [show (range (1+1)).filter Nat.Prime = ∅ by
      ext x; simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and]
      intro hx; interval_cases x <;> norm_num]
    simp
  | succ N hN ih =>
    rw [range_add_one, filter_insert]
    split_ifs with hp
    · rw [prod_insert (by simp)]
      have N0 : (0:ℝ) < N := by exact_mod_cast hN
      have e : (1 - 1/((N+1:ℕ):ℝ))⁻¹ = ((N:ℝ)+1)/N := by
        have : (1 - 1/((N:ℝ)+1)) = N/(N+1) := by field_simp; ring
        push_cast; rw [this, inv_div]
      rw [e]
      calc ((N:ℝ)+1)/N * ∏ l ∈ (range (N+1)).filter Nat.Prime, (1 - 1/(l:ℝ))⁻¹
          ≤ ((N:ℝ)+1)/N * N := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by push_cast; field_simp
    · calc _ ≤ (N:ℝ) := ih
        _ ≤ _ := by push_cast; linarith

theorem factor_nonneg {l : ℕ} (hl : l.Prime) : 0 ≤ (1 - 1/(l:ℝ))⁻¹ := by
  have : (2:ℝ) ≤ l := by exact_mod_cast hl.two_le
  have : 1/(l:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact inv_nonneg.mpr (by linarith)

theorem Cz_nonneg (z : ℝ) (m : ℕ) : 0 ≤ Cz z m := by
  unfold Cz
  exact prod_nonneg fun l hl => by
    split_ifs
    · exact le_refl 0
    · exact factor_nonneg (mem_filter.mp hl).2

theorem Cz_le {z : ℝ} (hz : 1 ≤ z) (m : ℕ) : Cz z m ≤ z := by
  unfold Cz
  calc _ ≤ ∏ l ∈ (range (⌊z⌋₊+1)).filter Nat.Prime, (1 - 1/(l:ℝ))⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro l hl; split_ifs
          · exact le_refl 0
          · exact factor_nonneg (mem_filter.mp hl).2
        · intro l hl; split_ifs
          · exact factor_nonneg (mem_filter.mp hl).2
          · exact le_refl _
    _ ≤ ⌊z⌋₊ := prod_inv_le _ (Nat.le_floor (by simpa using hz))
    _ ≤ z := Nat.floor_le (by linarith)

theorem rng8 {Y : ℝ} {L : ℕ} (h : L ∈ Ls8 Y) : 7*Y ≤ L ∧ (L:ℝ) ≤ 7.01*Y :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).2.1, (mem_filter.mp (mem_filter.mp h).1).2.2.1⟩
theorem rngv4 {Y : ℝ} {v : ℕ} (h : v ∈ Vs4 Y) : 5*Y ≤ v ∧ (v:ℝ) ≤ 5.2*Y :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).2.1, (mem_filter.mp (mem_filter.mp h).1).2.2.1⟩

theorem Dd_abs_le {X Y z : ℝ} (hY : 1 ≤ Y) (hX : 16 * Y ≤ X) (hz : 1 ≤ z)
    {L v : ℕ} (hL : L ∈ Ls8 Y) (hv : v ∈ Vs4 Y) : |Dd z L v| ≤ log X ^ 2 + z ^ 2 := by
  have X1 : 1 ≤ X := by linarith
  have lX : 0 ≤ log X := log_nonneg X1
  have a1 : lam (2*v-1) ≤ log X := lam_le X1 (by
    have : ((2*v-1 : ℕ):ℝ) ≤ ((2*v : ℕ):ℝ) := by exact_mod_cast (by omega : 2*v-1 ≤ 2*v)
    push_cast at this; linarith [(rngv4 hv).2])
  have a2 : lam (2*L-2*v-1) ≤ log X := lam_le X1 (by
    have : ((2*L-2*v-1 : ℕ):ℝ) ≤ ((2*L : ℕ):ℝ) := by
      exact_mod_cast (by omega : 2*L-2*v-1 ≤ 2*L)
    push_cast at this; linarith [(rng8 hL).2])
  have c1 := Cz_le hz (2*v-1)
  have c2 := Cz_le hz (2*L-2*v-1)
  have n1 := lam_nonneg (2*v-1)
  have n2 := lam_nonneg (2*L-2*v-1)
  have m1 := Cz_nonneg z (2*v-1)
  have m2 := Cz_nonneg z (2*L-2*v-1)
  unfold Dd
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul c1 c2 m2 (by linarith), mul_nonneg n1 n2]
  · nlinarith [mul_le_mul a1 a2 n2 lX, mul_nonneg m1 m2]

theorem card_Vs4 {Y : ℝ} (hY : 0 ≤ Y) : ((Vs4 Y).card : ℝ) ≤ 6 * Y + 1 := by
  have : (Vs4 Y).card ≤ ⌊6*Y⌋₊ + 1 :=
    (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_range _).le)
  calc ((Vs4 Y).card : ℝ) ≤ ((⌊6*Y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ 6*Y)]

theorem card_Ls8 {Y : ℝ} (hY : 0 ≤ Y) : ((Ls8 Y).card : ℝ) ≤ 8 * Y + 1 := by
  have : (Ls8 Y).card ≤ ⌊8*Y⌋₊ + 1 :=
    (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_range _).le)
  calc ((Ls8 Y).card : ℝ) ≤ ((⌊8*Y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ 8*Y)]

theorem card_Q8 {Q : ℝ} (hQ : 0 ≤ Q) : ((Q8 Q).card : ℝ) ≤ Q + 1 := by
  have : (Q8 Q).card ≤ ⌊Q⌋₊ + 1 :=
    (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_range _).le)
  calc ((Q8 Q).card : ℝ) ≤ ((⌊Q⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := by push_cast; linarith [Nat.floor_le hQ]

/-- `C(L, L, 0) = sum_v D_z(L, v)^2`. -/
theorem Cc_diag (z Y : ℝ) (L : ℕ) : Cc z Y L L 0 = ∑ v ∈ Vs4 Y, Dd z L v ^ 2 := by
  unfold Cc
  refine sum_congr rfl fun v hv => ?_
  rw [sum_eq_single v]
  · rw [if_pos (by ring), sq]
  · intro v' _ hne; rw [if_neg]; intro h; apply hne; omega
  · intro h; exact absurd hv h

theorem N2_nonneg (Q : ℝ) (L L' : ℕ) (k : ℤ) : 0 ≤ N2 Q L L' k := by
  unfold N2
  exact sum_nonneg fun q _ => sum_nonneg fun q' _ => by
    split_ifs
    · exact mul_nonneg (lam_nonneg _) (lam_nonneg _)
    · exact le_refl 0

theorem card_Pk_le {Q : ℝ} {L L' : ℕ} (hL' : 0 < L') (k : ℤ) :
    (Pk Q L L' k).card ≤ (Q8 Q).card := by
  refine card_le_card_of_injOn Prod.fst (fun qq hqq => ?_) (fun p1 h1 p2 h2 he => ?_)
  · exact (mem_product.mp (mem_filter.mp hqq).1).1
  · obtain ⟨-, k1, -, -⟩ := mem_filter.mp h1
    obtain ⟨-, k2, -, -⟩ := mem_filter.mp h2
    have e1 : (p1.1:ℤ) = p2.1 := by exact_mod_cast he
    have : (p1.2:ℤ) * L' = p2.2 * L' := by rw [e1] at k1; linarith
    have := mul_right_cancel₀ (by exact_mod_cast hL'.ne' : (L':ℤ) ≠ 0) this
    exact Prod.ext he (by exact_mod_cast this)

/-- On the diagonal `k = 0` the primes force `L = L'`. -/
theorem N2_zero_off {Y Q : ℝ} (hQ : 80 * Y < Q) {L L' : ℕ} (hL : L ∈ Ls8 Y) (hL' : L' ∈ Ls8 Y)
    (hne : L' ≠ L) : N2 Q L L' 0 = 0 := by
  have Y0 : 0 < Y := by
    have := (rng8 hL).1; have : (0:ℝ) < L := by
      have : (L % 8 = 2) := (mem_filter.mp hL).2
      have : 0 < L := by omega
      exact_mod_cast this
    nlinarith [(rng8 hL).2]
  have Q1 : 1 ≤ Q := by
    have : (2:ℝ) ≤ L := by
      have : (L % 8 = 2) := (mem_filter.mp hL).2
      have : 2 ≤ L := by omega
      exact_mod_cast this
    nlinarith [(rng8 hL).2]
  have emp : Pk Q L L' 0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro qq hqq
    obtain ⟨hm, hk, hp1, hp2⟩ := mem_filter.mp hqq
    have r1 := Q8_range (mem_product.mp hm).1
    have big : L' < qq.1 := by
      have : (L':ℝ) < qq.1 := by linarith [(rng8 hL').2]
      exact_mod_cast this
    have L'0 : 0 < L' := by have := (mem_filter.mp hL').2; omega
    have eq : qq.1 * L = qq.2 * L' := by
      have : (qq.1:ℤ) * L = qq.2 * L' := by linarith
      exact_mod_cast this
    have dv : qq.1 ∣ qq.2 * L' := ⟨L, eq.symm⟩
    rcases (Nat.Prime.dvd_mul hp1).mp dv with d | d
    · have := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp d
      rw [← this] at eq
      exact hne (Nat.eq_of_mul_eq_mul_left hp1.pos eq).symm
    · exact absurd (Nat.le_of_dvd L'0 d) (by omega)
  have := N2_le_card Q1 L L' 0
  rw [emp, card_empty] at this
  simp at this
  exact le_antisymm this (N2_nonneg _ _ _ _)

/-- Young's inequality with exponents `4/3` and `4`, scaled by `t`. -/
theorem young43 {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    a * b ≤ 3/4 * t * a ^ (4/3:ℝ) + 1/4 * b ^ 4 / t ^ 3 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3/4) (w₂ := 1/4)
    (p₁ := t * a ^ (4/3:ℝ)) (p₂ := b ^ 4 / t ^ 3) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by norm_num)
  have e1 : (t * a ^ (4/3:ℝ)) ^ (3/4:ℝ) = t ^ (3/4:ℝ) * a := by
    rw [mul_rpow ht.le (by positivity), ← rpow_mul ha]; norm_num
  have e2 : (b ^ 4 / t ^ 3) ^ (1/4:ℝ) = b / t ^ (3/4:ℝ) := by
    rw [div_rpow (by positivity) (by positivity)]
    congr 1
    · rw [show (b ^ 4 : ℝ) = b ^ (4:ℝ) by norm_cast, ← rpow_mul hb]; norm_num
    · rw [show (t ^ 3 : ℝ) = t ^ (3:ℝ) by norm_cast, ← rpow_mul ht.le]; norm_num
  rw [e1, e2] at h
  have tp : 0 < t ^ (3/4:ℝ) := rpow_pos_of_pos ht _
  have : t ^ (3/4:ℝ) * a * (b / t ^ (3/4:ℝ)) = a * b := by field_simp
  rw [this] at h
  calc a * b ≤ _ := h
    _ = _ := by ring

end Young.Review
