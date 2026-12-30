/- Source: claude-young-review, Review/Almost/Holder1Sum.lean. -/
import WithBV.Review.Almost.ReplaceOf

/-!
# The first Holder integral, organized by the common divisor

`sum_{L, L', h} b(L) b(L') J (g 1[g|h] G(LL'h))^(4/3)` is at most
`sum_g g^(4/3) (sum_c A_g(c)^2) B_g`, with `A_g(c)` the sum of
`b(L) G(L)^2` over `L = c mod 2 Delta`, `g | L`, and `B_g` the sum of
`G(h)^2` over `h` divisible by `g` and `Delta` (almost.tex Section 3).
-/

open Finset Real

namespace Review.Almost

open Review.Elementary

open Classical in
noncomputable def fG (g L : ℕ) : ℝ := if g ∣ L then bL L * G L ^ 2 else 0

open Classical in
noncomputable def Acl (X g c : ℕ) : ℝ := ∑ L ∈ (Lset X).filter (fun L => L % (2 * Δ X) = c), fG g L

open Classical in
noncomputable def Bh (X g : ℕ) : ℝ :=
  ∑ h ∈ Hsm X, if (g : ℤ) ∣ h ∧ ((Δ X : ℕ) : ℤ) ∣ h then G h.natAbs ^ 2 else 0

theorem fG_nonneg (g L : ℕ) : 0 ≤ fG g L := by
  unfold fG; split_ifs
  · exact mul_nonneg (lam_nonneg _) (sq_nonneg _)
  · rfl

theorem G_nonneg' (k : ℕ) : 0 ≤ G k := by linarith [one_le_G k]

open Classical in
/-- One term is bounded by the sum over `g` of the relaxed terms. -/
theorem term_le (X L L' : ℕ) (h : ℤ) (hL : L ∈ Lset X) (hL' : L' ∈ Lset X) (hh : h ∈ Hsm X) :
    bL L * bL L' * Jw X L L' h * Acap L L' h ^ (4 / 3 : ℝ) ≤
      ∑ g ∈ Icc 1 (2 * X + 1), (g : ℝ) ^ (4 / 3 : ℝ) *
        ((if L % (2 * Δ X) = L' % (2 * Δ X) then 1 else 0) * fG g L * fG g L' *
          (if (g : ℤ) ∣ h ∧ ((Δ X : ℕ) : ℤ) ∣ h then G h.natAbs ^ 2 else 0)) := by
  set g0 := Nat.gcd L L'
  have Lpos := Lset_pos hL
  have L'pos := Lset_pos hL'
  have g0pos : 0 < g0 := Nat.gcd_pos_of_pos_left _ Lpos
  have hne : h ≠ 0 := (mem_filter.mp hh).2.1
  have nonneg : ∀ g ∈ Icc 1 (2 * X + 1), 0 ≤ (g : ℝ) ^ (4 / 3 : ℝ) *
      ((if L % (2 * Δ X) = L' % (2 * Δ X) then 1 else 0) * fG g L * fG g L' *
        (if (g : ℤ) ∣ h ∧ ((Δ X : ℕ) : ℤ) ∣ h then G h.natAbs ^ 2 else 0)) := by
    intro g _
    have a : (0 : ℝ) ≤ if L % (2 * Δ X) = L' % (2 * Δ X) then 1 else 0 := by split_ifs <;> norm_num
    have b : (0 : ℝ) ≤ if (g : ℤ) ∣ h ∧ ((Δ X : ℕ) : ℤ) ∣ h then G h.natAbs ^ 2 else 0 := by
      split_ifs <;> positivity
    have := fG_nonneg g L
    have := fG_nonneg g L'
    positivity
  have g0mem : g0 ∈ Icc 1 (2 * X + 1) := by
    refine mem_Icc.mpr ⟨g0pos, ?_⟩
    have := Nat.gcd_le_left L' Lpos
    have := mem_range.mp (mem_filter.mp hL).1
    omega
  refine le_trans ?_ (single_le_sum nonneg g0mem)
  have Aval : Acap L L' h = if ((g0 : ℕ) : ℤ) ∣ h then (g0 : ℝ) * G (L * L' * h.natAbs) else 0 := by
    unfold Acap; split_ifs <;> simp [g0]
  have Jval : Jw X L L' h = if (L : ℤ) ≡ L' [ZMOD (2 * Δ X : ℕ)] ∧ ((Δ X : ℕ) : ℤ) ∣ h then 1 else 0 :=
    rfl
  by_cases dg : ((g0 : ℕ) : ℤ) ∣ h
  swap
  · rw [Aval, if_neg dg, zero_rpow (by norm_num), mul_zero]
    exact nonneg g0 g0mem
  by_cases dJ : (L : ℤ) ≡ L' [ZMOD (2 * Δ X : ℕ)] ∧ ((Δ X : ℕ) : ℤ) ∣ h
  swap
  · rw [Jval, if_neg dJ, mul_zero, zero_mul]
    exact nonneg g0 g0mem
  obtain ⟨cong, dΔ⟩ := dJ
  have cong' : L % (2 * Δ X) = L' % (2 * Δ X) := Int.natCast_modEq_iff.mp cong
  have dL : g0 ∣ L := Nat.gcd_dvd_left L L'
  have dL' : g0 ∣ L' := Nat.gcd_dvd_right L L'
  have hG := one_le_G (L * L' * h.natAbs)
  have hne' : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
  have sub : G (L * L' * h.natAbs) ≤ G L * G L' * G h.natAbs := by
    calc G (L * L' * h.natAbs) ≤ G (L * L') * G h.natAbs := G_mul_le (by positivity) hne'
      _ ≤ G L * G L' * G h.natAbs := by
          gcongr
          · exact G_nonneg' _
          · exact G_mul_le Lpos.ne' L'pos.ne'
  have pow : G (L * L' * h.natAbs) ^ (4 / 3 : ℝ) ≤ (G L * G L' * G h.natAbs) ^ 2 := by
    calc G (L * L' * h.natAbs) ^ (4 / 3 : ℝ) ≤ G (L * L' * h.natAbs) ^ (2 : ℝ) :=
          rpow_le_rpow_of_exponent_le hG (by norm_num)
      _ = G (L * L' * h.natAbs) ^ 2 := by norm_cast
      _ ≤ _ := pow_le_pow_left₀ (by linarith) sub 2
  rw [Aval, if_pos dg, Jval, if_pos ⟨cong, dΔ⟩, mul_rpow (by positivity) (by linarith)]
  have b0 : 0 ≤ bL L * bL L' := mul_nonneg (lam_nonneg _) (lam_nonneg _)
  have gp : 0 ≤ (g0 : ℝ) ^ (4 / 3 : ℝ) := by positivity
  rw [if_pos cong', if_pos ⟨dg, dΔ⟩]
  unfold fG
  rw [if_pos dL, if_pos dL']
  calc bL L * bL L' * 1 * ((g0 : ℝ) ^ (4 / 3 : ℝ) * G (L * L' * h.natAbs) ^ (4 / 3 : ℝ))
      ≤ bL L * bL L' * 1 * ((g0 : ℝ) ^ (4 / 3 : ℝ) * (G L * G L' * G h.natAbs) ^ 2) := by
        gcongr
    _ = _ := by ring

open Classical in
theorem class_sum (S : Finset ℕ) (n : ℕ) (hn : 0 < n) (F : ℕ → ℝ) :
    ∑ L ∈ S, ∑ L' ∈ S, (if L % n = L' % n then 1 else 0) * F L * F L' =
      ∑ c ∈ range n, (∑ L ∈ S.filter (fun L => L % n = c), F L) ^ 2 := by
  symm
  simp only [sq, sum_filter, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun L _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun L' _ => ?_
  rw [sum_eq_single (L % n)]
  · by_cases e : L % n = L' % n
    · simp [e]; ring
    · simp [e, Ne.symm e]
  · intro c _ hc
    simp [Ne.symm hc]
  · intro h; exact absurd (mem_range.mpr (Nat.mod_lt L hn)) h

open Classical in
/-- The first Holder sum is at most `sum_g g^(4/3) (sum_c A_g(c)^2) B_g`. -/
theorem holder1_reorg (X : ℕ) :
    ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      bL L * bL L' * Jw X L L' h * Acap L L' h ^ (4 / 3 : ℝ) ≤
    ∑ g ∈ Icc 1 (2 * X + 1), (g : ℝ) ^ (4 / 3 : ℝ) *
      (∑ c ∈ range (2 * Δ X), Acl X g c ^ 2) * Bh X g := by
  set T : ℕ → ℕ → ℕ → ℤ → ℝ := fun g L L' h => (g : ℝ) ^ (4 / 3 : ℝ) *
    ((if L % (2 * Δ X) = L' % (2 * Δ X) then 1 else 0) * fG g L * fG g L' *
      (if (g : ℤ) ∣ h ∧ ((Δ X : ℕ) : ℤ) ∣ h then G h.natAbs ^ 2 else 0))
  have step1 : ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      bL L * bL L' * Jw X L L' h * Acap L L' h ^ (4 / 3 : ℝ) ≤
      ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, ∑ g ∈ Icc 1 (2 * X + 1), T g L L' h :=
    sum_le_sum fun L hL => sum_le_sum fun L' hL' => sum_le_sum fun h hh =>
      term_le X L L' h hL hL' hh
  refine step1.trans (le_of_eq ?_)
  have swap : ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, ∑ g ∈ Icc 1 (2 * X + 1), T g L L' h =
      ∑ g ∈ Icc 1 (2 * X + 1), ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, T g L L' h := by
    calc _ = ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ g ∈ Icc 1 (2 * X + 1), ∑ h ∈ Hsm X, T g L L' h :=
          sum_congr rfl fun L _ => sum_congr rfl fun L' _ => sum_comm
      _ = ∑ L ∈ Lset X, ∑ g ∈ Icc 1 (2 * X + 1), ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, T g L L' h :=
          sum_congr rfl fun L _ => sum_comm
      _ = _ := sum_comm
  rw [swap]
  refine sum_congr rfl fun g _ => ?_
  have hn : 0 < 2 * Δ X := by have := Δ_pos X; omega
  unfold Acl
  rw [← class_sum (Lset X) (2 * Δ X) hn (fG g)]
  set a : ℕ → ℕ → ℝ := fun L L' => (if L % (2 * Δ X) = L' % (2 * Δ X) then 1 else 0) *
    fG g L * fG g L'
  calc ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, T g L L' h
      = ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ((g : ℝ) ^ (4 / 3 : ℝ) * a L L') * Bh X g := by
        refine sum_congr rfl fun L _ => sum_congr rfl fun L' _ => ?_
        rw [Bh, mul_sum]
        exact sum_congr rfl fun h _ => by simp only [T, a]; ring
    _ = ((g : ℝ) ^ (4 / 3 : ℝ) * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, a L L') * Bh X g := by
        simp only [← sum_mul, ← mul_sum]

end Review.Almost
