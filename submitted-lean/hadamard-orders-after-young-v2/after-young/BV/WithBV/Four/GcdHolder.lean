/- Source: claude-review-four, Young/Review/GcdHolder.lean. -/
import WithBV.Four.GcdParts
import WithBV.Four.HolderI1

/-!
# The first estimate of (holder) from Young's Lemma 5.2

`int (g 1_{g | 2h} G(LL'k))^{4/3} dmu << 1`: relax `g` to every `d`
dividing `L, L', 2h`. For `d <= Y^(1/5)` use Lemma 5.2 for the `L` and
`L'` sums, a count for `h` and the mean value of `G^6` for `k`; the sum
over `d` converges by `G(d)^E << d^(1/4)`. For larger `d` use
`G(n)^6 << n^(1/100)` and the count of multiples of `d`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- The `d`-th term of the relaxed sum, without the factor `d^(4/3)`. -/
noncomputable def Qd (Y : ℝ) (d : ℕ) : ℝ :=
  ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y, lam (L-1) * lam (L'-1) *
    (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0 then
      (Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3 else 0)

theorem Gz6_nonneg (x : ℤ) : 0 ≤ Gz x ^ 6 := pow_nonneg (le_trans zero_le_one (Gz_one_le x)) _

theorem double_filter (F : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f g : ℕ → ℝ) :
    ∑ L ∈ F, ∑ L' ∈ F, (if p L ∧ p L' then f L * g L' else 0) =
      (∑ L ∈ F.filter p, f L) * (∑ L' ∈ F.filter p, g L') := by
  rw [sum_filter, sum_filter, sum_mul]
  refine sum_congr rfl fun L _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun L' _ => ?_
  by_cases h1 : p L <;> by_cases h2 : p L' <;> simp [h1, h2]

theorem swap4 {β γ : Type*} (A : Finset ℕ) (B : Finset β) (C : Finset γ) (D : Finset ℕ)
    (f : ℕ → β → γ → ℕ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
      ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c d := by
  calc _ = ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, ∑ c ∈ C, f a b c d :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, ∑ c ∈ C, f a b c d := sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

/-- `S1 <= sum_d d^(4/3) Q_d`. -/
theorem S1_le (Y : ℝ) :
    ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y, lam (L-1) * lam (L'-1) * wA L L' h ^ (4/3:ℝ) ≤
      ∑ d ∈ Icc 1 ⌊8*Y⌋₊, (d:ℝ) ^ (4/3:ℝ) * Qd Y d := by
  unfold Qd
  calc _ ≤ ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y, ∑ d ∈ Icc 1 ⌊8*Y⌋₊,
        (d:ℝ) ^ (4/3:ℝ) * (lam (L-1) * lam (L'-1) *
          (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0 then
            (Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3 else 0)) := by
        refine sum_le_sum fun L hL => sum_le_sum fun L' _ => sum_le_sum fun h _ => ?_
        calc lam (L-1) * lam (L'-1) * wA L L' h ^ (4/3:ℝ)
            ≤ lam (L-1) * lam (L'-1) * ∑ d ∈ Icc 1 ⌊8*Y⌋₊,
              (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0 then
                (d:ℝ) ^ (4/3:ℝ) * ((Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3)
                else 0) :=
              mul_le_mul_of_nonneg_left (wA_relax hL h)
                (mul_nonneg (lam_nonneg _) (lam_nonneg _))
          _ = _ := by
              rw [mul_sum]
              refine sum_congr rfl fun d _ => ?_
              split_ifs <;> ring
    _ = ∑ d ∈ Icc 1 ⌊8*Y⌋₊, ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y,
        (d:ℝ) ^ (4/3:ℝ) * (lam (L-1) * lam (L'-1) *
          (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0 then
            (Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3 else 0)) :=
        swap4 _ _ _ _ _
    _ = _ := by
        refine sum_congr rfl fun d _ => ?_
        simp only [mul_sum]

/-- For fixed `L, L'`: the `h`-sum split into its three parts. -/
theorem inner_split {Y : ℝ} {d : ℕ} {H Kk : ℝ}
    (hH : (((Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2 * h)).card : ℝ) ≤ H)
    {L L' : ℕ}
    (hK : d ∣ L → d ∣ L' → ∑ h ∈ (Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0),
        Gz ((L:ℤ) - L' + 2*h) ^ 6 ≤ Kk) :
    ∑ h ∈ Hs Y, lam (L-1) * lam (L'-1) *
      (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0 then
        (Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3 else 0) ≤
      (if d ∣ L ∧ d ∣ L' then (lam (L-1) * Gz L ^ 6) * (lam (L'-1) * (H/3)) else 0) +
      (if d ∣ L ∧ d ∣ L' then lam (L-1) * (lam (L'-1) * Gz L' ^ 6 * (H/3)) else 0) +
      (if d ∣ L ∧ d ∣ L' then lam (L-1) * (lam (L'-1) * (Kk/3)) else 0) := by
  have l0 := lam_nonneg (L-1)
  have l0' := lam_nonneg (L'-1)
  by_cases hd : d ∣ L ∧ d ∣ L'
  · rw [if_pos hd, if_pos hd, if_pos hd]
    set s := (Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0)
    have e : ∑ h ∈ Hs Y, lam (L-1) * lam (L'-1) *
        (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0 then
          (Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3 else 0) =
        lam (L-1) * lam (L'-1) / 3 *
          ((s.card : ℝ) * (Gz L ^ 6 + Gz L' ^ 6) + ∑ h ∈ s, Gz ((L:ℤ) - L' + 2*h) ^ 6) := by
      rw [show (s.card : ℝ) * (Gz L ^ 6 + Gz L' ^ 6) = ∑ h ∈ s, (Gz L ^ 6 + Gz L' ^ 6) by
        rw [sum_const, nsmul_eq_mul], ← sum_add_distrib, mul_sum, sum_filter]
      refine sum_congr rfl fun h _ => ?_
      by_cases c : (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0
      · rw [if_pos ⟨hd.1, hd.2, c⟩, if_pos c]; ring
      · rw [if_neg (fun h' => c ⟨h'.2.2.1, h'.2.2.2⟩), if_neg c]; ring
    rw [e]
    have sub : s ⊆ (Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2 * h) := fun h hh =>
      mem_filter.mpr ⟨(mem_filter.mp hh).1, (mem_filter.mp hh).2.1⟩
    have cs : (s.card : ℝ) ≤ H := le_trans (by exact_mod_cast card_le_card sub) hH
    have k := hK hd.1 hd.2
    have g6 := Gz6_nonneg L
    have g6' := Gz6_nonneg L'
    have : (s.card : ℝ) * (Gz L ^ 6 + Gz L' ^ 6) + ∑ h ∈ s, Gz ((L:ℤ) - L' + 2*h) ^ 6 ≤
        H * (Gz L ^ 6 + Gz L' ^ 6) + Kk := by
      have := mul_le_mul_of_nonneg_right cs (add_nonneg g6 g6')
      linarith
    calc lam (L-1) * lam (L'-1) / 3 *
          ((s.card : ℝ) * (Gz L ^ 6 + Gz L' ^ 6) + ∑ h ∈ s, Gz ((L:ℤ) - L' + 2*h) ^ 6)
        ≤ lam (L-1) * lam (L'-1) / 3 * (H * (Gz L ^ 6 + Gz L' ^ 6) + Kk) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · rw [if_neg hd, if_neg hd, if_neg hd]
    refine le_of_eq ?_
    simp only [add_zero]
    exact sum_eq_zero fun h _ => by rw [if_neg (fun h' => hd ⟨h'.1, h'.2.1⟩), mul_zero]

/-- `Q_d` for small `d`, from the three bounds. -/
theorem Qd_small {Y : ℝ} {d : ℕ} {H Kk a6 a0 : ℝ}
    (hH : (((Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2 * h)).card : ℝ) ≤ H)
    (hK : ∀ L ∈ Ls8 Y, ∀ L' ∈ Ls8 Y, d ∣ L → d ∣ L' →
      ∑ h ∈ (Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0),
        Gz ((L:ℤ) - L' + 2*h) ^ 6 ≤ Kk)
    (h6 : ∑ L ∈ (Ls8 Y).filter (fun L : ℕ => d ∣ L), lam (L-1) * Gz L ^ 6 ≤ a6)
    (h0 : ∑ L ∈ (Ls8 Y).filter (fun L : ℕ => d ∣ L), lam (L-1) ≤ a0)
    (H0 : 0 ≤ H) (K0 : 0 ≤ Kk) :
    Qd Y d ≤ 2 * (a6 * a0 * (H/3)) + a0 * a0 * (Kk/3) := by
  set F := (Ls8 Y).filter (fun L : ℕ => d ∣ L)
  have P0n : 0 ≤ ∑ L ∈ F, lam (L-1) := sum_nonneg fun _ _ => lam_nonneg _
  have P6n : 0 ≤ ∑ L ∈ F, lam (L-1) * Gz L ^ 6 :=
    sum_nonneg fun _ _ => mul_nonneg (lam_nonneg _) (Gz6_nonneg _)
  unfold Qd
  calc _ ≤ ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y,
        ((if d ∣ L ∧ d ∣ L' then (lam (L-1) * Gz L ^ 6) * (lam (L'-1) * (H/3)) else 0) +
        (if d ∣ L ∧ d ∣ L' then lam (L-1) * (lam (L'-1) * Gz L' ^ 6 * (H/3)) else 0) +
        (if d ∣ L ∧ d ∣ L' then lam (L-1) * (lam (L'-1) * (Kk/3)) else 0)) :=
        sum_le_sum fun L hL => sum_le_sum fun L' hL' => inner_split hH (hK L hL L' hL')
    _ = (∑ L ∈ F, lam (L-1) * Gz L ^ 6) * (∑ L ∈ F, lam (L-1) * (H/3)) +
        (∑ L ∈ F, lam (L-1)) * (∑ L ∈ F, lam (L-1) * Gz L ^ 6 * (H/3)) +
        (∑ L ∈ F, lam (L-1)) * (∑ L ∈ F, lam (L-1) * (Kk/3)) := by
        have e1 := double_filter (Ls8 Y) (fun L => d ∣ L) (fun L => lam (L-1) * Gz L ^ 6)
          (fun L' => lam (L'-1) * (H/3))
        have e2 := double_filter (Ls8 Y) (fun L => d ∣ L) (fun L => lam (L-1))
          (fun L' => lam (L'-1) * Gz L' ^ 6 * (H/3))
        have e3 := double_filter (Ls8 Y) (fun L => d ∣ L) (fun L => lam (L-1))
          (fun L' => lam (L'-1) * (Kk/3))
        simp only [sum_add_distrib]
        rw [e1, e2, e3]
    _ = (∑ L ∈ F, lam (L-1) * Gz L ^ 6) * (∑ L ∈ F, lam (L-1)) * (2 * (H/3)) +
        (∑ L ∈ F, lam (L-1)) * (∑ L ∈ F, lam (L-1)) * (Kk/3) := by
        rw [← sum_mul, ← sum_mul, ← sum_mul]; ring
    _ ≤ a6 * a0 * (2 * (H/3)) + a0 * a0 * (Kk/3) := by
        have a00 : 0 ≤ a0 := le_trans P0n h0
        have a60 : 0 ≤ a6 := le_trans P6n h6
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul h6 h0 P0n a60) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul h0 h0 P0n a00) (by positivity))
    _ = _ := by ring

/-- `Q_d` for any `d`, from a uniform bound `M6` on the averaged `G^6`. -/
theorem Qd_large {Y : ℝ} (hY : 1 ≤ Y) {d : ℕ} (hd : 1 ≤ d) {M6 lm : ℝ} (lm0 : 0 ≤ lm)
    (hlam : ∀ L ∈ Ls8 Y, lam (L-1) ≤ lm)
    (hM : ∀ L ∈ Ls8 Y, ∀ L' ∈ Ls8 Y, ∀ h ∈ Hs Y, (L:ℤ) - L' + 2*h ≠ 0 →
      (Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3 ≤ M6) (M0 : 0 ≤ M6) :
    Qd Y d ≤ (lm * lm * M6) * ((8 * Y / d) * ((8 * Y / d) * ((4 * Y + 1) / d + 1))) := by
  set F := (Ls8 Y).filter (fun L : ℕ => d ∣ L)
  set Hd := (Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2 * h)
  set c := lm * lm * M6
  have c0 : 0 ≤ c := by positivity
  have cF : (F.card : ℝ) ≤ 8 * Y / d := by
    refine le_trans ?_ (card_mult Y hY d hd)
    exact_mod_cast card_le_card (fun L hL => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hL).1).1, (mem_filter.mp hL).2⟩)
  have cH : (Hd.card : ℝ) ≤ (4 * Y + 1) / d + 1 := countH (by linarith) hd
  unfold Qd
  calc _ ≤ ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y,
        (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h then c else 0) := by
        refine sum_le_sum fun L hL => sum_le_sum fun L' hL' => sum_le_sum fun h hh => ?_
        have l0 := lam_nonneg (L-1)
        have l0' := lam_nonneg (L'-1)
        split_ifs with h1 h2
        · have x := hM L hL L' hL' h hh h1.2.2.2
          have x0 : 0 ≤ (Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3 := by
            have := Gz6_nonneg L; have := Gz6_nonneg L'
            have := Gz6_nonneg ((L:ℤ) - L' + 2*h); positivity
          exact mul_le_mul (mul_le_mul (hlam L hL) (hlam L' hL') l0' lm0) x x0 (by positivity)
        · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1⟩ h2
        · rw [mul_zero]; exact c0
        · rw [mul_zero]
    _ = ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y,
        (if d ∣ L ∧ d ∣ L' then 1 * ((Hd.card : ℝ) * c) else 0) := by
        refine sum_congr rfl fun L _ => sum_congr rfl fun L' _ => ?_
        by_cases hd2 : d ∣ L ∧ d ∣ L'
        · rw [if_pos hd2, one_mul, ← sum_filter, sum_const, nsmul_eq_mul]
          refine congrArg (· * c) ?_
          congr 2
          ext h; simp only [mem_filter, Hd]
          exact ⟨fun ⟨a, b⟩ => ⟨a, b.2.2⟩, fun ⟨a, b⟩ => ⟨a, hd2.1, hd2.2, b⟩⟩
        · rw [if_neg hd2]
          exact sum_eq_zero fun h _ => if_neg (fun h' => hd2 ⟨h'.1, h'.2.1⟩)
    _ = (F.card : ℝ) * ((F.card : ℝ) * ((Hd.card : ℝ) * c)) := by
        have e := double_filter (Ls8 Y) (fun L => d ∣ L) (fun _ => (1:ℝ))
          (fun _ => (Hd.card : ℝ) * c)
        rw [e]; simp only [sum_const, nsmul_eq_mul, mul_one]; rfl
    _ ≤ (8 * Y / d) * ((8 * Y / d) * (((4 * Y + 1) / d + 1) * c)) := by
        gcongr
    _ = _ := by ring

end Young.Review
