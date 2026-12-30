/- Source: claude-review-base, Young/FM/Region.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.Four.RepAssembly
import WithBV.FM.Count1

/-! The summation region of the fourth moment in the coordinates
`L = 8l + 2`, `L' = 8l' + 2`, `h = 4k`, `v_i = 4w_i + 1`, where it is a set of
integer points cut out by intervals, with no congruence conditions. -/

open Finset

namespace Young.FM
open Young.Review Count1

noncomputable def Il (Y : ℝ) : Finset ℤ := (Ls8 Y).image fun L : ℕ => ((L:ℤ) - 2) / 8
noncomputable def Iv (Y : ℝ) : Finset ℤ := (Vs4 Y).image fun v : ℕ => ((v:ℤ) - 1) / 4
noncomputable def Ks (Y : ℝ) : Finset ℤ := Icc (-(⌊Y⌋ / 4)) (⌊Y⌋ / 4)

lemma mem_Ls8 {Y : ℝ} (hY : 0 ≤ Y) (L : ℕ) :
    L ∈ Ls8 Y ↔ 7*Y ≤ L ∧ (L:ℝ) ≤ 7.01*Y ∧ L % 8 = 2 := by
  simp only [Ls8, Ls, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨_, a, b, _⟩, c⟩; exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩
    refine ⟨⟨?_, a, b, by omega⟩, c⟩
    have : L ≤ ⌊8*Y⌋₊ := Nat.le_floor (by linarith)
    omega

lemma mem_Vs4 {Y : ℝ} (hY : 0 ≤ Y) (v : ℕ) :
    v ∈ Vs4 Y ↔ 5*Y ≤ v ∧ (v:ℝ) ≤ 5.2*Y ∧ v % 4 = 1 := by
  simp only [Vs4, Vs, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨_, a, b, _⟩, c⟩; exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩
    refine ⟨⟨?_, a, b, by omega⟩, c⟩
    have : v ≤ ⌊6*Y⌋₊ := Nat.le_floor (by linarith)
    omega

lemma mem_Il {Y : ℝ} (hY : 0 ≤ Y) (l : ℤ) :
    l ∈ Il Y ↔ 7*Y ≤ ((8*l+2 : ℤ) : ℝ) ∧ ((8*l+2 : ℤ) : ℝ) ≤ 7.01*Y := by
  simp only [Il, mem_image]
  constructor
  · rintro ⟨L, hL, rfl⟩
    rw [mem_Ls8 hY] at hL
    have e : 8 * (((L:ℤ) - 2) / 8) + 2 = L := by omega
    rw [e]; push_cast; exact ⟨hL.1, hL.2.1⟩
  · rintro ⟨a, b⟩
    have p : (0:ℤ) ≤ 8*l+2 := by
      have : (0:ℝ) ≤ ((8*l+2 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨(8*l+2).toNat, ?_, by omega⟩
    rw [mem_Ls8 hY]
    have e : (((8*l+2).toNat : ℕ) : ℝ) = ((8*l+2 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg p]
    rw [e]
    exact ⟨a, b, by omega⟩

lemma mem_Iv {Y : ℝ} (hY : 0 ≤ Y) (w : ℤ) :
    w ∈ Iv Y ↔ 5*Y ≤ ((4*w+1 : ℤ) : ℝ) ∧ ((4*w+1 : ℤ) : ℝ) ≤ 5.2*Y := by
  simp only [Iv, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_Vs4 hY] at hv
    have e : 4 * (((v:ℤ) - 1) / 4) + 1 = v := by omega
    rw [e]; push_cast; exact ⟨hv.1, hv.2.1⟩
  · rintro ⟨a, b⟩
    have p : (0:ℤ) ≤ 4*w+1 := by
      have : (0:ℝ) ≤ ((4*w+1 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨(4*w+1).toNat, ?_, by omega⟩
    rw [mem_Vs4 hY]
    have e : (((4*w+1).toNat : ℕ) : ℝ) = ((4*w+1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg p]
    rw [e]
    exact ⟨a, b, by omega⟩

lemma convex_Il {Y : ℝ} (hY : 0 ≤ Y) : OrdConvex (Il Y) := by
  intro a ha b hb c h1 h2
  rw [mem_Il hY] at *
  have e1 : ((8*a+2 : ℤ) : ℝ) ≤ ((8*c+2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 8*a+2 ≤ 8*c+2)
  have e2 : ((8*c+2 : ℤ) : ℝ) ≤ ((8*b+2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 8*c+2 ≤ 8*b+2)
  exact ⟨by linarith [ha.1], by linarith [hb.2]⟩

lemma convex_Iv {Y : ℝ} (hY : 0 ≤ Y) : OrdConvex (Iv Y) := by
  intro a ha b hb c h1 h2
  rw [mem_Iv hY] at *
  have e1 : ((4*a+1 : ℤ) : ℝ) ≤ ((4*c+1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 4*a+1 ≤ 4*c+1)
  have e2 : ((4*c+1 : ℤ) : ℝ) ≤ ((4*b+1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 4*c+1 ≤ 4*b+1)
  exact ⟨by linarith [ha.1], by linarith [hb.2]⟩

lemma card_Il {Y : ℝ} (hY : 0 ≤ Y) : ((Il Y).card : ℝ) ≤ 8 * Y + 1 :=
  le_trans (by unfold Il; exact_mod_cast card_image_le) (card_Ls8 hY)

lemma card_Iv {Y : ℝ} (hY : 0 ≤ Y) : ((Iv Y).card : ℝ) ≤ 8 * Y + 1 :=
  le_trans (by unfold Iv; exact_mod_cast card_image_le) ((card_Vs4 hY).trans (by linarith))

lemma card_Ks {Y : ℝ} (hY : 0 ≤ Y) : ((Ks Y).card : ℝ) ≤ 8 * Y + 1 := by
  have f0 : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.mpr hY
  have : (Ks Y).card = (2 * (⌊Y⌋ / 4) + 1).toNat := by
    rw [Ks, Int.card_Icc]; congr 1; ring
  rw [this, show (((2 * (⌊Y⌋ / 4) + 1).toNat : ℕ) : ℝ) = ((2 * (⌊Y⌋ / 4) + 1 : ℤ) : ℝ) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
  have : (2 * (⌊Y⌋ / 4) + 1 : ℤ) ≤ ⌊Y⌋ + 1 := by omega
  have : ((2 * (⌊Y⌋ / 4) + 1 : ℤ) : ℝ) ≤ ((⌊Y⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at this ⊢
  linarith [Int.floor_le Y]

lemma mem_Ks_iff {Y : ℝ} (hY : 0 ≤ Y) (k : ℤ) : k ∈ Ks Y ↔ 4 * k ∈ Hs Y := by
  have f0 : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.mpr hY
  simp only [Ks, Hs, mem_Icc]
  omega

/-- The points `w` with `w` and `w + k` both in `Iv`. -/
noncomputable def Ivk (Y : ℝ) (k : ℤ) : Finset ℤ := (Iv Y).filter fun w => w + k ∈ Iv Y

lemma convex_Ivk {Y : ℝ} (hY : 0 ≤ Y) (k : ℤ) : OrdConvex (Ivk Y k) := by
  intro a ha b hb c h1 h2
  simp only [Ivk, mem_filter] at *
  exact ⟨convex_Iv hY a ha.1 b hb.1 c h1 h2,
    convex_Iv hY _ ha.2 _ hb.2 (c + k) (by omega) (by omega)⟩

/-- The number of `w` with `w, w + k ∈ Iv`. -/
noncomputable def Wk (Y : ℝ) (k : ℤ) : ℕ := (Ivk Y k).card

lemma Wk_neg (Y : ℝ) (k : ℤ) : Wk Y (-k) = Wk Y k := by
  unfold Wk Ivk
  refine card_bij (fun w _ => w - k) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter] at hw ⊢
    exact ⟨by simpa [sub_eq_add_neg] using hw.2, by simpa using hw.1⟩
  · intro a _ b _ h; omega
  · intro w hw
    simp only [mem_filter] at hw
    refine ⟨w + k, ?_, by ring⟩
    simp only [mem_filter]
    exact ⟨hw.2, by simpa using hw.1⟩

lemma Wk_anti {Y : ℝ} (hY : 0 ≤ Y) {k k' : ℤ} (h0 : 0 ≤ k) (hk : k ≤ k') : Wk Y k' ≤ Wk Y k := by
  unfold Wk Ivk
  refine card_le_card fun w hw => ?_
  simp only [mem_filter] at hw ⊢
  exact ⟨hw.1, convex_Iv hY _ hw.1 _ hw.2 (w + k) (by omega) (by omega)⟩

lemma Wk_le {Y : ℝ} (hY : 0 ≤ Y) (k : ℤ) : (Wk Y k : ℝ) ≤ 8 * Y + 1 :=
  le_trans (by exact_mod_cast card_filter_le _ _) (card_Iv hY)

/-- The region: `l, l' ∈ Il`, `k ∈ Ks`, `w_i, w_i + k ∈ Iv`. -/
noncomputable def Bx (Y : ℝ) : Finset ((ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) :=
  ((Il Y ×ˢ Il Y) ×ˢ Ks Y ×ˢ Fintype.piFinset (fun _ : Fin 4 => Iv Y)).filter
    fun y => ∀ i, y.2.2 i + y.2.1 ∈ Iv Y

/-- A sum of a product weight over the region factors. -/
theorem Bx_sum (Y : ℝ) (a a' : ℤ → ℝ) (b : ℤ → ℝ) (c : Fin 4 → ℤ → ℝ) :
    ∑ y ∈ Bx Y, a y.1.1 * a' y.1.2 * b y.2.1 * ∏ i, c i (y.2.2 i) =
      (∑ l ∈ Il Y, a l) * (∑ l ∈ Il Y, a' l) *
        ∑ k ∈ Ks Y, b k * ∏ i, ∑ w ∈ Ivk Y k, c i w := by
  rw [Bx, sum_filter, sum_product, sum_product, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l' _ => ?_
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : (∏ i, ∑ w ∈ Ivk Y k, c i w) = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => Iv Y),
      ∏ i, (if x i + k ∈ Iv Y then c i (x i) else 0) := by
    simp only [Ivk, sum_filter]
    exact prod_univ_sum _ _
  rw [e, mul_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [prod_ite_zero]
  simp only [mem_univ, true_implies]
  split_ifs <;> ring

end Young.FM
