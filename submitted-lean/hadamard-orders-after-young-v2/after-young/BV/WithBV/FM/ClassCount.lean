/- Source: claude-review-base, Young/FM/ClassCount.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Region

/-! Each residue class modulo `d` of the coordinates `(l, l', k, w)` holds
`#Bx / d^7` points of the region, up to `100 (8Y+1)^6`. -/

open Finset

namespace Young.FM
open Young.Review Count1

lemma Icc_split (n : ℕ) (F : ℤ → ℝ) :
    ∑ k ∈ Icc (-(n:ℤ)) n, F k =
      ∑ s ∈ range (n+1), F s + ∑ s ∈ range n, F (-((s:ℤ)+1)) := by
  have e : Icc (-(n:ℤ)) n = (range (n+1)).image (fun s : ℕ => (s:ℤ)) ∪
      (range n).image (fun s : ℕ => -((s:ℤ)+1)) := by
    ext k
    simp only [mem_Icc, mem_union, mem_image, mem_range]
    constructor
    · intro h
      rcases le_or_gt 0 k with hk | hk
      · exact Or.inl ⟨k.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-k-1).toNat, by omega, by omega⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> constructor <;> omega
  rw [e, sum_union, sum_image, sum_image]
  · intro a _ b _ h; simp only [neg_inj, add_left_inj, Nat.cast_inj] at h; exact h
  · intro a _ b _ h; exact Nat.cast_injective h
  · rw [disjoint_left]
    intro k h1 h2
    simp only [mem_image, mem_range] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hb⟩ := h2
    omega

/-- A class sum of an even weight, nonincreasing in `|k|`, over `[-n, n]`. -/
theorem sym_abel (n d : ℕ) (hd : 0 < d) (γ : ZMod d) (g : ℕ → ℝ) (hg : Antitone g)
    (hg0 : ∀ t, 0 ≤ g t) :
    |∑ k ∈ Icc (-(n:ℤ)) n, (if (k : ZMod d) = γ then g k.natAbs else 0) -
        (∑ k ∈ Icc (-(n:ℤ)) n, g k.natAbs) / d| ≤ 2 * g 0 := by
  rw [Icc_split, Icc_split]
  simp only [Int.natAbs_natCast, Int.cast_natCast]
  have nab : ∀ s : ℕ, (-((s:ℤ)+1)).natAbs = s + 1 := fun s => by omega
  simp only [nab]
  have a1 := abel_class g hg (n+1) d (fun s : ℕ => (s : ZMod d) = γ)
    (nat_class_count d hd γ) hg0
  have hP2 : ∀ t, |((#((range t).filter fun s : ℕ => (((-((s:ℤ)+1)) : ℤ) : ZMod d) = γ) : ℕ) : ℝ)
      - t / d| ≤ 1 := by
    intro t
    have := nat_class_count d hd (-γ - 1) t
    have e : (range t).filter (fun s : ℕ => (((-((s:ℤ)+1)) : ℤ) : ZMod d) = γ) =
        (range t).filter (fun s : ℕ => (s : ZMod d) = -γ - 1) := by
      ext s
      simp only [mem_filter]
      push_cast
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linear_combination -h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linear_combination -h2⟩
    rw [e]; exact this
  have a2 := abel_class (fun s => g (s+1)) (fun a b h => hg (by omega)) n d
    (fun s : ℕ => (((-((s:ℤ)+1)) : ℤ) : ZMod d) = γ) hP2 (fun t => hg0 _)
  have g1 : g 1 ≤ g 0 := hg (by omega)
  rw [show (∑ s ∈ range (n + 1), (if (s : ZMod d) = γ then g s else 0) +
        ∑ s ∈ range n, (if (((-((s:ℤ)+1)) : ℤ) : ZMod d) = γ then g (s+1) else 0)) -
      (∑ s ∈ range (n + 1), g s + ∑ s ∈ range n, g (s+1)) / d =
      ((∑ s ∈ range (n + 1), (if (s : ZMod d) = γ then g s else 0)) -
        (∑ s ∈ range (n + 1), g s) / d) +
      ((∑ s ∈ range n, (if (((-((s:ℤ)+1)) : ℤ) : ZMod d) = γ then g (s+1) else 0)) -
        (∑ s ∈ range n, g (s+1)) / d) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `|a b c e - x^4| ≤ 4 M^3` when each factor is within `1` of `x` and all
are at most `M` in size. -/
lemma prod4 {a b c e x M : ℝ} (ha : |a - x| ≤ 1) (hb : |b - x| ≤ 1) (hc : |c - x| ≤ 1)
    (he : |e - x| ≤ 1) (Ma : |a| ≤ M) (Mb : |b| ≤ M) (Mc : |c| ≤ M) (Me : |e| ≤ M)
    (Mx : |x| ≤ M) : |a * b * c * e - x ^ 4| ≤ 4 * M ^ 3 := by
  have M0 : 0 ≤ M := (abs_nonneg x).trans Mx
  have eq : a * b * c * e - x ^ 4 = (a - x) * (b * c * e) + x * ((b - x) * (c * e)) +
      x ^ 2 * ((c - x) * e) + x ^ 3 * (e - x) := by ring
  have t1 : |(a - x) * (b * c * e)| ≤ M ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul]
    have : |b| * |c| * |e| ≤ M * M * M := by gcongr
    calc _ ≤ 1 * (M * M * M) := by gcongr
      _ = M ^ 3 := by ring
  have t2 : |x * ((b - x) * (c * e))| ≤ M ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul]
    calc _ ≤ M * (1 * (M * M)) := by gcongr
      _ = M ^ 3 := by ring
  have t3 : |x ^ 2 * ((c - x) * e)| ≤ M ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow]
    calc _ ≤ M ^ 2 * (1 * M) := by gcongr
      _ = M ^ 3 := by ring
  have t4 : |x ^ 3 * (e - x)| ≤ M ^ 3 := by
    rw [abs_mul, abs_pow]
    calc _ ≤ M ^ 3 * 1 := by gcongr
      _ = M ^ 3 := by ring
  rw [eq]
  calc _ ≤ |(a - x) * (b * c * e)| + |x * ((b - x) * (c * e))| +
        |x ^ 2 * ((c - x) * e)| + |x ^ 3 * (e - x)| := by
        have q1 := abs_add_le ((a - x) * (b * c * e) + x * ((b - x) * (c * e)) +
          x ^ 2 * ((c - x) * e)) (x ^ 3 * (e - x))
        have q2 := abs_add_le ((a - x) * (b * c * e) + x * ((b - x) * (c * e)))
          (x ^ 2 * ((c - x) * e))
        have q3 := abs_add_le ((a - x) * (b * c * e)) (x * ((b - x) * (c * e)))
        linarith
    _ ≤ _ := by linarith

/-- The class condition on the transformed coordinates. -/
def inClass {d : ℕ} (γ : Fin 7 → ZMod d) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) : Prop :=
  (y.1.1 : ZMod d) = γ 0 ∧ (y.1.2 : ZMod d) = γ 1 ∧ (y.2.1 : ZMod d) = γ 2 ∧
    ∀ i : Fin 4, (y.2.2 i : ZMod d) = γ (i.succ.succ.succ)

instance {d : ℕ} (γ : Fin 7 → ZMod d) (y) : Decidable (inClass γ y) := by
  unfold inClass; infer_instance

theorem class_count {Y : ℝ} (hY : 0 ≤ Y) (d : ℕ) (hd : 0 < d) (γ : Fin 7 → ZMod d) :
    |(((Bx Y).filter (inClass γ)).card : ℝ) - ((Bx Y).card : ℝ) / d ^ 7| ≤
      100 * (8 * Y + 1) ^ 6 := by
  set U := 8 * Y + 1
  have U1 : 1 ≤ U := by simp only [U]; linarith
  have dR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have d0 : (0:ℝ) < d := by linarith
  -- the count as a product
  set A : ZMod d → ℝ := fun c => (((Il Y).filter fun l : ℤ => (l : ZMod d) = c).card : ℝ)
  set m : ℤ → ZMod d → ℝ := fun k c => (((Ivk Y k).filter fun w : ℤ => (w : ZMod d) = c).card : ℝ)
  set I : ℝ := ((Il Y).card : ℝ)
  set W : ℤ → ℝ := fun k => (Wk Y k : ℝ)
  have cnt : (((Bx Y).filter (inClass γ)).card : ℝ) =
      A (γ 0) * A (γ 1) * ∑ k ∈ Ks Y, (if (k : ZMod d) = γ 2 then 1 else 0) *
        ∏ i : Fin 4, m k (γ i.succ.succ.succ) := by
    have key : ∀ y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ), (if inClass γ y then (1:ℝ) else 0) =
        (if (y.1.1 : ZMod d) = γ 0 then (1:ℝ) else 0) * (if (y.1.2 : ZMod d) = γ 1 then (1:ℝ) else 0) *
          (if (y.2.1 : ZMod d) = γ 2 then (1:ℝ) else 0) *
            ∏ i : Fin 4, (if (y.2.2 i : ZMod d) = γ i.succ.succ.succ then (1:ℝ) else 0) := by
      intro y
      rw [prod_ite_zero]
      simp only [mem_univ, true_implies, prod_const_one]
      unfold inClass
      by_cases h0 : (y.1.1 : ZMod d) = γ 0 <;> by_cases h1 : (y.1.2 : ZMod d) = γ 1 <;>
        by_cases h2 : (y.2.1 : ZMod d) = γ 2 <;>
        by_cases h3 : ∀ i : Fin 4, (y.2.2 i : ZMod d) = γ i.succ.succ.succ <;> simp [h0, h1, h2, h3]
    have := Bx_sum Y (fun l : ℤ => if (l : ZMod d) = γ 0 then (1:ℝ) else 0)
      (fun l : ℤ => if (l : ZMod d) = γ 1 then (1:ℝ) else 0)
      (fun k : ℤ => if (k : ZMod d) = γ 2 then (1:ℝ) else 0)
      (fun (i : Fin 4) (w : ℤ) => if (w : ZMod d) = γ i.succ.succ.succ then (1:ℝ) else 0)
    rw [card_filter]
    push_cast
    rw [sum_congr rfl fun y _ => key y, this]
    simp only [A, m, card_filter]
    push_cast
    rfl
  have tot : ((Bx Y).card : ℝ) = I * I * ∑ k ∈ Ks Y, W k ^ 4 := by
    have := Bx_sum Y (fun _ : ℤ => (1:ℝ)) (fun _ : ℤ => (1:ℝ)) (fun _ : ℤ => (1:ℝ))
      (fun (_ : Fin 4) (_ : ℤ) => (1:ℝ))
    simp only [prod_const_one, mul_one, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin, one_mul, prod_const] at this
    rw [this]
    rfl
  -- one-dimensional estimates
  have hA : ∀ c, |A c - I / d| ≤ 1 := fun c => convex_count (convex_Il hY) d hd c
  have hm : ∀ k c, |m k c - W k / d| ≤ 1 := fun k c => convex_count (convex_Ivk hY k) d hd c
  have I0 : 0 ≤ I := Nat.cast_nonneg _
  have IU : I / d ≤ U := (div_le_self I0 dR).trans (card_Il hY)
  have W0 : ∀ k, 0 ≤ W k := fun k => Nat.cast_nonneg _
  have WU : ∀ k, W k / d ≤ U := fun k => (div_le_self (W0 k) dR).trans (Wk_le hY k)
  have A0 : ∀ c, 0 ≤ A c := fun c => Nat.cast_nonneg _
  have m0 : ∀ k c, 0 ≤ m k c := fun k c => Nat.cast_nonneg _
  have AU : ∀ c, A c ≤ U + 1 := fun c => by linarith [(abs_le.mp (hA c)).2]
  have mU : ∀ k c, m k c ≤ U + 1 := fun k c => by linarith [(abs_le.mp (hm k c)).2, WU k]
  have KU : ((Ks Y).card : ℝ) ≤ U := card_Ks hY
  -- the k-sums
  set G := ∑ k ∈ Ks Y, (if (k : ZMod d) = γ 2 then 1 else 0) * ∏ i : Fin 4, m k (γ i.succ.succ.succ)
  set G0 := ∑ k ∈ Ks Y, (if (k : ZMod d) = γ 2 then 1 else 0) * (W k / d) ^ 4
  set G1 := (∑ k ∈ Ks Y, (W k / d) ^ 4) / d
  have GG0 : |G - G0| ≤ U * (4 * (U + 1) ^ 3) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Ks Y, 4 * (U + 1) ^ 3 := by
          refine sum_le_sum fun k _ => ?_
          split_ifs
          · rw [one_mul, one_mul, Fin.prod_univ_four]
            have M : ∀ c, |m k c| ≤ U + 1 := fun c => by rw [abs_of_nonneg (m0 k c)]; exact mU k c
            refine prod4 (hm k _) (hm k _) (hm k _) (hm k _) (M _) (M _) (M _) (M _) ?_
            rw [abs_of_nonneg (div_nonneg (W0 k) d0.le)]; linarith [WU k]
          · simp; positivity
      _ = (Ks Y).card * (4 * (U + 1) ^ 3) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have G0G1 : |G0 - G1| ≤ 2 * U ^ 4 := by
    have f0 : 0 ≤ ⌊Y⌋ / 4 := by have := Int.floor_nonneg.mpr hY; omega
    set n := (⌊Y⌋ / 4).toNat
    have Ke : Ks Y = Icc (-(n:ℤ)) n := by
      simp only [Ks, n, Int.toNat_of_nonneg f0]
    set g : ℕ → ℝ := fun s => (W s / d) ^ 4
    have gW : ∀ k : ℤ, (W k / d) ^ 4 = g k.natAbs := by
      intro k
      simp only [g, W]
      rcases le_or_gt 0 k with hk | hk
      · rw [Int.natCast_natAbs, abs_of_nonneg hk]
      · rw [Int.natCast_natAbs, abs_of_neg hk, Wk_neg]
    have ganti : Antitone g := by
      intro a b hab
      simp only [g, W]
      gcongr
      exact_mod_cast Wk_anti hY (by positivity) (by exact_mod_cast hab)
    have gU : g 0 ≤ U ^ 4 := by
      simp only [g]
      exact pow_le_pow_left₀ (div_nonneg (W0 _) d0.le) (WU _) 4
    have := sym_abel n d hd (γ 2) g ganti (fun t => by positivity)
    simp only [G0, G1, Ke, gW, ite_mul, one_mul, zero_mul]
    linarith
  have G0n : 0 ≤ G := sum_nonneg fun k _ => mul_nonneg (by split_ifs <;> norm_num)
    (prod_nonneg fun i _ => m0 k _)
  have GU : G ≤ U * (U + 1) ^ 4 := by
    calc G ≤ ∑ k ∈ Ks Y, (U + 1) ^ 4 := by
          refine sum_le_sum fun k _ => ?_
          have : ∏ i : Fin 4, m k (γ i.succ.succ.succ) ≤ ∏ _i : Fin 4, (U + 1) :=
            prod_le_prod₀ (fun i _ => m0 k _) (fun i _ => mU k _)
          rw [prod_const, card_univ, Fintype.card_fin] at this
          split_ifs
          · linarith
          · simp; positivity
      _ = (Ks Y).card * (U + 1) ^ 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have main : ((Bx Y).card : ℝ) / d ^ 7 = (I / d) * (I / d) * G1 := by
    rw [tot]; simp only [G1, div_pow, ← sum_div]; field_simp
  rw [cnt, main]
  have AA : |A (γ 0) * A (γ 1) - (I / d) * (I / d)| ≤ 2 * U + 1 := by
    have e : A (γ 0) * A (γ 1) - (I / d) * (I / d) =
        (A (γ 0) - I / d) * A (γ 1) + (I / d) * (A (γ 1) - I / d) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (A0 _), abs_of_nonneg (div_nonneg I0 d0.le)]
    have h1 : |A (γ 0) - I / d| * A (γ 1) ≤ 1 * (U + 1) :=
      mul_le_mul (hA _) (AU _) (A0 _) zero_le_one
    have h2 : I / d * |A (γ 1) - I / d| ≤ U * 1 :=
      mul_le_mul IU (hA _) (abs_nonneg _) (by linarith)
    linarith
  have e : A (γ 0) * A (γ 1) * G - I / d * (I / d) * G1 =
      (A (γ 0) * A (γ 1) - (I / d) * (I / d)) * G + (I / d) * (I / d) * ((G - G0) + (G0 - G1)) := by
    ring
  rw [e]
  have IIU : (I / d) * (I / d) ≤ U * U := mul_le_mul IU IU (div_nonneg I0 d0.le) (by linarith)
  have II0 : 0 ≤ (I / d) * (I / d) := by positivity
  have t1 : |(A (γ 0) * A (γ 1) - (I / d) * (I / d)) * G| ≤ (2 * U + 1) * (U * (U + 1) ^ 4) := by
    rw [abs_mul, abs_of_nonneg G0n]
    exact mul_le_mul AA GU G0n (by positivity)
  have t2 : |(I / d) * (I / d) * ((G - G0) + (G0 - G1))| ≤
      (U * U) * (U * (4 * (U + 1) ^ 3) + 2 * U ^ 4) := by
    rw [abs_mul, abs_of_nonneg II0]
    exact mul_le_mul IIU ((abs_add_le _ _).trans (add_le_add GG0 G0G1)) (abs_nonneg _)
      (by positivity)
  have U2 : U + 1 ≤ 2 * U := by linarith
  have p3 : (U + 1) ^ 3 ≤ (2 * U) ^ 3 := pow_le_pow_left₀ (by linarith) U2 3
  have p4 : (U + 1) ^ 4 ≤ (2 * U) ^ 4 := pow_le_pow_left₀ (by linarith) U2 4
  have b1 : (2 * U + 1) * (U * (U + 1) ^ 4) ≤ 3 * U * (U * (2 * U) ^ 4) := by
    have : 2 * U + 1 ≤ 3 * U := by linarith
    have u0 : 0 ≤ U := by linarith
    exact mul_le_mul this (mul_le_mul_of_nonneg_left p4 u0) (by positivity) (by positivity)
  have b2 : (U * U) * (U * (4 * (U + 1) ^ 3) + 2 * U ^ 4) ≤
      (U * U) * (U * (4 * (2 * U) ^ 3) + 2 * U ^ 4) := by
    have u0 : 0 ≤ U := by linarith
    gcongr
  calc _ ≤ |(A (γ 0) * A (γ 1) - (I / d) * (I / d)) * G| +
        |(I / d) * (I / d) * ((G - G0) + (G0 - G1))| := abs_add_le _ _
    _ ≤ 3 * U * (U * (2 * U) ^ 4) + (U * U) * (U * (4 * (2 * U) ^ 3) + 2 * U ^ 4) := by
        linarith
    _ = 82 * U ^ 6 := by ring
    _ ≤ 100 * U ^ 6 := by have : 0 ≤ U ^ 6 := by positivity
                          linarith

end Young.FM
