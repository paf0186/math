/- Source: claude-six-products and codex-young-two, Young/GolayLevels.lean. -/
import Young.Golay

/-!
# two.tex and golay.tex: the levels behind `Golay.Few` and `Golay.Weak`

Level `j` has cost `w_j` and excess `3j/1000` per bit:
`(w_0,w_1,w_2,w_3) = (141,283,567,1135)` through `(1391, 2^22, 2^32000, cap)` bits.

The analytic content of two.tex Sections 1-4 is `TwoProducts Bp Bc`: for every
predicate `G` with few failures through `Bp` bits, few `s`-bit integers miss a
representation as a sum of two products of `G`-factors.  Section 5 is
`ThreeProducts`.  This file proves `Golay.Few` and `Golay.Weak` from these and the
two base packet ranges of golay.tex.
-/

open Finset ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
open scoped Classical
namespace Young.Explicit.GolayLevels

/-- Cost `w` and excess at most `D/1000` per bit. -/
def GoodW (w D m : ℕ) : Prop := ∃ e : ℕ, 1000 * e ≤ D * (m.log2 + 1) ∧ PacketAt w (2 ^ e * m)

noncomputable def badG (G : ℕ → Prop) (s : ℕ) : Finset ℕ :=
  (Ico (2 ^ (s - 1)) (2 ^ s)).filter fun m => ¬ G m

/-- At most `2^s/s^11` failures of `G` among `s`-bit integers, for `s ≤ B`. -/
def FewW (G : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ B → (badG G s).card * s ^ 11 ≤ 2 ^ s

/-- `m` is a sum of two products of `ℓ` factors, each positive, below `2^B` and `G`;
`1006 ℓ + 999 ≤ 3s` keeps the excess within `3/1000` per bit. -/
def TwoGood (G : ℕ → Prop) (B s m : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (L1 L2 : List ℕ), 1 ≤ ℓ ∧ L1.length = ℓ ∧ L2.length = ℓ ∧ 1006 * ℓ + 999 ≤ 3 * s ∧
    L1.prod + L2.prod = m ∧ ∀ a ∈ L1 ++ L2, 0 < a ∧ a < 2 ^ B ∧ G a

/-- The same with three products. -/
def ThreeGood (G : ℕ → Prop) (B s m : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (L1 L2 L3 : List ℕ), 1 ≤ ℓ ∧ L1.length = ℓ ∧ L2.length = ℓ ∧ L3.length = ℓ ∧
    1006 * ℓ + 999 ≤ 3 * s ∧ L1.prod + L2.prod + L3.prod = m ∧
    ∀ a ∈ L1 ++ L2 ++ L3, 0 < a ∧ a < 2 ^ B ∧ G a

/-- two.tex Sections 1-4 at one level. -/
def TwoProducts (Bp Bc : ℕ) : Prop :=
  ∀ G : ℕ → Prop, FewW G Bp → (∀ m, 0 < m → m < 2 ^ min Bp 3900 → G m) →
    ∀ s : ℕ, 3900 < s → s ≤ Bc →
      ((Ico (2 ^ (s - 1)) (2 ^ s)).filter fun m => ¬ TwoGood G Bp s m).card * s ^ 11 ≤ 2 ^ s

/-- two.tex Section 5: three products of good factors for every input. -/
def ThreeProducts (Bp Bc : ℕ) : Prop :=
  ∀ G : ℕ → Prop, FewW G Bp → (∀ m, 0 < m → m < 2 ^ min Bp 3900 → G m) →
    ∀ n : ℕ, 0 < n → 3900 < n.log2 + 1 → n.log2 + 1 ≤ Bc → ThreeGood G Bp (n.log2 + 1) n

/-- The packet for a product of good factors. -/
theorem productG {w D : ℕ} (L : List ℕ) (hne : L ≠ [])
    (ok : ∀ a ∈ L, 0 < a ∧ GoodW w D a) :
    0 < L.prod ∧ ∃ e : ℕ, 1000 * (e + 1) ≤ D * (L.prod.log2 + L.length) + 1000 * L.length ∧
      PacketAt w (2 ^ e * L.prod) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨ap, i, hi, pa⟩ := ok a (by simp)
    by_cases nil : L = []
    · subst L
      simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil,
        zero_add]
      exact ⟨ap, i, by omega, pa⟩
    obtain ⟨lp, k, hk, pl⟩ := ih nil (fun b hb => ok b (by simp [hb]))
    rw [List.prod_cons, List.length_cons]
    refine ⟨Nat.mul_pos ap lp, i + k + 1, ?_, ?_⟩
    · have log : a.log2 + L.prod.log2 ≤ (a * L.prod).log2 := by
        apply (Nat.le_log2 (Nat.mul_pos ap lp).ne').mpr
        rw [pow_add]
        exact Nat.mul_le_mul ((Nat.le_log2 ap.ne').mp le_rfl) ((Nat.le_log2 lp.ne').mp le_rfl)
      have := Nat.mul_le_mul_left D log
      simp only [Nat.mul_add, Nat.mul_one] at hi hk this ⊢
      omega
    · convert packetAt_product pa pl using 1
      rw [pow_succ, pow_add]
      ring

/-- A list of `ℓ` good factors with product at most `m`: excess within `E - 1`. -/
theorem list_term {w D ℓ m : ℕ} (wp : 1 ≤ w) (dp : D ≤ 6) (L : List ℕ) (len : L.length = ℓ)
    (lpos : 1 ≤ ℓ) (room : 1006 * ℓ + 999 ≤ 3 * (m.log2 + 1)) (hle : L.prod ≤ m)
    (ok : ∀ a ∈ L, 0 < a ∧ GoodW w D a) (big : 3900 < m.log2 + 1) :
    1 ≤ ((D + 3) * (m.log2 + 1)) / 1000 ∧
      PacketAt w (2 ^ (((D + 3) * (m.log2 + 1)) / 1000 - 1) * L.prod) := by
  have hne : L ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨lp, e, he, pa⟩ := productG L hne ok
  have hm : 0 < m := lt_of_lt_of_le lp hle
  have lg : L.prod.log2 ≤ m.log2 := (Nat.le_log2 hm.ne').mpr
    (((Nat.le_log2 lp.ne').mp le_rfl).trans hle)
  rw [len] at he
  set E := ((D + 3) * (m.log2 + 1)) / 1000
  have bound : e + 1 ≤ E := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
    have h1 := Nat.mul_le_mul_left D lg
    have h2 := Nat.mul_le_mul_right ℓ dp
    rw [Nat.mul_add D] at he
    rw [Nat.add_mul D, Nat.mul_add D]
    omega
  exact ⟨by omega, raise_excess ⟨packetAt_unit, packetAt_widen, packetAt_product,
    packetAt_insert⟩ (by omega) (by omega) pa⟩

/-- A sum of two products of good factors is good at the next level. -/
theorem two_good {w D B m : ℕ} (wp : 1 ≤ w) (dp : D ≤ 6) (hm : 0 < m)
    (big : 3900 < m.log2 + 1) (h : TwoGood (GoodW w D) B (m.log2 + 1) m) :
    GoodW (2 * w + 1) (D + 3) m := by
  obtain ⟨ℓ, L1, L2, lpos, l1, l2, room, sum, ok⟩ := h
  have ok1 : ∀ a ∈ L1, 0 < a ∧ GoodW w D a := fun a ha =>
    ⟨(ok a (by simp [ha])).1, (ok a (by simp [ha])).2.2⟩
  have ok2 : ∀ a ∈ L2, 0 < a ∧ GoodW w D a := fun a ha =>
    ⟨(ok a (by simp [ha])).1, (ok a (by simp [ha])).2.2⟩
  have t1 := list_term wp dp L1 l1 lpos room (by omega) ok1 big
  have t2 := list_term wp dp L2 l2 lpos room (by omega) ok2 big
  set E := ((D + 3) * (m.log2 + 1)) / 1000
  have ne : [L1.prod, L2.prod] ≠ [] := by simp
  have p := packetSum (E := E - 1) wp [L1.prod, L2.prod] ne (by
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact t1.2
    · exact t2.2)
  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, add_zero] at p
  rw [sum, Nat.sub_add_cancel t1.1] at p
  exact ⟨E, by unfold E; omega, by convert p using 1; omega⟩

/-- A sum of three products of good factors. -/
theorem three_good {w D B m : ℕ} (wp : 1 ≤ w) (dp : D ≤ 6) (hm : 0 < m)
    (big : 3900 < m.log2 + 1) (h : ThreeGood (GoodW w D) B (m.log2 + 1) m) :
    GoodW (3 * w + 2) (D + 3) m := by
  obtain ⟨ℓ, L1, L2, L3, lpos, l1, l2, l3, room, sum, ok⟩ := h
  have okL : ∀ L : List ℕ, (∀ a ∈ L, a ∈ L1 ++ L2 ++ L3) → ∀ a ∈ L, 0 < a ∧ GoodW w D a :=
    fun L sub a ha => ⟨(ok a (sub a ha)).1, (ok a (sub a ha)).2.2⟩
  have t1 := list_term wp dp L1 l1 lpos room (by omega)
    (okL L1 (fun a ha => by simp [ha])) big
  have t2 := list_term wp dp L2 l2 lpos room (by omega)
    (okL L2 (fun a ha => by simp [ha])) big
  have t3 := list_term wp dp L3 l3 lpos room (by omega)
    (okL L3 (fun a ha => by simp [ha])) big
  set E := ((D + 3) * (m.log2 + 1)) / 1000
  have ne : [L1.prod, L2.prod, L3.prod] ≠ [] := by simp
  have p := packetSum (E := E - 1) wp [L1.prod, L2.prod, L3.prod] ne (by
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact t1.2
    · exact t2.2
    · exact t3.2)
  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, add_zero] at p
  rw [← add_assoc, sum, Nat.sub_add_cancel t1.1] at p
  refine ⟨E, by unfold E; omega, ?_⟩
  convert p using 1; omega

theorem bits_of_mem {s m : ℕ} (hs : 1 ≤ s) (hm : m ∈ Ico (2 ^ (s - 1)) (2 ^ s)) :
    0 < m ∧ m.log2 + 1 = s := by
  rw [mem_Ico] at hm
  have hm0 : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos _) hm.1
  refine ⟨hm0, ?_⟩
  have h1 : s - 1 ≤ m.log2 := (Nat.le_log2 hm0.ne').mpr hm.1
  have h2 : m.log2 < s := (Nat.log2_lt hm0.ne').mpr hm.2
  omega

/-- One level of two.tex. -/
theorem level_step {w D Bp Bc : ℕ} (wp : 1 ≤ w) (dp : D ≤ 6) (two : TwoProducts Bp Bc)
    (few : FewW (GoodW w D) Bp) (base : ∀ m, 0 < m → m < 2 ^ min Bp 3900 → GoodW w D m)
    (base' : ∀ m, 0 < m → m < 2 ^ 3900 → GoodW (2 * w + 1) (D + 3) m) :
    FewW (GoodW (2 * w + 1) (D + 3)) Bc := by
  intro s hs1 hsB
  by_cases sm : s ≤ 3900
  · have : badG (GoodW (2 * w + 1) (D + 3)) s = ∅ := by
      rw [badG, filter_eq_empty_iff]
      intro m hm hbad
      obtain ⟨hm0, hb⟩ := bits_of_mem hs1 hm
      apply hbad (base' m hm0 ?_)
      have := (mem_Ico.mp hm).2
      exact this.trans_le (Nat.pow_le_pow_right (by norm_num) sm)
    rw [this, card_empty, zero_mul]; positivity
  have hcnt := two (GoodW w D) few base s (by omega) hsB
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) hcnt
  intro m hm
  rw [badG, mem_filter] at hm
  rw [mem_filter]
  refine ⟨hm.1, fun htg => hm.2 ?_⟩
  obtain ⟨hm0, hb⟩ := bits_of_mem hs1 hm.1
  rw [← hb] at htg
  exact two_good wp dp hm0 (by omega) htg

theorem base_good {B w w' D : ℕ} (le : w ≤ w') (p : ∀ n, 0 < n → n < 2 ^ B → PacketAt w n) :
    ∀ m, 0 < m → m < 2 ^ B → GoodW w' D m := fun m hm hl =>
  ⟨0, by simp, by simpa only [pow_zero, one_mul] using packetAt_widen le (p m hm hl)⟩

theorem few_of_all {G : ℕ → Prop} {B : ℕ} (h : ∀ m, 0 < m → m < 2 ^ B → G m) : FewW G B := by
  intro s hs hsB
  have : badG G s = ∅ := by
    rw [badG, filter_eq_empty_iff]
    intro m hm hbad
    obtain ⟨hm0, -⟩ := bits_of_mem hs hm
    exact hbad (h m hm0 ((mem_Ico.mp hm).2.trans_le (Nat.pow_le_pow_right (by norm_num) hsB)))
  rw [this, card_empty, zero_mul]; positivity

theorem cap_ge : 2 ^ 32000 ≤ Balanced.cap := by
  unfold Balanced.cap
  apply Nat.pow_le_pow_right (by norm_num)
  rw [Balanced.topIndex_eq]
  exact (show 32000 ≤ 2 ^ 15 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- Levels one to three. -/
theorem levels (base1391 : ∀ n, 0 < n → n < 2 ^ 1391 → PacketAt 141 n)
    (base3900 : ∀ n, 0 < n → n < 2 ^ 3900 → PacketAt 277 n)
    (t1 : TwoProducts 1391 (2 ^ 22)) (t2 : TwoProducts (2 ^ 22) (2 ^ 32000))
    (t3 : TwoProducts (2 ^ 32000) Balanced.cap) :
    FewW (GoodW 567 6) (2 ^ 32000) ∧ FewW (GoodW 1135 9) Balanced.cap := by
  have b0 : ∀ m, 0 < m → m < 2 ^ min 1391 3900 → GoodW 141 0 m := base_good le_rfl base1391
  have f0 : FewW (GoodW 141 0) 1391 := few_of_all (base_good le_rfl base1391)
  have f1 : FewW (GoodW 283 3) (2 ^ 22) :=
    level_step (by norm_num) (by norm_num) t1 f0 b0 (base_good (by norm_num) base3900)
  have m21 : min (2 ^ 22) 3900 = 3900 := by norm_num
  have m32 : min (2 ^ 32000) 3900 = 3900 :=
    Nat.min_eq_right ((show 3900 ≤ 2 ^ 12 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  have f2 : FewW (GoodW 567 6) (2 ^ 32000) :=
    level_step (by norm_num) (by norm_num) t2 f1 (by rw [m21]; exact base_good (by norm_num) base3900)
      (base_good (by norm_num) base3900)
  have f3 : FewW (GoodW 1135 9) Balanced.cap :=
    level_step (by norm_num) (by norm_num) t3 f2 (by rw [m32]; exact base_good (by norm_num) base3900)
      (base_good (by norm_num) base3900)
  exact ⟨f2, f3⟩

/-- `Golay.Few` from the base ranges and two.tex Sections 1-4 at three levels. -/
theorem golay_few (base1391 : ∀ n, 0 < n → n < 2 ^ 1391 → PacketAt 141 n)
    (base3900 : ∀ n, 0 < n → n < 2 ^ 3900 → PacketAt 277 n)
    (t1 : TwoProducts 1391 (2 ^ 22)) (t2 : TwoProducts (2 ^ 22) (2 ^ 32000))
    (t3 : TwoProducts (2 ^ 32000) Balanced.cap) : Golay.Few := by
  have f3 := (levels base1391 base3900 t1 t2 t3).2
  intro v hv1 hvc
  have := f3 v hv1 hvc
  have e : Two.badAt 1135 v = badG (GoodW 1135 9) v := by
    first | rfl | (ext m; simp [Two.badAt, badG, Two.GoodAt, GoodW])
  rw [e]; exact this

/-- `Golay.Weak` from the base ranges, two levels of two.tex and Section 5. -/
theorem golay_weak (base1391 : ∀ n, 0 < n → n < 2 ^ 1391 → PacketAt 141 n)
    (base3900 : ∀ n, 0 < n → n < 2 ^ 3900 → PacketAt 277 n)
    (t1 : TwoProducts 1391 (2 ^ 22)) (t2 : TwoProducts (2 ^ 22) (2 ^ 32000))
    (t3 : TwoProducts (2 ^ 32000) Balanced.cap)
    (three : ThreeProducts (2 ^ 32000) Balanced.cap) : Golay.Weak := by
  have f2 := (levels base1391 base3900 t1 t2 t3).1
  have m32 : min (2 ^ 32000) 3900 = 3900 :=
    Nat.min_eq_right ((show 3900 ≤ 2 ^ 12 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  have hb : ∀ m, 0 < m → m < 2 ^ min (2 ^ 32000) 3900 → GoodW 567 6 m := by
    rw [m32]; exact base_good (by norm_num) base3900
  intro n hn lim
  have nl : n.log2 + 1 ≤ Balanced.cap := (Nat.log2_lt hn.ne').mpr lim
  by_cases sm : n.log2 + 1 ≤ 3900
  · refine ⟨0, by simp, ?_⟩
    rw [pow_zero, one_mul]
    exact packetAt_widen (by norm_num) (base3900 n hn ((Nat.log2_lt hn.ne').mp sm))
  have g := three_good (w := 567) (D := 6) (by norm_num) (by norm_num) hn (by omega)
    (three (GoodW 567 6) f2 hb n hn (by omega) nl)
  exact g

end Young.Explicit.GolayLevels
