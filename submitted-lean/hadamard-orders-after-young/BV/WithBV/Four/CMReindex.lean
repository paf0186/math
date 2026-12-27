/- Source: claude-review-four, Young/Review/CMReindex.lean. -/
import WithBV.Four.CMPrimeL
import WithBV.Four.RepAssembly

/-!
# From triples `(L, v, q)` to primes `p` (four-density.tex Sec 5)

For fixed `L, q`, the map `v ↦ p = (q-1)L + 2v - 1` is a bijection between
the `v` of positive mass and the `p` in the window and class with positive
mass: where the kernel is nonzero, `v` is automatically in range
(`v_range`) and `v = 1 mod 4` follows from the classes modulo 8.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- The `p` window and class. -/
noncomputable def Pset (X : ℝ) (T : Finset ℕ) (c3 : (l : T) → ZMod l) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊1.01 * X⌋₊).filter (fun p => p % 8 = 5 ∧ ∀ l : T, (p : ZMod l) = c3 l)

theorem exists_kern_ne {X : ℝ} {L q p : ℕ} (h : ∫ s in (p:ℝ)..(p+1), kern X L q s ≠ 0) :
    ∃ s, (p:ℝ) ≤ s ∧ s ≤ p + 1 ∧ kern X L q s ≠ 0 := by
  by_contra hne
  push_neg at hne
  apply h
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun s hs => ?_)]
  · simp
  · rw [Set.uIcc_of_le (by linarith)] at hs
    exact hne s hs.1 hs.2

theorem mem_Ls8 {Y : ℝ} {L : ℕ} (h : L ∈ Ls8 Y) :
    L ≤ ⌊8*Y⌋₊ ∧ 7*Y ≤ L ∧ (L:ℝ) ≤ 7.01*Y ∧ L % 8 = 2 := by
  obtain ⟨h1, h2⟩ := mem_filter.mp h
  obtain ⟨h3, h4, h5, -⟩ := mem_filter.mp h1
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp h3), h4, h5, h2⟩

theorem mem_Q8 {Q : ℝ} {q : ℕ} (h : q ∈ Q8 Q) :
    q ≤ ⌊Q⌋₊ ∧ Q/10 ≤ q ∧ (q:ℝ) ≤ Q/3 ∧ q % 8 = 3 := by
  obtain ⟨h1, h2⟩ := mem_filter.mp h
  obtain ⟨h3, h4, h5, -⟩ := mem_filter.mp h1
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp h3), h4, h5, h2⟩

set_option maxHeartbeats 1000000 in
/-- For fixed `L, q`, the sum over `v` is the sum over `p`. -/
theorem v_sum {X : ℝ} (hY : 10 ≤ Yof X) (hQ : 1000 ≤ X / Yof X) (hX : 500 ≤ X)
    (T : Finset ℕ) (c3 : (l : T) → ZMod l) {L q : ℕ} (hL : L ∈ Ls8 (Yof X))
    (hq : q ∈ Q8 (X / Yof X)) :
    ∑ v ∈ Vs4 (Yof X), (if pval (L, v, q) ∈ pwin X (Yof X) (X / Yof X) ∧
        ∀ l : T, ((pval (L, v, q) : ℕ) : ZMod l) = c3 l then sig X (L, v, q) else 0) =
      ∑ p ∈ Pset X T c3, lam (L-1) * lam q * lam p * ∫ s in (p:ℝ)..(p+1), kern X L q s := by
  set Y := Yof X
  set Q := X / Y
  obtain ⟨L8, L1, L2, Lm⟩ := mem_Ls8 hL
  obtain ⟨q8, q1, q2, qm⟩ := mem_Q8 hq
  have Y0 : 0 < Y := by linarith
  have qpos : 0 < q := by omega
  have Lpos : 0 < L := by omega
  have hv : ∀ v ∈ Vs4 Y, 1 ≤ v ∧ v ≤ L := by
    intro v hv
    obtain ⟨h1, -⟩ := mem_filter.mp hv
    obtain ⟨-, h4, h5, -⟩ := mem_filter.mp h1
    constructor
    · have : (1:ℝ) ≤ v := by linarith
      exact_mod_cast this
    · have : (v:ℝ) ≤ L := by linarith
      exact_mod_cast this
  refine sum_bij_ne_zero (fun v _ _ => pval (L, v, q)) ?_ ?_ ?_ ?_
  · -- lands in the window and class
    intro v hvs hne
    have hc : pval (L, v, q) ∈ pwin X Y Q ∧ ∀ l : T, ((pval (L, v, q) : ℕ) : ZMod l) = c3 l := by
      by_contra h; exact hne (if_neg h)
    obtain ⟨hw, hcl⟩ := hc
    obtain ⟨-, w1, w2, w3⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr w1, Nat.le_floor w2⟩, w3, hcl⟩
  · -- injective
    intro v1 h1 _ v2 h2 _ he
    have e1 := pval_int (hv v1 h1).2 (hv v1 h1).1 qpos
    have e2 := pval_int (hv v2 h2).2 (hv v2 h2).1 qpos
    rw [he] at e1
    have : (v1:ℤ) = v2 := by linarith
    exact_mod_cast this
  · -- every `p` of positive mass comes from some `v`
    intro p hp hg
    obtain ⟨hpI, hp8, hpc⟩ := mem_filter.mp hp
    obtain ⟨pI1, pI2⟩ := mem_Icc.mp hpI
    have p1 : X ≤ (p:ℝ) := (Nat.ceil_le.mp pI1)
    have p2 : (p:ℝ) ≤ 1.01 * X := (Nat.le_floor_iff (by linarith)).mp pI2
    have hI : ∫ s in (p:ℝ)..(p+1), kern X L q s ≠ 0 := right_ne_zero_of_mul hg
    obtain ⟨s, hs1, hs2, hk⟩ := exists_kern_ne hI
    have hφ : (pB : ℝ → ℝ) (X / Y * log (L * q / s)) ≠ 0 := right_ne_zero_of_mul hk
    obtain ⟨r1, r2⟩ := v_range hY hQ hX L1 L2 qpos p1 p2 hs1 hs2 hφ
    -- `w = p + 1 + L - Lq` is `2 mod 8`
    set w : ℤ := (p:ℤ) + 1 + L - L * q with hw
    have wr : (w:ℝ) = p + 1 + L - L * q := by simp only [w]; push_cast; ring
    have Lq8 : (L * q) % 8 = 6 := by rw [Nat.mul_mod, Lm, qm]
    have w8 : w % 8 = 2 := by
      have : ((L * q : ℕ) : ℤ) % 8 = 6 := by exact_mod_cast Lq8
      simp only [w]; push_cast at this ⊢; omega
    have w0 : 0 < w := by
      have : (0:ℝ) < w := by rw [wr]; linarith
      exact_mod_cast this
    set v : ℕ := (w / 2).toNat with hvdef
    have v2 : 2 * (v:ℤ) = w := by
      simp only [v]; rw [Int.toNat_of_nonneg (by omega)]; omega
    have v4 : v % 4 = 1 := by
      have : (v:ℤ) % 4 = 1 := by omega
      omega
    have vr : 2 * (v:ℝ) = p + 1 + L - L * q := by rw [← wr]; exact_mod_cast v2
    have vY1 : 5 * Y ≤ v := by linarith
    have vY2 : (v:ℝ) ≤ 5.2 * Y := by linarith
    have vmem : v ∈ Vs4 Y := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (by linarith))), vY1, vY2, by omega⟩, v4⟩
    have vL : v ≤ L ∧ 1 ≤ v := hv v vmem |>.symm
    have pv : pval (L, v, q) = p := by
      have := pval_int vL.1 vL.2 qpos
      have : ((pval (L, v, q) : ℕ) : ℤ) = p := by rw [this]; linarith
      exact_mod_cast this
    have mem8 : (L, v, q) ∈ params8 Y Q := by
      rw [params8_eq]; exact mem_product.mpr ⟨hL, mem_product.mpr ⟨vmem, hq⟩⟩
    have cond : pval (L, v, q) ∈ pwin X Y Q ∧
        ∀ l : T, ((pval (L, v, q) : ℕ) : ZMod l) = c3 l := by
      rw [pv]
      refine ⟨mem_filter.mpr ⟨?_, p1, p2, hp8⟩, hpc⟩
      rw [← pv]; exact mem_image_of_mem _ mem8
    refine ⟨v, vmem, ?_, pv⟩
    rw [if_pos cond]
    unfold sig
    simp only [pv]
    intro h0
    apply hg
    rw [← h0]; ring
  · intro v hvs hne
    have hc : pval (L, v, q) ∈ pwin X Y Q ∧ ∀ l : T, ((pval (L, v, q) : ℕ) : ZMod l) = c3 l := by
      by_contra h; exact hne (if_neg h)
    rw [if_pos hc]
    unfold sig
    simp only
    ring

end Young.Review
