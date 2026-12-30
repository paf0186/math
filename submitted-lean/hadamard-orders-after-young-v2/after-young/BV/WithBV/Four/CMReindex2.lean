/- Source: claude-review-four, Young/Review/CMReindex2.lean. -/
import WithBV.Four.CMReindex

/-!
# The class mass as `sum_p λ(p) ∫_p^{p+1} S(t) dt`
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- The class mass of (eq:class). -/
noncomputable def classSum (X : ℝ) (T : Finset ℕ) (c : (l : T) → ZMod l × ZMod l × ZMod l) : ℝ :=
  ∑ t ∈ (omega X).filter (fun t => ∀ l : T, res l t = c l), sig X t

/-- The per-`(L, q)` mass. -/
noncomputable def Gq (X : ℝ) (T : Finset ℕ) (c3 : (l : T) → ZMod l) (L q : ℕ) : ℝ :=
  ∑ p ∈ Pset X T c3, lam (L-1) * lam q * lam p * ∫ s in (p:ℝ)..(p+1), kern X L q s

theorem res_iff (l : ℕ) (t : ℕ × ℕ × ℕ) (c : ZMod l × ZMod l × ZMod l) :
    res l t = c ↔ ((t.1 : ZMod l) = c.1 ∧ (t.2.2 : ZMod l) = c.2.1) ∧
      ((pval t : ℕ) : ZMod l) = c.2.2 := by
  unfold res
  simp only [Prod.ext_iff]
  tauto

theorem lhs_eq {X : ℝ} (hY : 10 ≤ Yof X) (hQ : 1000 ≤ X / Yof X) (hX : 500 ≤ X)
    (T : Finset ℕ) (c : (l : T) → ZMod l × ZMod l × ZMod l) :
    classSum X T c = ∑ L ∈ Ls8 (Yof X), ∑ q ∈ Q8 (X / Yof X),
      (if (∀ l : T, (L : ZMod l) = (c l).1) ∧ (∀ l : T, (q : ZMod l) = (c l).2.1) then
        Gq X T (fun l => (c l).2.2) L q else 0) := by
  unfold classSum omega
  rw [filter_filter, sum_filter, params8_eq, sum_product]
  refine sum_congr rfl fun L hL => ?_
  rw [sum_product, sum_comm]
  refine sum_congr rfl fun q hq => ?_
  by_cases hcl : (∀ l : T, (L : ZMod l) = (c l).1) ∧ (∀ l : T, (q : ZMod l) = (c l).2.1)
  · rw [if_pos hcl, Gq, ← v_sum hY hQ hX T (fun l => (c l).2.2) hL hq]
    refine sum_congr rfl fun v _ => ?_
    have e : (pval (L, v, q) ∈ pwin X (Yof X) (X / Yof X) ∧ ∀ l : T, res l (L, v, q) = c l) ↔
        (pval (L, v, q) ∈ pwin X (Yof X) (X / Yof X) ∧
          ∀ l : T, ((pval (L, v, q) : ℕ) : ZMod l) = (c l).2.2) := by
      apply and_congr_right; intro _
      constructor
      · intro h l; exact ((res_iff l _ _).mp (h l)).2
      · intro h l; exact (res_iff l _ _).mpr ⟨⟨hcl.1 l, hcl.2 l⟩, h l⟩
    simp only [e]
  · rw [if_neg hcl]
    refine sum_eq_zero fun v _ => if_neg ?_
    rintro ⟨-, h⟩
    apply hcl
    exact ⟨fun l => ((res_iff l _ _).mp (h l)).1.1, fun l => ((res_iff l _ _).mp (h l)).1.2⟩

theorem kern_integrable (X : ℝ) (L q p : ℕ) (hp : 1 ≤ p) :
    IntervalIntegrable (kern X L q) MeasureTheory.volume (p:ℝ) (p+1) := by
  refine ContinuousOn.intervalIntegrable ((kern_cont X L q).mono ?_)
  intro s hs
  rw [Set.uIcc_of_le (by linarith)] at hs
  have : (1:ℝ) ≤ p := by exact_mod_cast hp
  exact zero_lt_one.trans_le (this.trans hs.1)

/-- `∫_p^{p+1} S = sum_{L, q} a_L λ(q) ∫_p^{p+1} kern`. -/
theorem int_Sk (X : ℝ) (N r : ℕ) (a : ℕ → ℝ) (p : ℕ) (hp : 1 ≤ p) :
    ∫ s in (p:ℝ)..(p+1), Sk bB pB X N r a s =
      ∑ L ∈ range (⌊7.1 * Yof X⌋₊ + 1),
        ∑ q ∈ (range (⌊X / Yof X / 3⌋₊ + 1)).filter (fun q => q % N = r % N),
          a L * lam q * ∫ s in (p:ℝ)..(p+1), kern X L q s := by
  unfold Sk
  rw [intervalIntegral.integral_finsetSum (fun L _ => ?_)]
  · refine sum_congr rfl fun L _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun q _ => ?_)]
    · refine sum_congr rfl fun q _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext s; unfold kern; ring
    · have := (kern_integrable X L q p hp).const_mul (a L * lam q)
      refine this.congr ?_
      intro s _; simp only [kern]; ring
  · apply ContinuousOn.intervalIntegrable
    have sub : Set.uIcc (p:ℝ) (p+1) ⊆ Set.Ioi 0 := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      have : (1:ℝ) ≤ p := by exact_mod_cast hp
      exact zero_lt_one.trans_le (this.trans hs.1)
    refine (continuousOn_finsetSum _ (fun q _ => ?_)).mono sub
    refine (continuousOn_const.mul (kern_cont X L q) (s := Set.Ioi 0)
      (f := fun _ => a L * lam q)).congr (fun s _ => ?_)
    show _ = a L * lam q * kern X L q s
    unfold kern; ring

theorem q_restrict {X : ℝ} (hQ : 1000 ≤ X / Yof X) (T : Finset ℕ) (c2 c3 : (l : T) → ZMod l)
    (N rq : ℕ) (hrq : ∀ n : ℕ, n % N = rq % N ↔ (n % 8 = 3 ∧ ∀ l : T, (n : ZMod l) = c2 l))
    (L : ℕ) :
    ∑ q ∈ (range (⌊X / Yof X / 3⌋₊ + 1)).filter (fun q => q % N = rq % N), Gq X T c3 L q =
      ∑ q ∈ Q8 (X / Yof X), (if (∀ l : T, (q : ZMod l) = c2 l) then Gq X T c3 L q else 0) := by
  set Q := X / Yof X
  rw [← sum_filter]
  symm
  apply sum_subset
  · intro q hq
    obtain ⟨hq8, hcl⟩ := mem_filter.mp hq
    obtain ⟨-, -, q2, qm⟩ := mem_Q8 hq8
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor q2)),
      (hrq q).mpr ⟨qm, hcl⟩⟩
  · intro q hq hnot
    obtain ⟨hr, hc⟩ := mem_filter.mp hq
    obtain ⟨qm, hcl⟩ := (hrq q).mp hc
    have q3 : (q:ℝ) ≤ Q / 3 := by
      have := Nat.lt_succ_iff.mp (mem_range.mp hr)
      exact (Nat.le_floor_iff (by positivity)).mp this
    have small : (q:ℝ) < Q / 10 := by
      by_contra hge
      push_neg at hge
      apply hnot
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (by linarith))), hge, q3, by omega⟩, qm⟩, hcl⟩
    unfold Gq
    refine sum_eq_zero fun p _ => ?_
    have : ∫ s in (p:ℝ)..(p+1), kern X L q s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun s _ => ?_)]
      · simp
      · show kern X L q s = 0
        unfold kern
        have : (bB : ℝ → ℝ) (q / Q) = 0 := by
          by_contra h
          have := (bB_supp h).1
          rw [lt_div_iff₀ (by linarith)] at this
          linarith
        rw [this, zero_mul]
    rw [this, mul_zero]

theorem rhs_eq {X : ℝ} (hQ : 1000 ≤ X / Yof X) (hX : 1 ≤ X)
    (T : Finset ℕ) (c : (l : T) → ZMod l × ZMod l × ZMod l)
    (N rq : ℕ) (hrq : ∀ n : ℕ, n % N = rq % N ↔ (n % 8 = 3 ∧ ∀ l : T, (n : ZMod l) = (c l).2.1))
    (a : ℕ → ℝ) (ha : ∀ L, a L = if (L ∈ Ls8 (Yof X) ∧ ∀ l : T, (L : ZMod l) = (c l).1)
      then lam (L-1) else 0) :
    ∑ p ∈ Pset X T (fun l => (c l).2.2), lam p * ∫ s in (p:ℝ)..(p+1), Sk bB pB X N rq a s =
      ∑ L ∈ Ls8 (Yof X), ∑ q ∈ Q8 (X / Yof X),
        (if (∀ l : T, (L : ZMod l) = (c l).1) ∧ (∀ l : T, (q : ZMod l) = (c l).2.1) then
          Gq X T (fun l => (c l).2.2) L q else 0) := by
  set c3 : (l : T) → ZMod l := fun l => (c l).2.2
  set RL := range (⌊7.1 * Yof X⌋₊ + 1)
  set RQ := (range (⌊X / Yof X / 3⌋₊ + 1)).filter (fun q => q % N = rq % N)
  have p1 : ∀ p ∈ Pset X T c3, 1 ≤ p := by
    intro p hp
    have := (mem_Icc.mp (mem_filter.mp hp).1).1
    have : (1:ℝ) ≤ ⌈X⌉₊ := le_trans hX (Nat.le_ceil X)
    have : 1 ≤ ⌈X⌉₊ := by exact_mod_cast this
    omega
  calc _ = ∑ p ∈ Pset X T c3, ∑ L ∈ RL, ∑ q ∈ RQ,
        a L * lam q * lam p * ∫ s in (p:ℝ)..(p+1), kern X L q s := by
        refine sum_congr rfl fun p hp => ?_
        rw [int_Sk X N rq a p (p1 p hp), mul_sum]
        refine sum_congr rfl fun L _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun q _ => by ring
    _ = ∑ L ∈ RL, ∑ q ∈ RQ, ∑ p ∈ Pset X T c3,
        a L * lam q * lam p * ∫ s in (p:ℝ)..(p+1), kern X L q s := by
        rw [sum_comm]
        exact sum_congr rfl fun L _ => sum_comm
    _ = ∑ L ∈ RL, (if (L ∈ Ls8 (Yof X) ∧ ∀ l : T, (L : ZMod l) = (c l).1) then
          ∑ q ∈ RQ, Gq X T c3 L q else 0) := by
        refine sum_congr rfl fun L _ => ?_
        rw [ha L]
        split_ifs
        · rfl
        · simp
    _ = ∑ L ∈ Ls8 (Yof X), (if (∀ l : T, (L : ZMod l) = (c l).1) then
          ∑ q ∈ RQ, Gq X T c3 L q else 0) := by
        rw [← sum_filter, ← sum_filter]
        congr 1
        ext L
        simp only [mem_filter, RL, mem_range]
        constructor
        · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨Nat.lt_succ_of_le ?_, h1, h2⟩
          obtain ⟨-, L1, L2, -⟩ := mem_Ls8 h1
          exact Nat.le_floor (by
            have : (0:ℝ) ≤ Yof X := (Yof_pos X).le
            linarith)
    _ = _ := by
        refine sum_congr rfl fun L _ => ?_
        rw [q_restrict hQ T (fun l => (c l).2.1) c3 N rq hrq L]
        split_ifs with h1
        · refine sum_congr rfl fun q _ => ?_
          by_cases h2 : ∀ l : T, (q : ZMod l) = (c l).2.1
          · rw [if_pos h2, if_pos ⟨h1, h2⟩]
          · rw [if_neg h2, if_neg (fun h => h2 h.2)]
        · exact (sum_eq_zero fun q _ => if_neg (fun h => h1 h.1)).symm

end Young.Review
