/- Source: claude-review-four, Young/Review/CMError.lean. -/
import WithBV.Four.CMReindex2

/-!
# The error term of (eq:class) from the mean square of (short)

`|sum_p λ(p) ∫_p^{p+1} E| <= (η/2) #P Λ^2 + (1/(2η)) ∫_X^{2X} E^2`, by
`λ|E| <= (η λ^2 + E^2/η)/2` on each unit interval.
-/

open Finset Filter Real MeasureTheory
namespace Young.Review
open scoped Classical

theorem unit_sub {X : ℝ} {p : ℕ} (hP : p ∈ Icc ⌈X⌉₊ ⌊1.01 * X⌋₊) (hX : 0 ≤ X) :
    Set.Icc (p:ℝ) (p+1) ⊆ Set.Icc X (2*X) ∧ X ≤ p ∧ (p:ℝ) + 1 ≤ 2 * X ∨ X < 100 := by
  by_cases h : X < 100
  · exact Or.inr h
  · left
    push_neg at h
    obtain ⟨h1, h2⟩ := mem_Icc.mp hP
    have p1 : X ≤ (p:ℝ) := Nat.ceil_le.mp h1
    have p2 : (p:ℝ) ≤ 1.01 * X := (Nat.le_floor_iff (by linarith)).mp h2
    refine ⟨fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩, p1, by linarith⟩

/-- Unit intervals at the `p` fit inside `[X, 2X]`. -/
theorem sum_unit_le {X : ℝ} (hX : 200 ≤ X) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc X (2*X)))
    (g0 : ∀ t ∈ Set.Icc X (2*X), 0 ≤ g t) (P : Finset ℕ) (hP : P ⊆ Icc ⌈X⌉₊ ⌊1.01*X⌋₊) :
    ∑ p ∈ P, ∫ s in (p:ℝ)..(p+1), g s ≤ ∫ t in X..(2*X), g t := by
  set a := ⌈X⌉₊
  set b := ⌊1.01*X⌋₊
  have a1 : X ≤ a := Nat.le_ceil X
  have a2 : (a:ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have b1 : (b:ℝ) ≤ 1.01 * X := Nat.floor_le (by linarith)
  have b2 : 1.01 * X < b + 1 := Nat.lt_floor_add_one _
  have hab : a ≤ b := by have : (a:ℝ) ≤ b := by linarith
                         exact_mod_cast this
  have sub : ∀ n ∈ Icc a b, Set.Icc (n:ℝ) (n+1) ⊆ Set.Icc X (2*X) := by
    intro n hn s hs
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    have : (a:ℝ) ≤ n := by exact_mod_cast h1
    have : (n:ℝ) ≤ b := by exact_mod_cast h2
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ii : ∀ x y : ℝ, X ≤ x → x ≤ y → y ≤ 2*X → IntervalIntegrable g volume x y := by
    intro x y hx hxy hy
    refine ContinuousOn.intervalIntegrable (hg.mono ?_)
    rw [Set.uIcc_of_le hxy]
    exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have nn : ∀ n ∈ Icc a b, 0 ≤ ∫ s in (n:ℝ)..(n+1), g s := fun n hn =>
    intervalIntegral.integral_nonneg (by linarith) fun s hs => g0 s (sub n hn hs)
  calc ∑ p ∈ P, ∫ s in (p:ℝ)..(p+1), g s ≤ ∑ n ∈ Icc a b, ∫ s in (n:ℝ)..(n+1), g s :=
        sum_le_sum_of_subset_of_nonneg hP fun n hn _ => nn n hn
    _ = ∑ k ∈ range (b + 1 - a), ∫ s in ((a:ℝ) + k)..((a:ℝ) + (k+1:ℕ)), g s := by
        rw [show Icc a b = Ico a (b+1) by ext n; simp only [mem_Icc, mem_Ico]; omega,
          sum_Ico_eq_sum_range]
        refine sum_congr rfl fun k _ => ?_
        push_cast; ring_nf
    _ = ∫ s in ((a:ℝ) + (0:ℕ))..((a:ℝ) + (b + 1 - a : ℕ)), g s := by
        refine intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (a:ℝ) + k)
          (fun k hk => ii _ _ (by push_cast; nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]) (by push_cast; linarith) ?_)
        have : k + 1 ≤ b + 1 - a := hk
        have : ((k + 1 : ℕ) : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this ⊢
        linarith
    _ ≤ ∫ t in X..(2*X), g t := by
        have e : ((a:ℝ) + (b + 1 - a : ℕ)) = b + 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [Nat.cast_zero, add_zero, e]
        refine intervalIntegral.integral_mono_interval a1 (by linarith) (by linarith) ?_
          (ii X (2*X) le_rfl (by linarith) le_rfl)
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
        intro t ht
        exact g0 t ⟨ht.1.le, ht.2⟩

/-- The error of (eq:class) by AM-GM on unit intervals. -/
theorem err_amgm {X Λ η : ℝ} (hX : 200 ≤ X) (hη : 0 < η) (E : ℝ → ℝ)
    (hE : ContinuousOn E (Set.Icc X (2*X))) (P : Finset ℕ) (hP : P ⊆ Icc ⌈X⌉₊ ⌊1.01*X⌋₊)
    (hl : ∀ p ∈ P, lam p ≤ Λ) :
    |∑ p ∈ P, lam p * ∫ s in (p:ℝ)..(p+1), E s| ≤
      η / 2 * P.card * Λ ^ 2 + 1 / (2 * η) * ∫ t in X..(2*X), E t ^ 2 := by
  have E2 : ContinuousOn (fun t => E t ^ 2) (Set.Icc X (2*X)) := hE.pow 2
  have unit : ∀ p ∈ P, Set.Icc (p:ℝ) (p+1) ⊆ Set.Icc X (2*X) := by
    intro p hp
    rcases unit_sub (hP hp) (by linarith) with h | h
    · exact h.1
    · exact absurd h (by linarith)
  have each : ∀ p ∈ P, |lam p * ∫ s in (p:ℝ)..(p+1), E s| ≤
      η / 2 * Λ ^ 2 + 1 / (2 * η) * ∫ s in (p:ℝ)..(p+1), E s ^ 2 := by
    intro p hp
    have l0 := lam_nonneg p
    have lΛ := hl p hp
    have cE : ContinuousOn E (Set.uIcc (p:ℝ) (p+1)) := by
      rw [Set.uIcc_of_le (by linarith)]; exact hE.mono (unit p hp)
    have iE : IntervalIntegrable E volume (p:ℝ) (p+1) := cE.intervalIntegrable
    have iA : IntervalIntegrable (fun s => |E s|) volume (p:ℝ) (p+1) := cE.abs.intervalIntegrable
    have i2 : IntervalIntegrable (fun s => E s ^ 2) volume (p:ℝ) (p+1) :=
      (cE.pow 2).intervalIntegrable
    rw [abs_mul, abs_of_nonneg l0]
    calc lam p * |∫ s in (p:ℝ)..(p+1), E s| ≤ lam p * ∫ s in (p:ℝ)..(p+1), |E s| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by linarith)) l0
      _ = ∫ s in (p:ℝ)..(p+1), lam p * |E s| := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ s in (p:ℝ)..(p+1), (η / 2 * lam p ^ 2 + 1 / (2 * η) * E s ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) (iA.const_mul _)
            ((intervalIntegrable_const).add (i2.const_mul _)) (fun s _ => ?_)
          have : 0 ≤ (η * lam p - |E s|) ^ 2 / η := by positivity
          have e : (η * lam p - |E s|) ^ 2 / η =
              η * lam p ^ 2 + E s ^ 2 / η - 2 * (lam p * |E s|) := by
            have : |E s| ^ 2 = E s ^ 2 := sq_abs _
            field_simp; nlinarith [this]
          have : 1 / (2 * η) * E s ^ 2 = E s ^ 2 / η / 2 := by field_simp
          nlinarith
      _ = η / 2 * lam p ^ 2 + 1 / (2 * η) * ∫ s in (p:ℝ)..(p+1), E s ^ 2 := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (i2.const_mul _),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
          simp
      _ ≤ _ := by
          gcongr
  have s2 := sum_unit_le hX (fun t => E t ^ 2) E2 (fun t _ => sq_nonneg _) P hP
  calc |∑ p ∈ P, lam p * ∫ s in (p:ℝ)..(p+1), E s|
      ≤ ∑ p ∈ P, |lam p * ∫ s in (p:ℝ)..(p+1), E s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, (η / 2 * Λ ^ 2 + 1 / (2 * η) * ∫ s in (p:ℝ)..(p+1), E s ^ 2) :=
        sum_le_sum each
    _ = η / 2 * P.card * Λ ^ 2 + 1 / (2 * η) * ∑ p ∈ P, ∫ s in (p:ℝ)..(p+1), E s ^ 2 := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
    _ ≤ _ := by gcongr

/-- `∫_X^{2X} E^2 <= 2X ∫_{[X, 2X]} E^2/t`. -/
theorem sq_le_weighted {X : ℝ} (hX : 0 < X) (E : ℝ → ℝ) (hE : ContinuousOn E (Set.Icc X (2*X))) :
    ∫ t in X..(2*X), E t ^ 2 ≤ 2 * X * ∫ t in Set.Icc X (2*X), E t ^ 2 / t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_const_mul]
  have cE : ContinuousOn E (Set.uIcc X (2*X)) := by rw [Set.uIcc_of_le (by linarith)]; exact hE
  refine intervalIntegral.integral_mono_on (by linarith) (cE.pow 2).intervalIntegrable ?_ ?_
  · refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ((cE.pow 2).div continuousOn_id ?_)
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact ne_of_gt (by linarith [ht.1])
  · intro t ht
    have t0 : 0 < t := by linarith [ht.1]
    rw [mul_div_assoc', le_div_iff₀ t0]
    have := sq_nonneg (E t)
    nlinarith [ht.2]

end Young.Review
