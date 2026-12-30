/- Source: claude-review-four, Young/Review/FourFirst.lean. -/
import WithBV.Four.FourAssembly
import Mathlib.NumberTheory.Primorial

/-!
# The first moment from the replacement and model estimates

four-density.tex Section 1 reduces `sum_n T(n) >> XY` to (replace), a
mean square bound for `F_A - F_{A_z}` over all `p`, and (model), a lower
bound for `sum lambda(p) F_{A_z}(p)` over `X <= p <= 1.01X`, `p = 5 mod 8`,
with `z = (log X)^12`. The Chebyshev bound it uses is proved here from
`primorial_le_four_pow`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- The stronger congruences `L = 2 mod 8`, `q = 3 mod 8`, `v = 1 mod 4`. -/
def Strong (t : ℕ × ℕ × ℕ) : Prop := t.1 % 8 = 2 ∧ t.2.2 % 8 = 3 ∧ t.2.1 % 4 = 1

noncomputable def params8 (Y Q : ℝ) : Finset (ℕ × ℕ × ℕ) := (params Y Q).filter Strong

/-- `p = (q-1)L + 2v - 1 = n - u - 1`. -/
def pval (t : ℕ × ℕ × ℕ) : ℕ := key t - (t.1 - t.2.1) - 1

/-- `C_z(m) = prod_{l <= z} (1-1/l)^{-1} 1_{l does not divide m}`. -/
noncomputable def Cz (z : ℝ) (m : ℕ) : ℝ :=
  ∏ l ∈ (range (⌊z⌋₊+1)).filter Nat.Prime, if l ∣ m then 0 else (1 - 1/(l:ℝ))⁻¹

/-- `A(L,v) = lambda(2v-1) lambda(2L-2v-1)`. -/
noncomputable def A (t : ℕ × ℕ × ℕ) : ℝ := lam (2*t.2.1-1) * lam (2*t.1-2*t.2.1-1)

/-- `A_z(L,v) = C_z(2v-1) C_z(2L-2v-1)`. -/
noncomputable def Az (z : ℝ) (t : ℕ × ℕ × ℕ) : ℝ := Cz z (2*t.2.1-1) * Cz z (2*t.1-2*t.2.1-1)

/-- `F_f(p) = sum_{(q-1)L+2v-1=p} lambda(q) lambda(L-1) f(L,v)`. -/
noncomputable def F (f : ℕ × ℕ × ℕ → ℝ) (Y Q : ℝ) (p : ℕ) : ℝ :=
  ∑ t ∈ (params8 Y Q).filter (fun t => pval t = p), lam (t.1-1) * lam t.2.2 * f t

noncomputable def pset (Y Q : ℝ) : Finset ℕ := (params8 Y Q).image pval

noncomputable def pwin (X Y Q : ℝ) : Finset ℕ :=
  (pset Y Q).filter fun p => X ≤ p ∧ (p:ℝ) ≤ 1.01*X ∧ p % 8 = 5

/-- (replace) in four-density.tex, summed over every `p` that occurs. -/
def Replace : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∑ p ∈ pset (Yof X) (X/Yof X),
      (F A (Yof X) (X/Yof X) p - F (Az (log X ^ 12)) (Yof X) (X/Yof X) p)^2 ≤
        C*X*Yof X^2/log X^3

/-- (model) in four-density.tex. -/
def Model : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℝ in atTop,
    a*X*Yof X ≤ ∑ p ∈ pwin X (Yof X) (X/Yof X),
      lam p * F (Az (log X ^ 12)) (Yof X) (X/Yof X) p

theorem theta_le (n : ℕ) : ∑ p ∈ (range (n+1)).filter Nat.Prime, log (p:ℝ) ≤ n * log 4 := by
  rw [← log_prod (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
  have h : ((∏ p ∈ (range (n+1)).filter Nat.Prime, (p:ℝ))) = ((primorial n : ℕ) : ℝ) := by
    simp [primorial]
  rw [h, ← log_pow]
  apply log_le_log (by exact_mod_cast primorial_pos n)
  exact_mod_cast primorial_le_four_pow n

/-- Chebyshev: `sum_{p in W} lambda(p)^2 <= log n * n log 4` for `W` below `n`. -/
theorem lam_sq_sum (W : Finset ℕ) (n : ℕ) (hW : ∀ p ∈ W, p ≤ n) :
    ∑ p ∈ W, lam p ^ 2 ≤ log n * (n * log 4) := by
  have each (p) (hp : p ∈ W) : lam p ^ 2 ≤ log n * lam p := by
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (lam_nonneg p)
    unfold lam
    split
    · exact log_le_log (by exact_mod_cast (‹p.Prime›).pos) (by exact_mod_cast hW p hp)
    · by_cases hn : n = 0
      · subst hn; simp
      · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have hl : ∑ p ∈ W, lam p ≤ n * log 4 := by
    calc ∑ p ∈ W, lam p = ∑ p ∈ W.filter Nat.Prime, log (p:ℝ) := by
          rw [sum_filter]; exact sum_congr rfl fun p _ => by unfold lam; split <;> rfl
      _ ≤ ∑ p ∈ (range (n+1)).filter Nat.Prime, log (p:ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨h1, h2⟩ := mem_filter.mp hp
            exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hW p h1)), h2⟩
          · intro p hp _
            exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
      _ ≤ _ := theta_le n
  have ln : 0 ≤ log (n:ℝ) := by
    by_cases hn : n = 0
    · subst hn; simp
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  calc ∑ p ∈ W, lam p ^ 2 ≤ ∑ p ∈ W, log n * lam p := sum_le_sum each
    _ = log n * ∑ p ∈ W, lam p := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hl ln

/-- The window part of the first moment is part of `sum_t weight t`. -/
theorem window_le (X Y Q : ℝ) :
    ∑ p ∈ pwin X Y Q, lam p * F A Y Q p ≤ ∑ t ∈ params Y Q, weight t := by
  have e : ∑ p ∈ pwin X Y Q, lam p * F A Y Q p =
      ∑ t ∈ (params8 Y Q).filter (fun t => pval t ∈ pwin X Y Q), weight t := by
    simp_rw [F, mul_sum]
    rw [sum_filter, ← sum_fiberwise_of_maps_to (g := pval) (s := params8 Y Q)
      (t := pset Y Q) (fun t ht => mem_image_of_mem pval ht)]
    rw [← sum_filter_add_sum_filter_not (pset Y Q) (· ∈ pwin X Y Q)]
    have z : ∑ p ∈ (pset Y Q).filter (· ∉ pwin X Y Q),
        ∑ t ∈ (params8 Y Q).filter (fun t => pval t = p),
          (if pval t ∈ pwin X Y Q then weight t else 0) = 0 := by
      refine sum_eq_zero fun p hp => sum_eq_zero fun t ht => ?_
      rw [(mem_filter.mp ht).2, if_neg (mem_filter.mp hp).2]
    have hf : (pset Y Q).filter (· ∈ pwin X Y Q) = pwin X Y Q := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
    rw [z, add_zero, hf]
    refine sum_congr rfl fun p hp => sum_congr rfl fun t ht => ?_
    have e := (mem_filter.mp ht).2
    rw [if_pos (e ▸ hp), ← e]
    unfold weight A pval
    ring
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans (filter_subset _ _)) fun t _ _ => weight_nonneg t

/-- One scale: the model minus the Cauchy-Schwarz cost of replacement. -/
theorem first_at {X Y Q z a E : ℝ} (ha : 0 < a) (hX : 0 < X) (hY : 0 < Y)
    (model : a*X*Y ≤ ∑ p ∈ pwin X Y Q, lam p * F (Az z) Y Q p)
    (cost : (∑ p ∈ pwin X Y Q, lam p ^ 2) *
      ∑ p ∈ pwin X Y Q, (F A Y Q p - F (Az z) Y Q p)^2 ≤ E)
    (small : E ≤ (a/2*X*Y)^2) :
    a/2*X*Y ≤ ∑ t ∈ params Y Q, weight t := by
  have cs := sum_mul_sq_le_sq_mul_sq (pwin X Y Q) lam
    (fun p => F (Az z) Y Q p - F A Y Q p)
  have sq : ∀ p, (F (Az z) Y Q p - F A Y Q p)^2 = (F A Y Q p - F (Az z) Y Q p)^2 :=
    fun p => by ring
  simp_rw [sq] at cs
  have diff : ∑ p ∈ pwin X Y Q, lam p * (F (Az z) Y Q p - F A Y Q p) =
      ∑ p ∈ pwin X Y Q, lam p * F (Az z) Y Q p - ∑ p ∈ pwin X Y Q, lam p * F A Y Q p := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun p _ => by ring
  rw [diff] at cs
  have wl := window_le X Y Q
  have pos : 0 < a/2*X*Y := by positivity
  by_contra! h
  have gap : a/2*X*Y < ∑ p ∈ pwin X Y Q, lam p * F (Az z) Y Q p -
      ∑ p ∈ pwin X Y Q, lam p * F A Y Q p := by linarith
  have := pow_lt_pow_left₀ gap pos.le (by norm_num : (2:ℕ) ≠ 0)
  linarith

theorem firstMoment (rep : Replace) (mod : Model) : FirstMoment := by
  obtain ⟨C, hC, er⟩ := rep
  obtain ⟨a, ha, em⟩ := mod
  refine ⟨a/2, by positivity, ?_⟩
  have lg : ∀ᶠ X : ℝ in atTop, 24*C*4/a^2 ≤ log X ^ 2 :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_log_atTop |>.eventually_ge_atTop _
  filter_upwards [er, em, lg, eventually_ge_atTop (exp 1)] with X er em lg big
  have X0 : 0 < X := (exp_pos 1).trans_le big
  have l1 : 1 ≤ log X := by simpa using log_le_log (exp_pos 1) big
  have Y0 := Yof_pos X
  rw [sum_T]
  set Y := Yof X
  set Q := X/Y
  set z := log X ^ 12
  set n := ⌊1.01*X⌋₊
  have hW : ∀ p ∈ pwin X Y Q, p ≤ n := fun p hp =>
    Nat.le_floor (mem_filter.mp hp).2.2.1
  have cheb := lam_sq_sum (pwin X Y Q) n hW
  have nX : (n:ℝ) ≤ 1.01*X := Nat.floor_le (by positivity)
  have l4 : log 4 < 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; have := log_two_lt_d9; push_cast; linarith
  have l4p : 0 < log (4:ℝ) := log_pos (by norm_num)
  have ln : log (n:ℝ) ≤ 2*log X := by
    by_cases h0 : n = 0
    · simp [h0]; linarith
    · have n1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have := log_le_log (by linarith) (nX.trans (show 1.01*X ≤ X*X by nlinarith [exp_one_gt_d9]))
      rw [log_mul X0.ne' X0.ne'] at this
      linarith
  have lnn : 0 ≤ log (n:ℝ) := by
    by_cases h0 : n = 0
    · simp [h0]
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
  have chebX : ∑ p ∈ pwin X Y Q, lam p ^ 2 ≤ 3*X*(2*log X) := by
    calc _ ≤ log n * (n * log 4) := cheb
      _ ≤ (2*log X) * (1.01*X * 1.39) :=
          mul_le_mul ln (mul_le_mul nX l4.le l4p.le (by positivity)) (by positivity) (by positivity)
      _ ≤ 3*X*(2*log X) := by nlinarith
  have sub : ∑ p ∈ pwin X Y Q, (F A Y Q p - F (Az z) Y Q p)^2 ≤ C*X*Y^2/log X^3 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) er
  refine first_at ha X0 Y0 em (mul_le_mul chebX sub (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)) ?_
  have l3 : 0 < log X ^ 3 := by positivity
  rw [mul_div_assoc', div_le_iff₀ l3]
  have k : 6*C*log X ≤ a^2/4*log X^3 := by
    rw [div_le_iff₀ (by positivity)] at lg; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg (X*Y))]

/-- H(16m) for a positive proportion of odd m from (replace), (model), the
second moment and Siegel-Walfisz, with the library's width input. -/
theorem four_doublings_split {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (rep : Replace) (mod : Model) (m2 : SecondMoment) (sw : RecipAP) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings smooth (firstMoment rep mod) m2 sw

end Young.Review
