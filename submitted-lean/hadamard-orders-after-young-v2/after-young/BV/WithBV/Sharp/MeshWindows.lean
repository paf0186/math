/- Source: young/mesh-2313, MeshWindows.lean. -/
import WithBV.Sharp.FixedMoments
import WithBV.Sharp.MeshResidues

/-!
# Prime progressions for the cheaper cost outside the exceptional set

The progression and the triple count use different costs. The size
lemma adapts ReviewMoments.sizes to the larger cost in the triple count.
-/

open Real Finset Young Young.Explicit ReviewMoments
namespace MeshWindows

set_option maxHeartbeats 1000000 in
lemma wideSizes (y : ℝ) (k p : ℕ) (H : ℝ) (hH : (10 : ℝ) ^ 30 ≤ H) (hLe : Real.log y = Real.exp H)
    (y0 : 0 < y) (hk : 2 * (2 : ℝ) ^ k ≤ Real.sqrt (Real.log y)) (hp0 : 0 < p)
    (hp1 : 10 * Real.sqrt (Real.log y) ≤ Real.log p) (hp2 : Real.log p ≤ Real.log y / 20) :
    ∃ l : ℕ, Real.sqrt (Real.log (y / (1088 * p))) ≤ 2 ^ l ∧
      (2 : ℝ) ^ l ≤ 2 * Real.sqrt (Real.log (y / (1088 * p))) ∧ k ≤ l ∧
      (10 : ℝ) ^ 12 ≤ Real.log (Real.log (Real.exp (Real.sqrt (Real.log (y / (1088 * p)))))) ∧
      Real.exp (10 ^ 12) ≤ y / (1088 * p) / Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) ∧
      ((2 ^ (l + 1) : ℕ) : ℝ) ≤ 5 * Real.sqrt (Real.log (y / (1088 * p) /
        Real.exp (Real.sqrt (Real.log (y / (1088 * p)))))) ∧
      8 * Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) <
        y / (1088 * p) / Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) ∧
      6 * Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) ≤ y / (1088 * p) ∧
      6 * Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) ^ 2 * 2 ^ k ≤ p := by
  set L := Real.log y with hL
  change 2 * (2 : ℝ) ^ k ≤ Real.sqrt L at hk
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hHpos : 0 < H := by linarith [show (0 : ℝ) < 10 ^ 30 by norm_num]
  have Lpos : 0 < L := by rw [hLe]; exact Real.exp_pos _
  have sL : Real.sqrt L = Real.exp (H / 2) := by rw [hLe, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
  -- H ≤ √L (exp(H/2) ≥ 1 + H/2 ... use exp x ≥ x^2/2)
  have hHs : H ≤ Real.sqrt L := by
    rw [sL]
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ H / 2 by positivity)
    nlinarith
  have hHs2 : 2 * H ≤ Real.sqrt L := by
    rw [sL]
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ H / 2 by positivity)
    nlinarith
  have sLbig : (10 : ℝ) ^ 30 ≤ Real.sqrt L := le_trans hH hHs
  have sL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt Lpos.le
  -- log Z
  set Z := y / (1088 * p) with hZ
  have Z0 : 0 < Z := by positivity
  have hlogZ : Real.log Z = L - Real.log 1088 - Real.log p := by
    rw [hZ, Real.log_div y0.ne' (by positivity), Real.log_mul (by norm_num) p0.ne', hL]; ring
  have l1088 : Real.log 1088 < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact exp_lower_aux 1088 8 (by norm_num)
  have l1088p : 0 < Real.log 1088 := Real.log_pos (by norm_num)
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp0)
  have Lbig : (10 : ℝ) ^ 60 ≤ L := by nlinarith
  have hZlow : 0.9 * L ≤ Real.log Z := by rw [hlogZ]; nlinarith
  have hZup : Real.log Z ≤ L := by rw [hlogZ]; nlinarith
  have lZpos : 0 < Real.log Z := by nlinarith
  set s := Real.sqrt (Real.log Z) with hs
  have s2 : s ^ 2 = Real.log Z := Real.sq_sqrt lZpos.le
  have slow : 0.9 * Real.sqrt L ≤ s := by
    rw [hs, Real.le_sqrt (by positivity) lZpos.le]; nlinarith
  have sup : s ≤ Real.sqrt L := Real.sqrt_le_sqrt hZup
  have sbig : (10 : ℝ) ^ 29 ≤ s := by nlinarith
  obtain ⟨l, hl1, hl2⟩ := exists_pow_between s (by nlinarith)
  have hZe : Z = Real.exp (s ^ 2) := by rw [s2, Real.exp_log Z0]
  have hZY : Z / Real.exp s = Real.exp (s ^ 2 - s) := by
    rw [hZe, Real.exp_sub]
  have hlogZY : Real.log (Z / Real.exp s) = s ^ 2 - s := by rw [hZY, Real.log_exp]
  refine ⟨l, hl1, hl2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ k ≤ 2 ^ l := by linarith [hk, hHs2, slow, hl1]
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
  · rw [Real.log_exp]
    -- log s ≥ log(0.9 exp(H/2)) = H/2 + log 0.9
    have h1 : 0.9 * Real.exp (H / 2) ≤ s := by rw [← sL]; exact slow
    have h2 : Real.exp (H / 2 - 1) ≤ 0.9 * Real.exp (H / 2) := by
      rw [Real.exp_sub]
      have he : (1 : ℝ) ≤ 0.9 * Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      rw [div_le_iff₀ (Real.exp_pos 1)]
      have := mul_le_mul_of_nonneg_left he (Real.exp_pos (H / 2)).le
      linarith
    have spos : 0 < s := by linarith
    have h3 : H / 2 - 1 ≤ Real.log s := by
      rw [← Real.exp_le_exp, Real.exp_log spos]; linarith
    linarith
  · rw [hZY, Real.exp_le_exp]; nlinarith
  · rw [hlogZY]; push_cast
    rw [show (2 : ℝ) ^ (l + 1) = 2 * 2 ^ l by ring]
    have h4 : 2 * 2 ^ l ≤ 4 * s := by linarith
    have : 4 * s ≤ 5 * Real.sqrt (s ^ 2 - s) := by
      rw [show 5 * Real.sqrt (s ^ 2 - s) = Real.sqrt (25 * (s ^ 2 - s)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      rw [Real.le_sqrt (by positivity) (by nlinarith)]; nlinarith
    linarith
  · rw [hZY]
    have : 8 * Real.exp s < Real.exp (3 + s) := by
      rw [Real.exp_add]
      have := exp_lower_aux 8 3 (by norm_num)
      push_cast at this
      nlinarith [Real.exp_pos s]
    calc 8 * Real.exp s < Real.exp (3 + s) := this
      _ ≤ Real.exp (s ^ 2 - s) := Real.exp_le_exp.mpr (by nlinarith)
  · rw [hZe]
    have h6 := exp_lower_aux 6 2 (by norm_num)
    push_cast at h6
    calc 6 * Real.exp s ≤ Real.exp 2 * Real.exp s := by nlinarith [Real.exp_pos s]
      _ = Real.exp (2 + s) := (Real.exp_add 2 s).symm
      _ ≤ Real.exp (s ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  · -- 6 e^{2s} 2^k ≤ 6 e^{2s} √L ≤ e^{2 + 3√L} ≤ e^{10 √L} ≤ p
    have h6 := exp_lower_aux 6 2 (by norm_num)
    push_cast at h6
    have hHe : (2:ℝ)^k ≤ Real.exp (Real.sqrt L) := by
      have := Real.add_one_le_exp (Real.sqrt L); linarith
    have hp : Real.exp (10 * Real.sqrt L) ≤ p := by
      rw [← Real.exp_log p0]; exact Real.exp_le_exp.mpr hp1
    calc 6 * Real.exp s ^ 2 * 2 ^ k ≤ Real.exp 2 * Real.exp (2 * s) * Real.exp (Real.sqrt L) := by
          rw [show Real.exp s ^ 2 = Real.exp (2 * s) by rw [← Real.exp_nat_mul]; norm_num]
          have := Real.exp_pos (2 * s)
          have hk' : (2 : ℝ) ^ k ≤ Real.exp (Real.sqrt L) := hHe
          nlinarith [mul_le_mul (le_of_lt h6) hk' (by positivity) (by positivity)]
      _ = Real.exp (2 + 2 * s + Real.sqrt L) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (10 * Real.sqrt L) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ p := hp


theorem losses (t N : ℕ) : ∑ s ∈ Icc 100000 N, Two.lossAt t s ≤ 6144 := by
  let F : ℕ → ℝ := fun i => 6144 / ((i:ℝ)+1)
  have step (i : ℕ) : 0 ≤ F i - F (i+1) := by
    unfold F
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    push_cast; linarith
  have one (s : ℕ) (hs : s ∈ Icc 100000 N) : Two.lossAt t s ≤ F s - F (s+1) := by
    have ps : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by have := (mem_Icc.mp hs).1; omega)
    have sl : (0:ℝ) < s := by linarith
    have den : (s:ℝ)^2 ≤ 2^t * (s:ℝ)^11 :=
      (pow_le_pow_right₀ ps (by decide : 2 ≤ 11)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    unfold Two.lossAt F
    apply (div_le_div_of_nonneg_left (by norm_num) (by positivity) den).trans
    push_cast
    field_simp
    nlinarith [sq_nonneg ((s:ℝ)-1)]
  calc
    _ ≤ ∑ s ∈ Icc 100000 N, (F s - F (s+1)) := sum_le_sum one
    _ ≤ ∑ s ∈ range (N+1), (F s - F (s+1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
      · exact fun i _ _ => step i
    _ = F 0 - F (N+1) := by
      suffices ∀ n : ℕ, ∑ s ∈ range n, (F s - F (s+1)) = F 0 - F n from this _
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ,ih]; ring
    _ ≤ 6144 := by
      have h : 0 ≤ F (N+1) := by unfold F; positivity
      have : F 0 = 6144 := by norm_num [F]
      linarith

end MeshWindows
