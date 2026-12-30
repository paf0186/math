import WholeLines.Law

open Finset Matrix Filter Topology Identification
noncomputable section
namespace WholeLines
open Draw

theorem critical_sizes {x C : ℝ} {n r c : ℕ}
    (hx : 12 ≤ x) (hx' : C+1 ≤ x) (hC : 0 ≤ C)
    (hn : (n:ℝ) = x^4) (hr : (r:ℝ) ≤ C*x) (hc : (c:ℝ) ≤ C*x) :
    12 ≤ n ∧ 4*r < n ∧ 4*c < n ∧ r*c < n := by
  have hx0 : 0 < x := by linarith
  have hxx : C*x < x^2 := by nlinarith
  have hx2 : 12 ≤ x^2 := by nlinarith
  have hx4 : 4*x^2 < x^4 := by nlinarith [sq_nonneg (x^2-12)]
  have hn' : 12 ≤ (n:ℝ) := by linarith
  have hr' : 4*(r:ℝ) < n := by linarith
  have hc' : 4*(c:ℝ) < n := by linarith
  have hrc : (r:ℝ)*c < n := by
    rw [hn,show x^4 = x^2*x^2 by ring]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hr.trans hxx.le)
      (hc.trans_lt hxx) (by positivity) (by positivity)
  exact ⟨by exact_mod_cast hn',by exact_mod_cast hr',by exact_mod_cast hc',by exact_mod_cast hrc⟩

section Sequences
variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
  (H : ∀ k, Matrix (I k) (I k) ℚ) (r c : ℕ → ℕ)

/-- A one-axis geometric input, with original lines identified up to sign. -/
def SpanLimit : Prop :=
  Tendsto (fun k => both (r k) (c k) (extraLine (H k))) atTop (𝓝 0)

theorem critical_law (hh : ∀ k, ButsonTowers.IsHadamard (H k))
    {x : ℕ → ℝ} {C : ℝ} (hx : Tendsto x atTop atTop) (hC : 0 ≤ C)
    (hn : ∀ᶠ k in atTop, (Fintype.card (I k) : ℝ) = (x k)^4)
    (hr : ∀ᶠ k in atTop, (r k : ℝ) ≤ C*x k)
    (hc : ∀ᶠ k in atTop, (c k : ℝ) ≤ C*x k)
    (hs : SpanLimit H r c) (ht : SpanLimit (fun k => (H k).transpose) c r) :
    Tendsto (fun k => discrepancy (H k) (r k) (c k)) atTop (𝓝 0) ∧
    Tendsto (fun k => uniqueProbability (H k) (r k) (c k) - predicted (H k) (r k) (c k))
      atTop (𝓝 0) := by
  have he : ∀ᶠ k in atTop, 12 ≤ Fintype.card (I k) ∧ 4 * r k < Fintype.card (I k) ∧
      4 * c k < Fintype.card (I k) ∧ r k * c k < Fintype.card (I k) := by
    filter_upwards [hx.eventually (eventually_ge_atTop 12),
      hx.eventually (eventually_ge_atTop (C+1)),hn,hr,hc] with k ha hb hd hf hg
    exact critical_sizes ha hb hC hd hf hg
  unfold SpanLimit at hs ht
  have hd := hs.add ht
  rw [zero_add] at hd
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun k => both_nonneg _ _ _) ?_ hd
    filter_upwards [he] with k hk
    exact discrepancy_le (hh k) hk.2.1 hk.2.2.1 hk.2.2.2
  · have hfin := hd.add ((err_tendsto hx hC hn hr).add (err_tendsto hx hC hn hc))
    simp only [zero_add] at hfin
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hfin
    filter_upwards [he] with k hk
    exact finite_law (hh k) hk.1 hk.2.1 hk.2.2.1 hk.2.2.2

theorem no_closed_prediction (hempty : ∀ k, closedSets (H k) = ∅ ∧
    closedSets (H k).transpose = ∅) (k : ℕ) : predicted (H k) (r k) (c k) = 1 := by
  simp [predicted, (hempty k).1, (hempty k).2, mean]

theorem no_closed_limit (hempty : ∀ k, closedSets (H k) = ∅ ∧ closedSets (H k).transpose = ∅)
    (hl : Tendsto (fun k => uniqueProbability (H k) (r k) (c k) -
      predicted (H k) (r k) (c k)) atTop (𝓝 0)) :
    Tendsto (fun k => uniqueProbability (H k) (r k) (c k)) atTop (𝓝 1) := by
  simpa [no_closed_prediction H r c hempty] using hl.add (tendsto_const_nhds (x := (1:ℝ)))

end Sequences

theorem falling_poly (r : ℕ) :
    (r.descFactorial 4 : ℝ) = (r:ℝ)^4 - 6*r^3 + 11*r^2 - 6*r := by
  by_cases h : 3 ≤ r
  · exact factorial_four r h
  interval_cases r <;> norm_num [Nat.descFactorial]

theorem normalized_four_limit {x : ℕ → ℝ} {r : ℕ → ℕ} {u : ℝ}
    (hx : Tendsto x atTop atTop)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u)) :
    Tendsto (fun k => ((r k).descFactorial 4 : ℝ) / (x k)^4) atTop (𝓝 (u^4)) := by
  have hi := tendsto_inv_atTop_zero.comp hx
  have e : Tendsto (fun k => ((r k:ℝ)/x k)^4 - 6*((r k:ℝ)/x k)^3 * (x k)⁻¹ +
      11*((r k:ℝ)/x k)^2 * ((x k)⁻¹)^2 - 6*((r k:ℝ)/x k) * ((x k)⁻¹)^3) atTop
      (𝓝 (u^4)) := by
    have h := (((hr.pow 4).sub (((hr.pow 3).const_mul 6).mul hi)).add
      (((hr.pow 2).const_mul 11).mul (hi.pow 2))).sub ((hr.const_mul 6).mul (hi.pow 3))
    simpa [Function.comp_def] using h
  apply e.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with k hk
  rw [falling_poly]
  field_simp

theorem walsh_mean (a b r : ℕ) (hn : 4 ≤ 2^(a+b)) :
    mean (Fintype.card (Labels a b)) r (closedSets (walsh a b)).card =
      ((r.descFactorial 4 : ℝ) / (2:ℝ)^(a+b)) / (24*(1 - 3/(2:ℝ)^(a+b))) := by
  have h0 : 0 < (((2^(a+b) : ℕ).descFactorial 3) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 3 ≤ 2^(a+b))
  have hp : 3 < (2:ℝ)^(a+b) := by exact_mod_cast (show 3 < 2^(a+b) by omega)
  have he : ((closedSets (walsh a b)).card : ℝ) * 24 = ((2^(a+b) : ℕ).descFactorial 3 : ℝ) := by
    exact_mod_cast walsh_closed_count a b
  rw [mean,card_labels,Nat.descFactorial_succ (2^(a+b)) 3,Nat.cast_mul,
    Nat.cast_sub (by omega : 3 ≤ 2^(a+b)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have hn' : 0 < 1 - 3/(2:ℝ)^(a+b) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hp)
  have hp' := sub_pos.mpr hp
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z * (r.descFactorial 4 : ℝ)) he]

theorem walsh_mean_limit (a b r : ℕ → ℕ) {x : ℕ → ℝ} {u : ℝ}
    (hx : Tendsto x atTop atTop) (hn : ∀ k, (2:ℝ)^(a k + b k) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u)) :
    Tendsto (fun k => mean (Fintype.card (Labels (a k) (b k))) (r k)
      (closedSets (walsh (a k) (b k))).card) atTop (𝓝 (u^4/24)) := by
  have hx4 := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0) (α := ℝ)).comp hx
  have hv : Tendsto (fun k => 3 / (x k)^4) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop hx4
  have he := (normalized_four_limit hx hr).div
    (((tendsto_const_nhds (x := (1:ℝ))).sub hv).const_mul 24) (by norm_num)
  simp only [sub_zero,mul_one] at he
  apply he.congr'
  filter_upwards [hx4.eventually (eventually_ge_atTop 4)] with k hk
  have h : (4:ℝ) ≤ 2^(a k+b k) := by rw [hn]; exact hk
  rw [walsh_mean _ _ _ (by exact_mod_cast h),hn]
  rfl

theorem walsh_prediction_limit (a b r c : ℕ → ℕ) {x : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop atTop) (hn : ∀ k, (2:ℝ)^(a k + b k) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u))
    (hc : Tendsto (fun k => (c k : ℝ) / x k) atTop (𝓝 v)) :
    Tendsto (fun k => predicted (walsh (a k) (b k)) (r k) (c k)) atTop
      (𝓝 (Real.exp (-(u^4 + v^4)/24))) := by
  have hl := ((walsh_mean_limit a b r hx hn hr).neg.sub (walsh_mean_limit a b c hx hn hc)).rexp
  rw [show -(u^4+v^4)/24 = -(u^4/24)-v^4/24 by ring]
  simpa only [predicted,walsh_symmetric] using hl


theorem walsh_limit (a b r c : ℕ → ℕ) {x : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop atTop) (hn : ∀ k, (2:ℝ)^(a k + b k) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u))
    (hc : Tendsto (fun k => (c k : ℝ) / x k) atTop (𝓝 v))
    (hs : SpanLimit (fun k => walsh (a k) (b k)) r c)
    (ht : SpanLimit (fun k => walsh (a k) (b k)) c r) :
    Tendsto (fun k => uniqueProbability (walsh (a k) (b k)) (r k) (c k)) atTop
      (𝓝 (Real.exp (-(u^4 + v^4)/24))) := by
  let C := |u|+|v|+1
  have ht' : SpanLimit (fun k => (walsh (a k) (b k)).transpose) c r := by
    simpa only [walsh_symmetric] using ht
  have hbound (s : ℕ → ℕ) (z : ℝ)
      (hz : Tendsto (fun k => (s k : ℝ) / x k) atTop (𝓝 z)) (h : z < C) :
      ∀ᶠ k in atTop, (s k : ℝ) ≤ C * x k := by
    filter_upwards [hx.eventually (eventually_gt_atTop 0), hz.eventually (gt_mem_nhds h)]
      with k hk hv
    exact ((div_lt_iff₀ hk).mp hv).le
  have h := critical_law (fun k => walsh (a k) (b k)) r c
    (fun _ => walsh_hadamard _ _) hx (show 0 ≤ C by unfold C; positivity)
    (Eventually.of_forall fun k => by rw [card_labels, Nat.cast_pow, Nat.cast_ofNat, hn])
    (hbound r u hr (by unfold C; linarith [le_abs_self u, abs_nonneg v]))
    (hbound c v hc (by unfold C; linarith [le_abs_self v, abs_nonneg u])) hs ht'
  simpa using h.2.add (walsh_prediction_limit a b r c hx hn hr hc)

end WholeLines
