import WholeLines.Largest
import WholeLines.GramRate
import WholeLines.IsolationConditions
import WholeLines.BadEvents

/-! Uniform completion law for independent fixed-size deletions. -/
open Finset Matrix Filter Topology
noncomputable section
namespace WholeLines
open Draw

theorem good_sample_rate {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}
    (hh : ButsonTowers.IsHadamard H) {r c : ℕ} {x K : ℝ}
    (hrn : r ≤ Fintype.card I) (hcn : c ≤ Fintype.card I)
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hn : (Fintype.card I:ℝ) = x^4)
    (hr : (r:ℝ) ≤ K*x) (hc : (c:ℝ) ≤ K*x)
    (h : ∀ R C, R.card = r → C.card = c → Controlled H r c R →
      Separated H R → Witnesses H R C → ¬extraLine H R C) :
    both r c (extraLine H) ≤ spanConstant K / Real.sqrt x := by
  have hy : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hyx := Real.sq_sqrt (show 0 ≤ x by linarith)
  exact (extra_union h).trans ((add_le_add (control_rate hh hrn hx hK hn hr hc hy hyx)
    (add_le_add (uniform_not_separated_le hh r hrn) (both_not_witnesses_le hh r c hrn hcn))).trans
      (event_rate hx hK hn (Nat.cast_nonneg r) (Nat.cast_nonneg c) hr hc hy hyx))

theorem only_original_of_control {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}
    (hh : ButsonTowers.IsHadamard H) {R C : Finset I}
    (hk : Controlled H R.card C.card R) (hs : Separated H R)
    (hw : Witnesses H R C) (hf : free (closedSets H) R) :
    OnlyOriginalSignLines (border H R C) := by
  obtain ⟨hd,hp,ht⟩ := control_bounds hk
  exact only_original_sign_lines_of_small_residuals hh hs hw hf hp ht
    (fun _ hx hc => residual_estimate hh (isolated_pairs_eq_small_pairs hh R) hd hx hc)

theorem extra_line_rate {I : Type*} [Fintype I] [d : DecidableEq I] {H : Matrix I I ℚ}
    (hh : ButsonTowers.IsHadamard H) {r c : ℕ} {x K : ℝ}
    (hrn : r ≤ Fintype.card I) (hcn : c ≤ Fintype.card I)
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hn : (Fintype.card I:ℝ) = x^4)
    (hr : (r:ℝ) ≤ K*x) (hc : (c:ℝ) ≤ K*x) :
    both r c (extraLine H) ≤ spanConstant K / Real.sqrt x := by
  let e := Fintype.equivFin I
  let o : LinearOrder I := LinearOrder.lift' e e.injective
  have hd : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  apply good_sample_rate hh hrn hcn hx hK hn hr hc
  intro R C hR hC hk hs hw he
  subst r c
  exact he.2 (only_original_of_control hh hk hs hw he.1)

theorem finite_completion_law {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℚ}
    (hh : ButsonTowers.IsHadamard H) {r c : ℕ} {x K : ℝ}
    (hx : 12 ≤ x) (hx' : K+1 ≤ x) (hK : 0 ≤ K) (hn : (Fintype.card I:ℝ) = x^4)
    (hr : (r:ℝ) ≤ K*x) (hc : (c:ℝ) ≤ K*x) :
    discrepancy H r c ≤ 2*spanConstant K / Real.sqrt x ∧
    |uniqueProbability H r c - predicted H r c| ≤
      2*spanConstant K / Real.sqrt x + 2*rateConst K / x := by
  obtain ⟨hN,hR,hC,hRC⟩ := critical_sizes hx hx' hK hn hr hc
  have hp : 1 ≤ x := by linarith
  have h1 := extra_line_rate hh (by omega : r ≤ _) (by omega : c ≤ _) hp hK hn hr hc
  have h2 := extra_line_rate (had_transpose hh) (by omega : c ≤ _) (by omega : r ≤ _) hp hK hn hc hr
  constructor
  · rw [mul_div_assoc]
    linarith only [discrepancy_le hh hR hC hRC,h1,h2]
  · rw [mul_div_assoc,mul_div_assoc]
    linarith only [finite_law hh hN hR hC hRC,h1,h2,err_le hp hK hn hr,err_le hp hK hn hc]

section Sequences
variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (H : ∀ k, Matrix (I k) (I k) ℚ) (r c : ℕ → ℕ)

theorem span_limit (hh : ∀ k, ButsonTowers.IsHadamard (H k)) {x : ℕ → ℝ} {K : ℝ}
    (hx : Tendsto x atTop atTop) (hK : 0 ≤ K)
    (hn : ∀ᶠ k in atTop, (Fintype.card (I k):ℝ) = (x k)^4)
    (hr : ∀ᶠ k in atTop, (r k:ℝ) ≤ K*x k) (hc : ∀ᶠ k in atTop, (c k:ℝ) ≤ K*x k) :
    SpanLimit H r c := by
  have h : Tendsto (fun k => spanConstant K / Real.sqrt (x k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hx)
  refine squeeze_zero' (Eventually.of_forall fun _ => both_nonneg _ _ _) ?_ h
  filter_upwards [hx.eventually (eventually_ge_atTop 12),
    hx.eventually (eventually_ge_atTop (K+1)),hn,hr,hc] with k ha hb hd he hf
  obtain ⟨_,hs,ht,_⟩ := critical_sizes ha hb hK hd he hf
  exact extra_line_rate (hh k) (by omega) (by omega) (by linarith) hK hd he hf

theorem completion_law (hh : ∀ k, ButsonTowers.IsHadamard (H k)) {x : ℕ → ℝ} {K : ℝ}
    (hx : Tendsto x atTop atTop) (hK : 0 ≤ K)
    (hn : ∀ᶠ k in atTop, (Fintype.card (I k):ℝ) = (x k)^4)
    (hr : ∀ᶠ k in atTop, (r k:ℝ) ≤ K*x k) (hc : ∀ᶠ k in atTop, (c k:ℝ) ≤ K*x k) :
    Tendsto (fun k => discrepancy (H k) (r k) (c k)) atTop (𝓝 0) ∧
    Tendsto (fun k => uniqueProbability (H k) (r k) (c k) - predicted (H k) (r k) (c k))
      atTop (𝓝 0) :=
  critical_law H r c hh hx hK hn hr hc (span_limit H r c hh hx hK hn hr hc)
    (span_limit (fun k => (H k).transpose) c r (fun k => had_transpose (hh k)) hx hK hn hc hr)

theorem no_closed_completion_limit (hh : ∀ k, ButsonTowers.IsHadamard (H k))
    (hempty : ∀ k, closedSets (H k) = ∅ ∧ closedSets (H k).transpose = ∅)
    {x : ℕ → ℝ} {K : ℝ} (hx : Tendsto x atTop atTop) (hK : 0 ≤ K)
    (hn : ∀ᶠ k in atTop, (Fintype.card (I k):ℝ) = (x k)^4)
    (hr : ∀ᶠ k in atTop, (r k:ℝ) ≤ K*x k) (hc : ∀ᶠ k in atTop, (c k:ℝ) ≤ K*x k) :
    Tendsto (fun k => uniqueProbability (H k) (r k) (c k)) atTop (𝓝 1) :=
  no_closed_limit H r c hempty (completion_law H r c hh hx hK hn hr hc).2

end Sequences
end WholeLines
