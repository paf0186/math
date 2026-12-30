import WholeLines.Poisson
import WholeLines.Overlap
import WholeLines.GramRate

/-! Uniform Poisson approximation for independent deletion of labels. -/
open Finset MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace WholeLines.Bernoulli

def poissonConstant (K : ℝ) := 32*K^7 + 48*K^6 + 33*K^8

theorem overlap_rate {n p x K : ℝ} (hx : 1 ≤ x) (hn : n = x^4)
    (hp : 0 ≤ p) (hk : p ≤ K/x^3) :
    n^3 * (2*overlapError n p + p^8) ≤ poissonConstant K / x := by
  have hx' : 0 < x := by linarith
  have hn' : 0 < n := by rw [hn]; positivity
  have hr : p*n ≤ K*x := by
    rw [hn]
    exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ x^4)).trans_eq (by
      field_simp)
  have aux (a b : ℕ) (hab : 4*a+b+1 ≤ 4*b) : n^a*p^b ≤ K^b/x := by
    simpa only [mul_div_cancel_right₀ p hn'.ne',pow_one] using
      critical_term hx hn (mul_nonneg hp hn'.le) hr a b 1 hab
  unfold overlapError poissonConstant
  linear_combination 32 * aux 5 7 (by decide) + 48 * aux 4 6 (by decide) +
    32 * aux 5 8 (by decide) + aux 3 8 (by decide)

variable {I : Type*} [Fintype I] [d : DecidableEq I] {H : Matrix I I ℚ}

/-- The bound holds simultaneously for all count events. -/
theorem closed_poisson (hh : ButsonTowers.IsHadamard H)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Set ℕ) :
    |mass p (fun R => hits (closedSets H) R ∈ A) -
      (poissonMeasure ((closedSets H).card * rate p hp)).real A| ≤
    (closedSets H).card * (2*overlapError (Fintype.card I) p + p^8) := by
  let e := Fintype.equivFin I
  let o : LinearOrder I := LinearOrder.lift' e e.injective
  have hd : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  exact poisson_distance hp hp' _ (closed_packing hh).size (spill_le hh hp hp') A

theorem closed_poisson_rate (hh : ButsonTowers.IsHadamard H)
    {p x K : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 1 ≤ x)
    (hn : (Fintype.card I : ℝ) = x^4) (hk : p ≤ K/x^3) (A : Set ℕ) :
    |mass p (fun R => hits (closedSets H) R ∈ A) -
      (poissonMeasure ((closedSets H).card * rate p hp)).real A| ≤ poissonConstant K / x := by
  have hc := (packing_count _ (closed_packing hh)).trans (Nat.choose_le_pow _ _)
  have hc' : ((closedSets H).card : ℝ) ≤ (Fintype.card I:ℝ)^3 := by
    exact_mod_cast (show (closedSets H).card ≤ Fintype.card I ^ 3 by omega)
  exact (closed_poisson hh hp hp' A).trans ((mul_le_mul_of_nonneg_right hc'
    (by unfold overlapError; positivity)).trans (overlap_rate hx hn hp hk))

theorem poisson_rate_tendsto (K : ℝ) :
    Tendsto (fun x : ℝ => poissonConstant K / x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

end WholeLines.Bernoulli
