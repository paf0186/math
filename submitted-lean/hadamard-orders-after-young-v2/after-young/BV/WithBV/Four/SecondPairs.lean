/- Source: claude-review-four, Young/Review/SecondPairs.lean. -/
import WithBV.Four.FourAssembly
import WithBV.Four.Arith

/-!
# The second moment as a sum over pairs (four-second.tex)

`sum_n T(n)^2 = sum_{L,v,L',v'} w(L,v) w(L',v') N(L,v,L',v')`, where
`N` sums the four large prime weights over `(q, q')` with
`qL + v = q'L' + v'`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

noncomputable def Ls (Y : ℝ) : Finset ℕ :=
  (range (⌊8*Y⌋₊+1)).filter fun L => 7*Y ≤ L ∧ (L:ℝ) ≤ 7.01*Y ∧ L % 4 = 2
noncomputable def Vs (Y : ℝ) : Finset ℕ :=
  (range (⌊6*Y⌋₊+1)).filter fun v => 5*Y ≤ v ∧ (v:ℝ) ≤ 5.2*Y ∧ v % 2 = 1
noncomputable def Qs (Q : ℝ) : Finset ℕ :=
  (range (⌊Q⌋₊+1)).filter fun q => Q/10 ≤ q ∧ (q:ℝ) ≤ Q/3 ∧ q % 4 = 3

/-- `w(L,v) = λ(L-1) λ(2v-1) λ(2L-2v-1)`. -/
noncomputable def w2 (L v : ℕ) : ℝ := lam (L-1) * lam (2*v-1) * lam (2*L-2*v-1)

/-- `p = qL + v - u - 1`. -/
def pv (L v q : ℕ) : ℕ := q*L + v - (L-v) - 1

/-- The four large prime weights over coinciding representations. -/
noncomputable def Nq (Q : ℝ) (L v L' v' : ℕ) : ℝ :=
  ∑ q ∈ Qs Q, ∑ q' ∈ Qs Q, if q*L + v = q'*L' + v' then
    lam q * lam q' * lam (pv L v q) * lam (pv L' v' q') else 0

theorem params_eq (Y Q : ℝ) : params Y Q = Ls Y ×ˢ Vs Y ×ˢ Qs Q := by
  ext ⟨L, v, q⟩
  simp only [params, Box, Ls, Vs, Qs, mem_filter, mem_product, mem_range]
  tauto

theorem weight_eq (L v q : ℕ) :
    weight (L, v, q) = w2 L v * (lam q * lam (pv L v q)) := by
  unfold weight w2 pv key; simp only; ring

theorem sum_sq_T (Y Q : ℝ) :
    ∑ n ∈ values Y Q, T Y Q n ^ 2 =
      ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y, w2 L v * w2 L' v' * Nq Q L v L' v' := by
  -- step 1: pairs with the same value
  have s1 : ∑ n ∈ values Y Q, T Y Q n ^ 2 =
      ∑ t ∈ params Y Q, ∑ t' ∈ params Y Q, if key t = key t' then weight t * weight t' else 0 := by
    have : ∀ n, T Y Q n ^ 2 = ∑ t ∈ (params Y Q).filter (fun t => key t = n),
        ∑ t' ∈ params Y Q, if key t' = n then weight t * weight t' else 0 := by
      intro n
      unfold T
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_filter]
    simp_rw [this]
    have e : ∀ n, ∑ t ∈ (params Y Q).filter (fun t => key t = n),
        ∑ t' ∈ params Y Q, (if key t' = n then weight t * weight t' else 0) =
        ∑ t ∈ (params Y Q).filter (fun t => key t = n),
        ∑ t' ∈ params Y Q, (if key t' = key t then weight t * weight t' else 0) :=
      fun n => sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
    simp_rw [e]
    unfold values
    rw [sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem key ht)
      (fun t => ∑ t' ∈ params Y Q, (if key t' = key t then weight t * weight t' else 0))]
    refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
    by_cases h : key t = key t'
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [s1, params_eq]
  simp only [Finset.sum_product]
  refine sum_congr rfl fun L _ => sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun L' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v' _ => ?_
  unfold Nq
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q' _ => ?_
  unfold key
  simp only
  rw [weight_eq, weight_eq]
  split <;> ring

end Young.Review
