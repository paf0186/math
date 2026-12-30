/- Source: claude-young-review, Review/Almost/Expand.lean. -/
import Mathlib

/-!
# Expanding the mean square in almost.tex Section 3

For `G(n) = sum_{qL+2v = n} a(q) b(L) D(L, v)` over `q in Qs`, `L in Ls`,
`v in Vs L`, the square sum over all `n` equals
`sum_{L, L'} sum_h b(L) b(L') N(L, L', h) S(L, L', h)` with
`N(L, L', h) = sum_{q, q' : qL - q'L' = 2h} a(q) a(q')` and
`S(L, L', h) = sum_{v, v' : v' - v = h} D(L, v) D(L', v')`.
This is the separation of the `q, q'` sum from the `v` sum in the draft.
-/

open Finset

namespace Review.Almost.Expand

variable (Qs Ls : Finset ℕ) (Vs : ℕ → Finset ℕ) (a b : ℕ → ℝ) (D : ℕ → ℕ → ℝ)

open Classical in
noncomputable def G (n : ℕ) : ℝ :=
  ∑ q ∈ Qs, ∑ L ∈ Ls, ∑ v ∈ Vs L, if q * L + 2 * v = n then a q * b L * D L v else 0

open Classical in
noncomputable def N (L L' : ℕ) (h : ℤ) : ℝ :=
  ∑ q ∈ Qs, ∑ q' ∈ Qs, if (q * L : ℤ) - q' * L' = 2 * h then a q * a q' else 0

open Classical in
noncomputable def S (L L' : ℕ) (h : ℤ) : ℝ :=
  ∑ v ∈ Vs L, ∑ v' ∈ Vs L', if (v' : ℤ) - v = h then D L v * D L' v' else 0

/-- The pair sum for fixed `L, L'`, written over `q, q', v, v'`. -/
theorem inner_eq (L L' : ℕ) (H : Finset ℤ)
    (hH : ∀ v ∈ Vs L, ∀ v' ∈ Vs L', (v' : ℤ) - v ∈ H) :
    ∑ h ∈ H, b L * b L' * N Qs a L L' h * S Vs D L L' h =
      ∑ v ∈ Vs L, ∑ v' ∈ Vs L', ∑ q ∈ Qs, ∑ q' ∈ Qs,
        if q * L + 2 * v = q' * L' + 2 * v' then
          (a q * b L * D L v) * (a q' * b L' * D L' v') else 0 := by
  classical
  have expand : ∀ h, b L * b L' * N Qs a L L' h * S Vs D L L' h =
      ∑ v ∈ Vs L, ∑ v' ∈ Vs L', ∑ q ∈ Qs, ∑ q' ∈ Qs, b L * b L' *
        (if (q * L : ℤ) - q' * L' = 2 * h then a q * a q' else 0) *
        (if (v' : ℤ) - v = h then D L v * D L' v' else 0) := by
    intro h; simp only [N, S, mul_sum, sum_mul]
  simp only [expand]
  rw [sum_comm]; refine sum_congr rfl fun v hv => ?_
  rw [sum_comm]; refine sum_congr rfl fun v' hv' => ?_
  rw [sum_comm]; refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun q' _ => ?_
  rw [sum_eq_single ((v' : ℤ) - v)]
  · by_cases e : q * L + 2 * v = q' * L' + 2 * v'
    · have e' : (q * L : ℤ) - q' * L' = 2 * ((v' : ℤ) - v) := by
        have := congrArg (fun m : ℕ => (m : ℤ)) e; push_cast at this; linarith
      simp only [e, e', if_true]; ring
    · have e' : ¬ (q * L : ℤ) - q' * L' = 2 * ((v' : ℤ) - v) := by
        intro h'; apply e
        have : ((q * L + 2 * v : ℕ) : ℤ) = ((q' * L' + 2 * v' : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
      simp [e, e']
  · intro h _ hne
    simp [Ne.symm hne]
  · intro hn; exact absurd (hH v hv v' hv') hn

/-- The expansion identity. `R` contains every value `qL + 2v` and `H`
contains every difference `v' - v`. -/
theorem sq_sum_eq (R : Finset ℕ) (H : Finset ℤ)
    (hR : ∀ q ∈ Qs, ∀ L ∈ Ls, ∀ v ∈ Vs L, q * L + 2 * v ∈ R)
    (hH : ∀ L ∈ Ls, ∀ L' ∈ Ls, ∀ v ∈ Vs L, ∀ v' ∈ Vs L', (v' : ℤ) - v ∈ H) :
    ∑ n ∈ R, G Qs Ls Vs a b D n ^ 2 =
      ∑ L ∈ Ls, ∑ L' ∈ Ls, ∑ h ∈ H, b L * b L' * N Qs a L L' h * S Vs D L L' h := by
  classical
  set f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun q L v q' L' v' =>
    if q * L + 2 * v = q' * L' + 2 * v' then
      (a q * b L * D L v) * (a q' * b L' * D L' v') else 0 with hf
  have lhs : ∑ n ∈ R, G Qs Ls Vs a b D n ^ 2 =
      ∑ q ∈ Qs, ∑ L ∈ Ls, ∑ v ∈ Vs L, ∑ q' ∈ Qs, ∑ L' ∈ Ls, ∑ v' ∈ Vs L',
        f q L v q' L' v' := by
    simp only [G, sq, sum_mul, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun q hq => ?_
    rw [sum_comm]; refine sum_congr rfl fun L hL => ?_
    rw [sum_comm]; refine sum_congr rfl fun v hv => ?_
    rw [sum_comm]; refine sum_congr rfl fun q' _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun L' _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun v' _ => ?_
    rw [sum_eq_single (q * L + 2 * v)]
    · by_cases e : q * L + 2 * v = q' * L' + 2 * v'
      · simp only [hf, e, if_true]; ring
      · simp [hf, e, Ne.symm e]
    · intro n _ hn
      simp [Ne.symm hn]
    · intro hn; exact absurd (hR q hq L hL v hv) hn
  rw [lhs]
  have rhs : ∑ L ∈ Ls, ∑ L' ∈ Ls, ∑ h ∈ H, b L * b L' * N Qs a L L' h * S Vs D L L' h =
      ∑ L ∈ Ls, ∑ L' ∈ Ls, ∑ v ∈ Vs L, ∑ v' ∈ Vs L', ∑ q ∈ Qs, ∑ q' ∈ Qs,
        f q L v q' L' v' :=
    sum_congr rfl fun L hL => sum_congr rfl fun L' hL' =>
      inner_eq Qs Vs a b D L L' H (fun v hv v' hv' => hH L hL L' hL' v hv v' hv')
  rw [rhs]
  -- reorder (q, L, v, q', L', v') to (L, L', q, q', v, v')
  rw [sum_comm]; refine sum_congr rfl fun L _ => ?_
  -- now (q, v, q', L', v') to (L', q, q', v, v')
  have step1 : ∑ q ∈ Qs, ∑ v ∈ Vs L, ∑ q' ∈ Qs, ∑ L' ∈ Ls, ∑ v' ∈ Vs L', f q L v q' L' v' =
      ∑ q ∈ Qs, ∑ v ∈ Vs L, ∑ L' ∈ Ls, ∑ q' ∈ Qs, ∑ v' ∈ Vs L', f q L v q' L' v' :=
    sum_congr rfl fun q _ => sum_congr rfl fun v _ => sum_comm
  have step2 : ∑ q ∈ Qs, ∑ v ∈ Vs L, ∑ L' ∈ Ls, ∑ q' ∈ Qs, ∑ v' ∈ Vs L', f q L v q' L' v' =
      ∑ q ∈ Qs, ∑ L' ∈ Ls, ∑ v ∈ Vs L, ∑ q' ∈ Qs, ∑ v' ∈ Vs L', f q L v q' L' v' :=
    sum_congr rfl fun q _ => sum_comm
  have step3 : ∑ q ∈ Qs, ∑ L' ∈ Ls, ∑ v ∈ Vs L, ∑ q' ∈ Qs, ∑ v' ∈ Vs L', f q L v q' L' v' =
      ∑ L' ∈ Ls, ∑ q ∈ Qs, ∑ v ∈ Vs L, ∑ q' ∈ Qs, ∑ v' ∈ Vs L', f q L v q' L' v' := sum_comm
  rw [step1, step2, step3]
  refine sum_congr rfl fun L' _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun v _ => ?_
  have s1 : ∑ q ∈ Qs, ∑ q' ∈ Qs, ∑ v' ∈ Vs L', f q L v q' L' v' =
      ∑ q ∈ Qs, ∑ v' ∈ Vs L', ∑ q' ∈ Qs, f q L v q' L' v' :=
    sum_congr rfl fun q _ => sum_comm
  rw [s1, sum_comm]

end Review.Almost.Expand
