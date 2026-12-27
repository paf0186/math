/- Source: claude-review-four, Young/Review/RepPairs.lean. -/
import WithBV.Four.FourFirst
import WithBV.Four.FourLargeLS

/-!
# (replace) as a sum over `(L, L', h)` (four-density.tex Section 3)

`sum_p (F_A(p) - F_{A_z}(p))^2 = sum_{L, L'} λ(L-1) λ(L'-1) sum_h N(L, L', k) C(L, L', h)`
with `k = L - L' + 2h`, `N` the weighted count of `(q, q')` with
`qL - q'L' = k`, and `C(L, L', h) = sum_{v' - v = h} D_z(L, v) D_z(L', v')`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

noncomputable def Ls8 (Y : ℝ) : Finset ℕ := (Ls Y).filter (· % 8 = 2)
noncomputable def Vs4 (Y : ℝ) : Finset ℕ := (Vs Y).filter (· % 4 = 1)
noncomputable def Q8 (Q : ℝ) : Finset ℕ := (Qs Q).filter (· % 8 = 3)

/-- `D_z(L, v) = A(L, v) - A_z(L, v)`. -/
noncomputable def Dd (z : ℝ) (L v : ℕ) : ℝ :=
  lam (2*v-1) * lam (2*L-2*v-1) - Cz z (2*v-1) * Cz z (2*L-2*v-1)

/-- Weighted count of `(q, q')` with `qL - q'L' = k`. -/
noncomputable def N2 (Q : ℝ) (L L' : ℕ) (k : ℤ) : ℝ :=
  ∑ q ∈ Q8 Q, ∑ q' ∈ Q8 Q, if (q:ℤ) * L - q' * L' = k then lam q * lam q' else 0

/-- The correlation `sum_{v' - v = h} D_z(L, v) D_z(L', v')` (`Y C_z` in the draft). -/
noncomputable def Cc (z Y : ℝ) (L L' : ℕ) (h : ℤ) : ℝ :=
  ∑ v ∈ Vs4 Y, ∑ v' ∈ Vs4 Y, if (v':ℤ) - v = h then Dd z L v * Dd z L' v' else 0

noncomputable def Hs (Y : ℝ) : Finset ℤ := Icc (-⌊Y⌋) ⌊Y⌋

theorem params8_eq (Y Q : ℝ) : params8 Y Q = Ls8 Y ×ˢ Vs4 Y ×ˢ Q8 Q := by
  ext ⟨L, v, q⟩
  simp only [params8, Strong, params_eq, Ls8, Vs4, Q8, mem_filter, mem_product]
  tauto

theorem FA_sub (z Y Q : ℝ) (p : ℕ) :
    F A Y Q p - F (Az z) Y Q p = ∑ t ∈ (params8 Y Q).filter (fun t => pval t = p),
      lam (t.1-1) * lam t.2.2 * Dd z t.1 t.2.1 := by
  unfold F
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by unfold A Az Dd; ring

theorem pairs8 (z Y Q : ℝ) :
    ∑ p ∈ pset Y Q, (F A Y Q p - F (Az z) Y Q p)^2 =
      ∑ t ∈ params8 Y Q, ∑ t' ∈ params8 Y Q, if pval t = pval t' then
        (lam (t.1-1) * lam t.2.2 * Dd z t.1 t.2.1) *
        (lam (t'.1-1) * lam t'.2.2 * Dd z t'.1 t'.2.1) else 0 := by
  set W := fun t : ℕ × ℕ × ℕ => lam (t.1-1) * lam t.2.2 * Dd z t.1 t.2.1
  have hsq : ∀ p, (F A Y Q p - F (Az z) Y Q p)^2 = ∑ t ∈ (params8 Y Q).filter (fun t => pval t = p),
      ∑ t' ∈ params8 Y Q, if pval t' = p then W t * W t' else 0 := by
    intro p
    rw [FA_sub, sq, sum_mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter]
  simp_rw [hsq]
  have e : ∀ p, ∑ t ∈ (params8 Y Q).filter (fun t => pval t = p),
      ∑ t' ∈ params8 Y Q, (if pval t' = p then W t * W t' else 0) =
      ∑ t ∈ (params8 Y Q).filter (fun t => pval t = p),
      ∑ t' ∈ params8 Y Q, (if pval t' = pval t then W t * W t' else 0) :=
    fun p => sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  simp_rw [e]
  unfold pset
  rw [sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem pval ht)
    (fun t => ∑ t' ∈ params8 Y Q, (if pval t' = pval t then W t * W t' else 0))]
  refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  by_cases h : pval t = pval t'
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- `pval` as an integer in the box. -/
theorem pval_int {L v q : ℕ} (hvL : v ≤ L) (hv : 1 ≤ v) (hq : 1 ≤ q) :
    ((pval (L, v, q) : ℕ) : ℤ) = q * L + (2*(v:ℤ) - L - 1) := by
  have := pv_int hvL hv hq
  unfold pv at this; unfold pval key; exact this

theorem box8 {Y Q : ℝ} (hY : 1 ≤ Y) {L v q : ℕ} (hL : L ∈ Ls8 Y) (hv : v ∈ Vs4 Y)
    (hq : q ∈ Q8 Q) : v < L ∧ 1 ≤ v ∧ 1 ≤ q := by
  obtain ⟨-, L1, -, -⟩ := mem_filter.mp (mem_filter.mp hL).1
  obtain ⟨-, -, v2, -⟩ := mem_filter.mp (mem_filter.mp hv).1
  have v1 := (mem_filter.mp hv).2
  have q3 := (mem_filter.mp hq).2
  refine ⟨?_, by omega, by omega⟩
  have : (v:ℝ) < L := by linarith
  exact_mod_cast this

theorem cond_iff8 {Y Q : ℝ} (hY : 1 ≤ Y) {L v q L' v' q' : ℕ} (hL : L ∈ Ls8 Y) (hv : v ∈ Vs4 Y)
    (hq : q ∈ Q8 Q) (hL' : L' ∈ Ls8 Y) (hv' : v' ∈ Vs4 Y) (hq' : q' ∈ Q8 Q) :
    pval (L, v, q) = pval (L', v', q') ↔
      (q:ℤ) * L - q' * L' = L - L' + 2 * ((v':ℤ) - v) := by
  obtain ⟨a1, a2, a3⟩ := box8 hY hL hv hq
  obtain ⟨b1, b2, b3⟩ := box8 hY hL' hv' hq'
  rw [← Nat.cast_inj (R := ℤ), pval_int a1.le a2 a3, pval_int b1.le b2 b3]
  constructor <;> intro h <;> linarith

theorem v_mem_Hs {Y : ℝ} (hY : 1 ≤ Y) {v v' : ℕ} (hv : v ∈ Vs4 Y) (hv' : v' ∈ Vs4 Y) :
    (v':ℤ) - v ∈ Hs Y := by
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp (mem_filter.mp hv).1
  obtain ⟨-, v1', v2', -⟩ := mem_filter.mp (mem_filter.mp hv').1
  unfold Hs
  rw [mem_Icc]
  constructor
  · have : (v:ℤ) - v' ≤ ⌊Y⌋ := Int.le_floor.mpr (by push_cast; linarith)
    linarith
  · exact Int.le_floor.mpr (by push_cast; linarith)

theorem inner_vv (z Y Q : ℝ) (hY : 1 ≤ Y) (L L' : ℕ) :
    ∑ v ∈ Vs4 Y, ∑ v' ∈ Vs4 Y, Dd z L v * Dd z L' v' * N2 Q L L' (L - L' + 2 * ((v':ℤ) - v)) =
      ∑ h ∈ Hs Y, N2 Q L L' (L - L' + 2 * h) * Cc z Y L L' h := by
  unfold Cc
  simp only [mul_sum]
  refine Eq.symm ?_
  calc ∑ h ∈ Hs Y, ∑ v ∈ Vs4 Y, ∑ v' ∈ Vs4 Y,
        N2 Q L L' (L - L' + 2 * h) * (if (v':ℤ) - v = h then Dd z L v * Dd z L' v' else 0)
      = ∑ v ∈ Vs4 Y, ∑ h ∈ Hs Y, ∑ v' ∈ Vs4 Y,
        N2 Q L L' (L - L' + 2 * h) * (if (v':ℤ) - v = h then Dd z L v * Dd z L' v' else 0) :=
        sum_comm
    _ = ∑ v ∈ Vs4 Y, ∑ v' ∈ Vs4 Y, ∑ h ∈ Hs Y,
        N2 Q L L' (L - L' + 2 * h) * (if (v':ℤ) - v = h then Dd z L v * Dd z L' v' else 0) :=
        sum_congr rfl fun v _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun v hv => sum_congr rfl fun v' hv' => ?_
        rw [sum_eq_single ((v':ℤ) - v)]
        · rw [if_pos rfl]; ring
        · intro h _ hne; rw [if_neg (Ne.symm hne), mul_zero]
        · intro hn; exact absurd (v_mem_Hs hY hv hv') hn

theorem rep_identity (z Y Q : ℝ) (hY : 1 ≤ Y) :
    ∑ p ∈ pset Y Q, (F A Y Q p - F (Az z) Y Q p)^2 =
      ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, lam (L-1) * lam (L'-1) *
        ∑ h ∈ Hs Y, N2 Q L L' (L - L' + 2 * h) * Cc z Y L L' h := by
  rw [pairs8, params8_eq]
  simp only [Finset.sum_product]
  set f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun L v q L' v' q' =>
    if pval (L, v, q) = pval (L', v', q') then
      (lam (L-1) * lam q * Dd z L v) * (lam (L'-1) * lam q' * Dd z L' v') else 0
  show ∑ L ∈ Ls8 Y, ∑ v ∈ Vs4 Y, ∑ q ∈ Q8 Q, ∑ L' ∈ Ls8 Y, ∑ v' ∈ Vs4 Y, ∑ q' ∈ Q8 Q,
    f L v q L' v' q' = _
  calc _ = ∑ L ∈ Ls8 Y, ∑ v ∈ Vs4 Y, ∑ L' ∈ Ls8 Y, ∑ q ∈ Q8 Q, ∑ v' ∈ Vs4 Y, ∑ q' ∈ Q8 Q,
        f L v q L' v' q' := sum_congr rfl fun L _ => sum_congr rfl fun v _ => sum_comm
    _ = ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ v ∈ Vs4 Y, ∑ q ∈ Q8 Q, ∑ v' ∈ Vs4 Y, ∑ q' ∈ Q8 Q,
        f L v q L' v' q' := sum_congr rfl fun L _ => sum_comm
    _ = ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ v ∈ Vs4 Y, ∑ v' ∈ Vs4 Y, ∑ q ∈ Q8 Q, ∑ q' ∈ Q8 Q,
        f L v q L' v' q' :=
        sum_congr rfl fun L _ => sum_congr rfl fun L' _ => sum_congr rfl fun v _ => sum_comm
    _ = ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, lam (L-1) * lam (L'-1) * ∑ v ∈ Vs4 Y, ∑ v' ∈ Vs4 Y,
        Dd z L v * Dd z L' v' * N2 Q L L' (L - L' + 2 * ((v':ℤ) - v)) := by
        refine sum_congr rfl fun L hL => sum_congr rfl fun L' hL' => ?_
        rw [mul_sum]; refine sum_congr rfl fun v hv => ?_
        rw [mul_sum]; refine sum_congr rfl fun v' hv' => ?_
        unfold N2
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun q hq => ?_
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun q' hq' => ?_
        simp only [f]
        by_cases hc : (q:ℤ) * L - q' * L' = L - L' + 2 * ((v':ℤ) - v)
        · rw [if_pos ((cond_iff8 hY hL hv hq hL' hv' hq').mpr hc), if_pos hc]; ring
        · rw [if_neg (fun h => hc ((cond_iff8 hY hL hv hq hL' hv' hq').mp h)), if_neg hc]; ring
    _ = _ := by
        refine sum_congr rfl fun L _ => sum_congr rfl fun L' _ => ?_
        rw [inner_vv z Y Q hY L L']

end Young.Review
