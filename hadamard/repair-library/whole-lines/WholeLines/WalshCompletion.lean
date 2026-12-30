import WholeLines.Subcritical

/-! For a character table, avoiding closed quadruples makes the design orthogonal. -/
open Finset Matrix Filter Topology Identification
noncomputable section
namespace WholeLines
open Draw

section Ordered
variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}

theorem mass_of_triples (hh : ButsonTowers.IsHadamard H)
    (htr : ∀ a b c, ∃ t, ∀ j, H a j * H b j * H c j = H t j)
    {R : Finset I} (hf : free (closedSets H) R) : frameMass H R = 0 := by
  apply sum_eq_zero
  intro A hA
  apply sum_eq_zero
  intro B hB
  suffices centeredGram H A B = 0 by rw [this]; norm_num
  by_contra hw
  have hd := centered_gram_disjoint_of_ne_zero hh hw
  have hab : A ≠ B := fun he => hw (by rw [he,centered_gram_diag hh])
  obtain ⟨t,ht⟩ := htr A.val.1 A.val.2 B.val.1
  have he (j : I) : pairProduct H A.val.1 A.val.2 j * pairProduct H B.val.1 B.val.2 j =
      H t j * H B.val.2 j := by rw [← ht]; unfold pairProduct; ring
  have ht' : t = B.val.2 := by
    by_contra hn
    apply hw
    simp [centeredGram,hab,pairGram,correlation,he,row_dot hh,hn]
  apply hf (pairLabels A ∪ pairLabels B) _
    (union_subset ((mem_sampled_pairs _ _).mp hA) ((mem_sampled_pairs _ _).mp hB))
  apply mem_closedSets.mpr
  refine ⟨by rw [card_union_of_disjoint hd,pair_labels_card,pair_labels_card], ?_⟩
  have h (j : I) : ∏ i ∈ pairLabels A ∪ pairLabels B, H i j = 1 := by
    rw [prod_union hd]
    simp only [pairLabels,prod_insert (notMem_singleton.mpr (pair_order A).ne),
      prod_insert (notMem_singleton.mpr (pair_order B).ne),prod_singleton]
    exact (he j).trans (by rw [ht',entry_square hh])
  exact fun j l => (h j).trans (h l).symm
end Ordered

theorem lines_of_triples {I : Type*} [Fintype I] [d : DecidableEq I] {H : Matrix I I ℚ}
    (hh : ButsonTowers.IsHadamard H)
    (htr : ∀ a b c, ∃ t, ∀ j, H a j * H b j * H c j = H t j)
    {R C : Finset I} (hf : free (closedSets H) R)
    (hs : 2*C.card*(1+R.card.choose 2) < Fintype.card I) : OnlyOriginalSignLines (border H R C) := by
  let e := Fintype.equivFin I
  let o : LinearOrder I := LinearOrder.lift' e e.injective
  have hd : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  exact lines_of_mass hh hs (by rw [mass_of_triples hh htr hf]; norm_num)

theorem walsh_span (a b r c : ℕ → ℕ) {x : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop atTop) (hn : ∀ k, (2:ℝ)^(a k + b k) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u))
    (hc : Tendsto (fun k => (c k : ℝ) / x k) atTop (𝓝 v)) :
    SpanLimit (fun k => walsh (a k) (b k)) r c := by
  let K := |u|+|v|+1
  have hku : u < K := by unfold K; linarith [le_abs_self u, abs_nonneg v]
  have hkv : v < K := by unfold K; linarith [le_abs_self v, abs_nonneg u]
  unfold SpanLimit
  apply tendsto_const_nhds.congr'
  filter_upwards [hx.eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_gt_atTop (2*K*(1+K^2))),hr.eventually (gt_mem_nhds hku),
    hc.eventually (gt_mem_nhds hkv)] with k hk hl hm ho
  have hp : 0 < x k := by linarith
  have hs := frame_size hk (show 0 ≤ K by unfold K; positivity) hl
    (show (Fintype.card (Labels (a k) (b k)):ℝ) = (x k)^4 by
      rw [card_labels,Nat.cast_pow,Nat.cast_ofNat,hn])
    ((div_lt_iff₀ hp).mp hm).le ((div_lt_iff₀ hp).mp ho).le
  apply le_antisymm (both_nonneg _ _ _)
  refine (both_le_left _ (fun _ => False) ?_).trans (by simp [uniform])
  intro R C hR hC h
  exact h.2 (lines_of_triples (walsh_hadamard _ _)
    (fun i j l => ⟨i+j+l,walsh_triple i j l⟩) h.1 (by rwa [hR,hC]))

theorem walsh_completion_limit (a b r c : ℕ → ℕ) {x : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop atTop) (hn : ∀ k, (2:ℝ)^(a k + b k) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u))
    (hc : Tendsto (fun k => (c k : ℝ) / x k) atTop (𝓝 v)) :
    Tendsto (fun k => uniqueProbability (walsh (a k) (b k)) (r k) (c k)) atTop
      (𝓝 (Real.exp (-(u^4 + v^4)/24))) :=
  walsh_limit a b r c hx hn hr hc (walsh_span a b r c hx hn hr hc)
    (walsh_span a b c r hx hn hc hr)

end WholeLines
