/- Source: claude-six-products and codex-young-two, Young/Two/Fourth.lean. -/
import Young.Two.SharpTail

/-! Section 4 of two.tex. The fourth moment outside C. -/

open Real Finset MeasureTheory

namespace Young.Filler.Setup

variable (σ : Setup)

noncomputable def fourthTail : ℝ → ℝ :=
  σ.Csetᶜ.indicator fun θ => ‖σ.U θ‖ ^ 4

theorem int_fourthTail (a b : ℝ) : IntegrableOn σ.fourthTail (Set.Icc a b) :=
  (σ.continuous_U.norm.pow 4).integrableOn_Icc.indicator σ.measurable_Cset.compl

theorem arc_fourth (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ centers σ.Q₀) :
    N σ.h σ.m * (∫ θ in σ.arc p, σ.fourthTail θ) =
      (∫ u in -(2 * Q σ.h σ.m)..-σ.ℓc p.1, ‖σ.U (σ.θp p u)‖ ^ 4) +
        ∫ u in σ.ℓc p.1..(2 * Q σ.h σ.m), ‖σ.U (σ.θp p u)‖ ^ 4 := by
  have hn := σ.N_pos' hb
  have hq := σ.Q_pos hb
  let f := fun θ => ‖σ.U θ‖ ^ 4
  let g := fun u => f (σ.θp p u)
  have hc : Continuous f := σ.continuous_U.norm.pow 4
  have ig (a b : ℝ) : IntervalIntegrable g volume a b :=
    (hc.comp (σ.continuous_θp p)).intervalIntegrable _ _
  let A := 2 * Q σ.h σ.m
  have ha : σ.arc p = Set.Icc (ctr p + -A / N σ.h σ.m) (ctr p + A / N σ.h σ.m) := by
    unfold arc ctr δ A
    rw [neg_div, sub_eq_add_neg]
  have hwhole : N σ.h σ.m * (∫ θ in σ.arc p, f θ) = ∫ u in -A..A, g u := by
    rw [ha, σ.pullbackR hb f _ _ _ (by unfold A; linarith), ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
    rfl
  have hinner : N σ.h σ.m * (∫ θ in σ.arc p ∩ σ.Cset, f θ) =
      ∫ u in -σ.ℓc p.1..σ.ℓc p.1, g u := by
    by_cases h : p ∈ σ.centersT
    · have hset : σ.arc p ∩ σ.Cset = σ.Cθ p := by
        ext θ
        exact ⟨fun hh => ((σ.Cset_on hb hp hh.1).mp hh.2).2, fun hh =>
          have ht := σ.Bθ_sub_arc hb p (σ.Cθ_sub_Bθ hb h hh)
          ⟨ht, (σ.Cset_on hb hp ht).mpr ⟨h, hh⟩⟩⟩
      have := (σ.ℓT_bounds hb h).1
      rw [hset, σ.Cθ_eq, σ.pullbackR hb f _ _ _ (by linarith), ← mul_assoc,
        mul_inv_cancel₀ hn.ne', one_mul, ℓc, if_pos (σ.mem_centersT.mp h).2]
      rfl
    · have hset : σ.arc p ∩ σ.Cset = ∅ :=
        Set.eq_empty_of_forall_notMem fun θ hh => h ((σ.Cset_on hb hp hh.1).mp hh.2).1
      have hnT : ¬ p.1 ≤ σ.Tn := fun hh => h (σ.mem_centersT.mpr ⟨hp, hh⟩)
      simp [hset, ℓc, hnT]
  change N σ.h σ.m * (∫ θ in σ.arc p, σ.Csetᶜ.indicator f θ) = _
  rw [setIntegral_indicator σ.measurable_Cset.compl, ← Set.sdiff_eq]
  have hs := integral_inter_add_sdiff σ.measurable_Cset (show IntegrableOn f (σ.arc p) from
    hc.integrableOn_Icc)
  rw [eq_sub_of_add_eq' hs, mul_sub, hwhole, hinner]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ig (-A) (-σ.ℓc p.1))
    (ig (-σ.ℓc p.1) A), ← intervalIntegral.integral_add_adjacent_intervals
    (ig (-σ.ℓc p.1) (σ.ℓc p.1)) (ig (σ.ℓc p.1) A)]
  change _ = (∫ u in -A..-σ.ℓc p.1, g u) + ∫ u in σ.ℓc p.1..A, g u
  ring

theorem off_fourth (hb : σ.Basic) (ho : σ.OffArc) :
    N σ.h σ.m * (∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.fourthTail θ) ≤
      1 / t σ.h σ.m ^ 20 := by
  set S := Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs
  have hm : MeasurableSet σ.Marcs :=
    Finset.measurableSet_biUnion _ fun p _ => measurableSet_Icc
  have hs : MeasurableSet S := measurableSet_Ioc.diff hm
  have hx := σ.X_pos hb
  have hn := σ.N_pos' hb
  have ht := σ.atoms_t_pos hb
  set a := X σ.h σ.m ^ (-0.135 : ℝ)
  have ha : 0 < a := by positivity
  let g := fun θ => a * a * ‖σ.U θ‖ ^ 2
  have cg : Continuous g := continuous_const.mul (σ.continuous_U.norm.pow 2)
  have ig : IntegrableOn g (Set.Ioc σ.c0 (σ.c0 + 1)) :=
    cg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have pg : Function.Periodic g 1 := fun θ => by simp only [g, σ.U_periodic θ]
  have hpt : ∀ θ ∈ S, σ.fourthTail θ ≤ g θ := by
    intro θ hθ
    have hu := ho θ (σ.offArc_of_not_mem hb hθ.1 hθ.2)
    rw [show X σ.h σ.m ^ (-0.27 : ℝ) = a * a by
      unfold a; rw [← rpow_add hx]; norm_num] at hu
    by_cases h : θ ∈ σ.Csetᶜ
    · rw [fourthTail, Set.indicator_of_mem h, show ‖σ.U θ‖ ^ 4 =
        ‖σ.U θ‖ ^ 2 * ‖σ.U θ‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hu (by positivity)
    · rw [fourthTail, Set.indicator_of_notMem h]
      unfold g; positivity
  have hint : (∫ θ in S, σ.fourthTail θ) ≤ a * a * ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2 := by
    refine (setIntegral_mono_on ((σ.int_fourthTail _ _).mono_set
      (Set.sdiff_subset.trans Set.Ioc_subset_Icc_self)) (ig.mono_set Set.sdiff_subset) hs hpt).trans ?_
    refine (setIntegral_mono_set ig (Filter.Eventually.of_forall fun θ => by unfold g; positivity)
      (Filter.Eventually.of_forall fun θ (hθ : θ ∈ S) => hθ.1)).trans_eq ?_
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hh := pg.intervalIntegral_add_eq 0 σ.c0
    rw [zero_add] at hh
    rw [← hh]
    exact intervalIntegral.integral_const_mul _ _
  have hat : a ≤ 1 / t σ.h σ.m ^ 20 := by
    rw [le_div_iff₀ (by positivity)]
    conv_lhs =>
      rhs
      rw [← rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) ht]
    unfold a
    rw [hb.X_eq, ← rpow_mul (by norm_num), ← rpow_natCast _ 20,
      ← rpow_mul (by norm_num), ← rpow_add (by norm_num)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    push_cast; linarith [logb_le_lin ht, hb.t_gt]
  refine (mul_le_mul_of_nonneg_left hint hn.le).trans ?_
  rw [show N σ.h σ.m * (a * a * (∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2)) =
    a * (a * (N σ.h σ.m * ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2)) by ring]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (σ.energy_full hb) ha.le).trans
    (σ.off_small hb)) ha.le).trans ?_
  exact (mul_le_of_le_one_right ha.le (Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (by norm_num))).trans hat

/-- Equation (11), with the cubic cutoff and normalized good distribution. -/
theorem fourth_moment (hb : σ.Basic) (hd : σ.ArcDecay) (ho : σ.OffArc) :
    N σ.h σ.m * (∫ θ in Set.Ioc σ.c0 (σ.c0 + 1), σ.fourthTail θ) ≤
      2 ^ 58 / t σ.h σ.m ^ 20 := by
  have hm : MeasurableSet σ.Marcs :=
    Finset.measurableSet_biUnion _ fun p _ => measurableSet_Icc
  have hsub : σ.Marcs ⊆ Set.Ioc σ.c0 (σ.c0 + 1) :=
    Set.iUnion₂_subset fun p hp => σ.arc_subset hb hp
  have hm' : (∫ θ in σ.Marcs, σ.fourthTail θ) =
      ∑ p ∈ centers σ.Q₀, ∫ θ in σ.arc p, σ.fourthTail θ :=
    integral_biUnion_finset _ (fun p _ => measurableSet_Icc)
      (σ.arcs_disjoint hb) (fun p _ => σ.int_fourthTail _ _)
  rw [← integral_inter_add_sdiff hm ((σ.int_fourthTail _ _).mono_set Set.Ioc_subset_Icc_self),
    Set.inter_eq_right.mpr hsub, hm', mul_add, mul_sum,
    sum_congr rfl (fun _ hp => σ.arc_fourth hb hp)]
  refine (add_le_add ((σ.tail_total4 hb hd).trans (σ.tail_sharp hb)) (σ.off_fourth hb ho)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end Young.Filler.Setup
