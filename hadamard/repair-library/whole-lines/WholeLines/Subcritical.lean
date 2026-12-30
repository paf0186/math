import WholeLines.Frame

open Finset Matrix Filter Topology
noncomputable section
namespace WholeLines
open Draw Classical

section Probability
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem both_le_left {r c : ℕ} (P : Finset I → Finset I → Prop) (Q : Finset I → Prop)
    (h : ∀ R C, R.card = r → C.card = c → P R C → Q R) :
    both r c P ≤ uniform r Q := by
  have e := both_union P (fun R C => Q R ∧ True) (fun _ _ => False)
    (r := r) (c := c) (fun R C hr hc hp => Or.inl ⟨h R C hr hc hp,trivial⟩)
  rw [both_independent r c Q (fun _ => True),
    show both r c (fun _ _ : Finset I => False) = 0 by simp [both,ind], add_zero] at e
  exact e.trans (mul_le_of_le_one_right (uniform_bounds r Q).1 (uniform_bounds _ _).2)

omit [DecidableEq I] in
theorem complement_both {r c : ℕ} (hr : r ≤ Fintype.card I) (hc : c ≤ Fintype.card I)
    (P : Finset I → Finset I → Prop) : both r c (fun R C => ¬P R C) + both r c P = 1 := by
  have h (R C : Finset I) : ind (¬P R C) + ind (P R C) = 1 := by
    by_cases hp : P R C <;> simp [ind,hp]
  have hr' := Nat.choose_pos hr
  have hc' := Nat.choose_pos hc
  unfold both
  rw [← add_div,← sum_add_distrib]
  simp_rw [← sum_add_distrib, h]
  simp [div_self,hr'.ne',hc'.ne']

end Probability

section Ordered
variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}

theorem mass_markov (hh : ButsonTowers.IsHadamard H) {r : ℕ} (hr : r ≤ Fintype.card I) :
    uniform r (fun R => 1/4 ≤ frameMass H R) ≤ 4*(r:ℝ)^4/Fintype.card I := by
  have hp : 0 < (Fintype.card I : ℚ) := by exact_mod_cast hh.1
  have he := subset_mean_tail_le r (frameMass H)
    (fun R => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (t := 1/4) (by norm_num)
  have hm : subsetMean r (frameMass H) =
      inclusion (Fintype.card I) r 4 * (Fintype.card I).choose 2 * (order I / 2 - 1) :=
    sampled_frobenius_mean hh r hr
  rw [hm] at he
  rw [uniform_eq_mean]
  have h : inclusion (Fintype.card I) r 4 * (Fintype.card I).choose 2 * (order I / 2 - 1) /
      (1/4) ≤ 4*(r:ℚ)^4/Fintype.card I := by
    have hc : ((Fintype.card I).choose 2:ℚ) ≤ (Fintype.card I : ℚ)^2 := by
      exact_mod_cast Nat.choose_le_pow _ _
    have hi := inclusion_nonneg (Fintype.card I) r 4
    calc
      _ ≤ (((r:ℚ)/Fintype.card I)^4 * (order I)^2 * order I) / (1/4) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (show order I / 2 - 1 ≤ order I by
          unfold order; linarith) (by positivity : 0 ≤ inclusion (Fintype.card I) r 4 *
            (Fintype.card I).choose 2)).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul (inclusion_le_pow hr 4) hc
          (by positivity) (by positivity)) hp.le
      _ = _ := by unfold order; field_simp
  rw [← show ((4*(r:ℚ)^4/Fintype.card I : ℚ) : ℝ) = 4*(r:ℝ)^4/Fintype.card I by push_cast; rfl]
  apply Rat.cast_le.mpr
  refine le_trans (le_of_eq ?_) (he.trans h)
  congr 1
  funext R
  simp

theorem ambiguity_bound_ordered (hh : ButsonTowers.IsHadamard H) {r c : ℕ}
    (hr : r ≤ Fintype.card I) (hc : c ≤ Fintype.card I) (hrc : r*c < Fintype.card I)
    (hs : 2*c*(1+r.choose 2) < Fintype.card I) (ht : 2*r*(1+c.choose 2) < Fintype.card I) :
    both r c (Ambiguous H) ≤ 4*(r:ℝ)^4/Fintype.card I + 4*(c:ℝ)^4/Fintype.card I := by
  let P (R _ : Finset I) := 1/4 ≤ frameMass H R
  let Q (C _ : Finset I) := 1/4 ≤ frameMass H.transpose C
  have he : both r c (Ambiguous H) ≤ both r c P + both r c (fun R C => Q C R) := by
    apply both_union
    intro R C hR hC ha
    subst r c
    by_contra! hn
    exact unique_of_borders hh hrc (lines_of_mass hh hs (le_of_not_ge hn.1))
      (lines_of_mass (had_transpose hh) ht (le_of_not_ge hn.2)) ha
  rw [both_transpose r c Q] at he
  exact he.trans (add_le_add ((both_le_left P _ (fun _ _ _ _ h => h)).trans (mass_markov hh hr))
    ((both_le_left Q _ (fun _ _ _ _ h => h)).trans (mass_markov (had_transpose hh) hc)))

end Ordered

theorem ambiguity_bound {I : Type*} [Fintype I] [d : DecidableEq I] {H : Matrix I I ℚ}
    (hh : ButsonTowers.IsHadamard H) {r c : ℕ}
    (hr : r ≤ Fintype.card I) (hc : c ≤ Fintype.card I) (hrc : r*c < Fintype.card I)
    (hs : 2*c*(1+r.choose 2) < Fintype.card I) (ht : 2*r*(1+c.choose 2) < Fintype.card I) :
    both r c (Ambiguous H) ≤ 4*(r:ℝ)^4/Fintype.card I + 4*(c:ℝ)^4/Fintype.card I := by
  let e := Fintype.equivFin I
  let o : LinearOrder I := LinearOrder.lift' e e.injective
  have hd : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  exact ambiguity_bound_ordered hh hr hc hrc hs ht


theorem frame_size {x C : ℝ} {n r c : ℕ} (hx : 1 ≤ x) (hC : 0 ≤ C)
    (hk : 2*C*(1+C^2) < x) (hn : (n:ℝ) = x^4)
    (hr : (r:ℝ) ≤ C*x) (hc : (c:ℝ) ≤ C*x) : 2*c*(1+r.choose 2) < n := by
  have hp : 0 < x := by linarith
  have h : (r.choose 2:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow _ _
  have h' : 1+(r.choose 2:ℝ) ≤ (1+C^2)*x^2 := by
    nlinarith [sq_le_sq₀ (Nat.cast_nonneg r) (by positivity : 0 ≤ C*x) |>.mpr hr]
  have hs : 2*(c:ℝ)*(1+r.choose 2) < (n:ℝ) := by
    calc
      _ ≤ 2*(C*x)*((1+C^2)*x^2) := by gcongr
      _ = 2*C*(1+C^2)*x^3 := by ring
      _ < x*x^3 := mul_lt_mul_of_pos_right hk (by positivity)
      _ = _ := by rw [hn]; ring
  exact_mod_cast hs

theorem subcritical_uniqueness {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (H : ∀ k, Matrix (I k) (I k) ℚ) (r c : ℕ → ℕ) (hh : ∀ k, ButsonTowers.IsHadamard (H k))
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hn : ∀ᶠ k in atTop, (Fintype.card (I k) : ℝ) = (x k)^4)
    (hr : Tendsto (fun k => (r k:ℝ) / x k) atTop (𝓝 0))
    (hc : Tendsto (fun k => (c k:ℝ) / x k) atTop (𝓝 0)) :
    Tendsto (fun k => uniqueProbability (H k) (r k) (c k)) atTop (𝓝 1) := by
  have hb : ∀ᶠ k in atTop, r k ≤ Fintype.card (I k) ∧ c k ≤ Fintype.card (I k) ∧
      both (r k) (c k) (Ambiguous (H k)) ≤
        4*((r k:ℝ)/x k)^4 + 4*((c k:ℝ)/x k)^4 := by
    filter_upwards [hn,hx.eventually (eventually_ge_atTop 12),
      hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with k hk hk' ha hb
    have hp : 0 < x k := by linarith
    have ha' := ((div_lt_iff₀ hp).mp ha).le
    have hb' := ((div_lt_iff₀ hp).mp hb).le
    obtain ⟨_,hs,ht,hu⟩ := critical_sizes hk' (by linarith) (by norm_num) hk ha' hb'
    refine ⟨by omega, by omega, ?_⟩
    have h := ambiguity_bound (hh k) (by omega : r k ≤ _) (by omega : c k ≤ _) hu
      (frame_size (by linarith) (by norm_num) (by linarith) hk ha' hb')
      (frame_size (by linarith) (by norm_num) (by linarith) hk hb' ha')
    simpa only [hk,div_pow, mul_div_assoc] using h
  have hm : Tendsto (fun k => 4*((r k:ℝ)/x k)^4 + 4*((c k:ℝ)/x k)^4) atTop (𝓝 0) := by
    simpa using ((hr.pow 4).const_mul 4).add ((hc.pow 4).const_mul 4)
  have hl : Tendsto (fun k => both (r k) (c k) (Ambiguous (H k))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => both_nonneg _ _ _)
      (hb.mono fun _ h => h.2.2) hm
  have hg := (tendsto_const_nhds (x := (1:ℝ))).sub hl
  rw [sub_zero] at hg
  apply hg.congr'
  filter_upwards [hb] with k hk
  exact (sub_eq_iff_eq_add.mpr (complement_both hk.1 hk.2.1 (Ambiguous (H k))).symm)

end WholeLines
