import WholeLines.Limits

/-! The normalizing factors and the two avoidance probabilities in the Walsh graph law. -/

open Filter Topology Identification
noncomputable section
namespace WholeLines
open Draw

private theorem sub_const_ratio_limit {t : ℕ → ℕ} {x : ℕ → ℝ} {u : ℝ}
    (hx : Tendsto x atTop atTop)
    (ht : Tendsto (fun k => (t k : ℝ) / x k) atTop (𝓝 u)) (m : ℕ) :
    Tendsto (fun k => ((t k - m : ℕ) : ℝ) / x k) atTop (𝓝 u) := by
  have hdiff : Tendsto (fun k => (t k : ℝ) / x k - ((t k - m : ℕ) : ℝ) / x k)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop hx (a := (m : ℝ)))
    · filter_upwards [hx.eventually (eventually_ge_atTop 0)] with k hk
      rw [← sub_div]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.sub_le (t k) m)) hk
    · filter_upwards [hx.eventually (eventually_ge_atTop 0)] with k hk
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hk
      have hh : (t k : ℝ) ≤ ((t k - m : ℕ) : ℝ) + (m : ℝ) := by
        exact_mod_cast (show t k ≤ t k - m + m by omega)
      linarith
  simpa only [sub_zero, sub_sub_cancel] using ht.sub hdiff

private theorem falling_ratio_limit {t : ℕ → ℕ} {x : ℕ → ℝ} {u : ℝ}
    (hx : Tendsto x atTop atTop)
    (ht : Tendsto (fun k => (t k : ℝ) / x k) atTop (𝓝 u)) (m : ℕ) :
    Tendsto (fun k => ((t k).descFactorial m : ℝ) / (x k)^m) atTop (𝓝 (u^m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := (sub_const_ratio_limit hx ht m).mul ih
    simpa only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', div_mul_div_comm] using hh

private theorem fourth_power_atTop {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => (x k)^4) atTop atTop :=
  (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0) (α := ℝ)).comp hx

private theorem ratio_bound {t : ℕ → ℕ} {x : ℕ → ℝ} {u : ℝ}
    (hx : Tendsto x atTop atTop)
    (ht : Tendsto (fun k => (t k : ℝ) / x k) atTop (𝓝 u)) :
    ∀ᶠ k in atTop, (t k : ℝ) ≤ (|u|+1) * x k := by
  have hu : u < |u|+1 := by linarith [le_abs_self u]
  filter_upwards [ht.eventually (gt_mem_nhds hu), hx.eventually (eventually_gt_atTop 0)]
    with k hk hpos
  exact ((div_lt_iff₀ hpos).mp hk).le

theorem walsh_eventually_sample_size {n t : ℕ → ℕ} {x : ℕ → ℝ} {u : ℝ}
    (hx : Tendsto x atTop atTop) (hn : ∀ k, (n k : ℝ) = (x k)^4)
    (ht : Tendsto (fun k => (t k : ℝ) / x k) atTop (𝓝 u)) :
    ∀ᶠ k in atTop, 12 ≤ n k ∧ t k ≤ n k := by
  have hK : 0 ≤ |u|+1 := by positivity
  filter_upwards [hx.eventually (eventually_ge_atTop 12),
    hx.eventually (eventually_ge_atTop (|u|+1+1)), ratio_bound hx ht] with k hk hku htk
  obtain ⟨hnk, hs, _⟩ := critical_sizes hk hku hK (hn k) htk htk
  exact ⟨hnk, by omega⟩

/-- The factor converting the insertion experiment to the uniformly ordered mass. -/
def walshInsertionFactor (n r a : ℕ) : ℝ :=
  ((n : ℝ)^(3*a) * (r.descFactorial (4*a) : ℝ)) /
    (24^a * (a.factorial : ℝ) * ((n-r+4*a).descFactorial (4*a) : ℝ))

theorem walsh_insertion_factor_limit (a : ℕ) {n r : ℕ → ℕ} {x : ℕ → ℝ} {u : ℝ}
    (hx : Tendsto x atTop atTop) (hn : ∀ k, (n k : ℝ) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u)) :
    Tendsto (fun k => walshInsertionFactor (n k) (r k) a) atTop
      (𝓝 ((u^4/24)^a / a.factorial)) := by
  have hx4 := fourth_power_atTop hx
  have hrn : Tendsto (fun k => (r k : ℝ) / (x k)^4) atTop (𝓝 0) := by
    have hi : Tendsto (fun k => (x k)^3) atTop atTop :=
      (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0) (α := ℝ)).comp hx
    have hh := hr.mul (tendsto_inv_atTop_zero.comp hi)
    rw [mul_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall fun k => by simp [pow_succ', div_eq_mul_inv, mul_assoc]
  have hadd : Tendsto (fun k => (4*a : ℝ) / (x k)^4) atTop (𝓝 0) :=
    hx4.const_div_atTop _
  have htop : Tendsto (fun k => ((n k-r k+4*a : ℕ) : ℝ) / (x k)^4) atTop (𝓝 1) := by
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrn).add hadd
    simp only [sub_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [walsh_eventually_sample_size hx hn hr,
      hx.eventually (eventually_gt_atTop 0)] with k hk hxk
    rw [Nat.cast_add, Nat.cast_sub hk.2, Nat.cast_mul, Nat.cast_ofNat, hn, add_div, sub_div,
      div_self (by positivity : (x k)^4 ≠ 0)]
  have hnum := falling_ratio_limit hx hr (4*a)
  have hden := falling_ratio_limit hx4 htop (4*a)
  rw [one_pow] at hden
  have hd := (hnum.div hden one_ne_zero).div_const (24^a * (a.factorial : ℝ))
  rw [div_one, pow_mul, ← div_div, ← div_pow] at hd
  apply hd.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    walsh_eventually_sample_size hx hn hr] with k hxk hk
  unfold walshInsertionFactor
  rw [hn]
  have hnz : (((n k-r k+4*a).descFactorial (4*a) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : 4*a ≤ n k-r k+4*a)).ne'
  change ((↑((r k).descFactorial (4*a)) / (x k)^(4*a)) /
    (↑((n k-r k+4*a).descFactorial (4*a)) / ((x k)^4)^(4*a))) / _ = _
  have hp : ((x k)^4)^(4*a) = (x k)^(4*a) * ((x k)^4)^(3*a) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hp]
  field_simp

/-- Removing a fixed number of lines has no effect on the avoidance limit. -/
theorem walsh_remainder_avoidance_limit (d e r : ℕ → ℕ) (m : ℕ)
    {x : ℕ → ℝ} {u : ℝ} (hx : Tendsto x atTop atTop)
    (hn : ∀ k, (2:ℝ)^(d k + e k) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u)) :
    Tendsto (fun k => uniform (r k-m) (free (closedSets (walsh (d k) (e k)))))
      atTop (𝓝 (Real.exp (-(u^4/24)))) := by
  let n k := Fintype.card (Labels (d k) (e k))
  have hn' (k : ℕ) : (n k : ℝ) = (x k)^4 := by
    simp only [n, card_labels, Nat.cast_pow, Nat.cast_ofNat, hn]
  have hs := sub_const_ratio_limit hx hr m
  have hm := (walsh_mean_limit d e (fun k => r k-m) hx hn hs).neg.rexp
  have he := err_tendsto (n := n) hx (show 0 ≤ |u|+1 by positivity)
    (Eventually.of_forall hn') (ratio_bound hx hs)
  have hd : Tendsto (fun k => uniform (r k-m) (free (closedSets (walsh (d k) (e k)))) -
      Real.exp (-mean (n k) (r k-m) (closedSets (walsh (d k) (e k))).card))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
    filter_upwards [walsh_eventually_sample_size hx hn' hs] with k hk
    exact exact_avoidance (closed_packing (walsh_hadamard _ _)) hk.1 _ hk.2
  simpa only [n, sub_add_cancel, zero_add] using hd.add hm

/-- For a fixed number of inserted planes, all collision and extra-plane errors vanish. -/
theorem walsh_remainder_error_limit (C : ℝ) (m : ℕ) {n r : ℕ → ℕ}
    {x : ℕ → ℝ} {u : ℝ} (hx : Tendsto x atTop atTop)
    (hn : ∀ k, (n k : ℝ) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u)) :
    Tendsto (fun k => C * (((r k-m : ℕ) : ℝ)+1)^3 / n k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => 1 / x k) atTop (𝓝 (0 : ℝ)) :=
    hx.const_div_atTop 1
  have h := ((((sub_const_ratio_limit hx hr m).add h1).pow 3).const_mul C).mul h1
  rw [add_zero, mul_zero] at h
  apply h.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with k hk
  rw [hn, ← add_div]
  field_simp

theorem walsh_insertion_factor_eq_choose {n r a : ℕ} (hr : r ≤ n) (ha : 4*a ≤ r) :
    walshInsertionFactor n r a =
      (n : ℝ)^(3*a) * (n.choose (r-4*a) : ℝ) / (24^a * a.factorial * n.choose r) := by
  have h (m : ℕ) (hm : m ≤ r) :
      n.choose r * r.descFactorial m =
        n.choose (r-m) * (n-r+m).descFactorial m := by
    have he := Nat.choose_mul (n := n) (k := r) (s := r-m) (by omega)
    rw [← Nat.choose_symm (by omega : r-m ≤ r),
      show r-(r-m) = m by omega, show n-(r-m) = n-r+m by omega] at he
    simp only [Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = m.factorial * (n.choose r * r.choose m) := by ac_rfl
      _ = _ := by rw [he]; ac_rfl
  have hc : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have hf : ((n-r+4*a).descFactorial (4*a) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : 4*a ≤ n-r+4*a)).ne'
  have he : (n.choose r : ℝ) * (r.descFactorial (4*a) : ℝ) =
      (n.choose (r-4*a) : ℝ) * ((n-r+4*a).descFactorial (4*a) : ℝ) := by
    exact_mod_cast h (4*a) ha
  unfold walshInsertionFactor
  field_simp
  linear_combination (n : ℝ)^(3*a) * he

theorem walsh_insertion_factor_eq_zero {n r a : ℕ} (h : r < 4*a) :
    walshInsertionFactor n r a = 0 := by
  simp [walshInsertionFactor, Nat.descFactorial_eq_zero_iff_lt.mpr h]

end WholeLines
