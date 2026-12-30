import ListRepair.Tail

/-! Failure probability for one entry of the cubic estimate. -/
open Matrix
noncomputable section
namespace ListRepair

theorem cubic_tail {I : Type*} [Fintype I] [DecidableEq I] {X H : Matrix I I ℚ}
    (hx : ButsonTowers.IsSignMatrix X) {C : ℝ} (hc : 1 ≤ C)
    (ht : 0 < editCount X H) (htc : (editCount X H:ℝ) ≤ C * Fintype.card I)
    {m : ℕ} (hm : 0 < m) (i j : I) :
    uniformMean (fun s : Fin m → Edits X H =>
      if order I / 8 < |(X * (difference X H)ᵀ * X) i j -
        cubicEstimate X (editCount X H) (fun k => (s k).val) i j| then (1:ℝ) else 0) ≤
      2 * Real.exp (-(m:ℝ) / (128*C^2)) := by
  let _ : Nonempty (Edits X H) := Fintype.card_pos_iff.mp ht
  let f (p : Edits X H) : ℝ := (X i p.val.2 * X p.val.1 p.val.2 * X p.val.1 j : ℚ)
  have hf (p : Edits X H) : |f p| ≤ 1 := by
    unfold f
    rw [← Rat.cast_abs,abs_mul,abs_mul,sign_abs hx,sign_abs hx,sign_abs hx]
    norm_num
  have hp : 0 < C := by linarith
  have ht' : 0 < (editCount X H:ℝ) := by exact_mod_cast ht
  have he : ((X * (difference X H)ᵀ * X) i j:ℝ) =
      (editCount X H : ℝ) * uniformMean f := by
    rw [editMean,uniformMean]
    change _ = (editCount X H : ℝ) * ((∑ p, f p) / editCount X H)
    rw [mul_div_cancel₀ _ ht'.ne',Rat.cast_sum]
  have ha : -(m:ℝ) / (128*C^2) = -(m:ℝ) * (1/(8*C))^2 / 2 := by
    field_simp
    ring
  rw [ha]
  refine le_trans (uniformMean_mono ?_) (uniform_tail f hf hm (by positivity : 0 < 1/(8*C)))
  intro s
  split
  · rename_i h
    rw [ite_eq_left]
    have h' := (Rat.cast_lt (K := ℝ)).mpr h
    rw [Rat.cast_abs,Rat.cast_sub,he] at h'
    have he' : (cubicEstimate X (editCount X H) (fun k => (s k).val) i j:ℝ) =
        (editCount X H:ℝ) * ((∑ k, f (s k)) / m) := by simp [cubicEstimate,f]
    rw [he',← mul_sub,abs_mul,abs_of_pos ht',abs_sub_comm] at h'
    simp only [order,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at h'
    apply le_of_mul_le_mul_left _ ht'
    refine le_trans ?_ h'.le
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · split <;> norm_num

theorem cubic_union {I : Type*} [Fintype I] [DecidableEq I] {X H : Matrix I I ℚ}
    (hx : ButsonTowers.IsSignMatrix X) {C : ℝ} (hc : 1 ≤ C)
    (ht : 0 < editCount X H) (htc : (editCount X H:ℝ) ≤ C * Fintype.card I)
    {m : ℕ} (hm : 0 < m) :
    uniformMean (fun s : Fin m → Edits X H =>
      if ∃ i j, order I / 8 < |(X * (difference X H)ᵀ * X) i j -
        cubicEstimate X (editCount X H) (fun k => (s k).val) i j| then (1:ℝ) else 0) ≤
      2 * (Fintype.card I:ℝ)^2 * Real.exp (-(m:ℝ) / (128*C^2)) := by
  let bad (s : Fin m → Edits X H) (p : I × I) := order I / 8 <
    |(X * (difference X H)ᵀ * X) p.1 p.2 -
      cubicEstimate X (editCount X H) (fun k => (s k).val) p.1 p.2|
  let f (s : Fin m → Edits X H) (p : I × I) : ℝ := if bad s p then 1 else 0
  have hnn (s : Fin m → Edits X H) (p : I × I) (_ : p ∈ Finset.univ) : 0 ≤ f s p := by
    unfold f
    split <;> norm_num
  refine le_trans (b := uniformMean (fun s => ∑ p, f s p)) (uniformMean_mono ?_) ?_
  · intro s
    split
    · rename_i h
      obtain ⟨i,j,hij⟩ := h
      have he : bad s (i,j) := hij
      exact le_trans (by simp [f,he]) (Finset.single_le_sum (hnn s) (Finset.mem_univ (i,j)))
    · exact Finset.sum_nonneg (hnn s)
  · have he : uniformMean (fun s => ∑ p, f s p) = ∑ p, uniformMean (fun s => f s p) := by
      unfold uniformMean
      rw [Finset.sum_comm,Finset.sum_div]
    rw [he]
    have h (p : I × I) (_ : p ∈ Finset.univ) :
        uniformMean (fun s => f s p) ≤ 2 * Real.exp (-(m:ℝ) / (128*C^2)) :=
      cubic_tail hx hc ht htc hm p.1 p.2
    refine (Finset.sum_le_sum h).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
    ring

end ListRepair
