import WholeLines.Control
import WholeLines.CycleSampling

/-! Uniform estimates at the fourth-root scale. -/
open Finset Matrix Filter Topology
noncomputable section
namespace WholeLines
open Draw

theorem critical_term {n r x K : ℝ} (hx : 1 ≤ x) (hn : n = x^4)
    (hr0 : 0 ≤ r) (hr : r ≤ K*x) (a b d : ℕ) (hab : 4*a+b+d ≤ 4*b) :
    n^a*(r/n)^b ≤ K^b/x^d := by
  have hx' : 0 < x := by linarith
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (hr0.trans hr) hx'
  subst n
  rw [div_pow, ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (x^4)^a * (K*x)^b * x^d := by gcongr
    _ = K^b * x^(4*a+b+d) := by rw [pow_add,pow_add,pow_mul,mul_pow]; ring
    _ ≤ K^b * x^(4*b) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) (by positivity)
    _ = _ := by rw [pow_mul]

theorem erased_rate {n r c : ℕ} {x K : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K)
    (hn : (n:ℝ) = x^4) (hr : (r:ℝ) ≤ K*x) (hc : (c:ℝ) ≤ K*x) :
    (erasedRatio n r c : ℝ)^2 ≤ (K*(1+K^2))^2/x^2 := by
  have hp : 0 < x := by linarith
  have h : (r.choose 2:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow _ _
  have h' : 1+(r.choose 2:ℝ) ≤ (1+K^2)*x^2 := by
    nlinarith [sq_le_sq₀ (Nat.cast_nonneg r) (by positivity : 0 ≤ K*x) |>.mpr hr]
  rw [← div_pow]
  unfold erasedRatio
  push_cast
  rw [hn]
  apply pow_le_pow_left₀ (by positivity)
  refine (div_le_div_of_nonneg_right (mul_le_mul hc h' (by positivity)
    (by positivity)) (by positivity : 0 ≤ x^4)).trans ?_
  field_simp
  exact le_rfl

def defectConstant (K : ℝ) := 2*K^5 + 3*K^6 + 4*K^7 + 12*K^8 + (K*(1+K^2))^2

variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}
  {r c : ℕ} {x K : ℝ}

theorem defect_mean (hh : ButsonTowers.IsHadamard H) (hrn : r ≤ Fintype.card I) (c : ℕ) :
    let n : ℝ := Fintype.card I
    let p := (r:ℝ)/n
    (subsetMean r (defect H r c) : ℝ) ≤ 2*n^3*p^5 + 2*n^4*p^6 + n^3*p^6 +
      4*n^3*p^7 + 12*n^5*p^8 + (erasedRatio (Fintype.card I) r c : ℝ)^2 := by
  dsimp only
  have hD := (Rat.cast_le (K := ℝ)).mpr (sampled_double_mass_mean_le hh r hrn)
  have hF := (Rat.cast_le (K := ℝ)).mpr (sampled_offdiag_mean_le hh r hrn)
  simp only [order,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_ofNat] at hD hF
  have he : subsetMean r (defect H r c) = subsetMean r (sampledDoubleMass H) +
      subsetMean r (sampledOffdiagSq H) + (erasedRatio (Fintype.card I) r c)^2 :=
    subset_mean_sum_constant hrn _ _ _
  rw [he,Rat.cast_add,Rat.cast_add,Rat.cast_pow]
  linarith only [hD,hF]

theorem defect_mean_rate (hh : ButsonTowers.IsHadamard H) (hrn : r ≤ Fintype.card I)
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hn : (Fintype.card I:ℝ) = x^4)
    (hr : (r:ℝ) ≤ K*x) (hc : (c:ℝ) ≤ K*x) :
    (subsetMean r (defect H r c) : ℝ) ≤ defectConstant K / x^2 := by
  have h := critical_term hx hn (Nat.cast_nonneg r) hr
  refine (defect_mean hh hrn c).trans ?_
  unfold defectConstant
  simp only [add_div,mul_div_assoc]
  linarith only [h 3 5 2 (by decide), h 4 6 2 (by decide), h 3 6 2 (by decide),
    h 3 7 2 (by decide), h 5 8 2 (by decide), erased_rate hx hK hn hr hc]

theorem exception_mean_rate (hh : ButsonTowers.IsHadamard H) (hrn : r ≤ Fintype.card I)
    (hx : 1 ≤ x) (hn : (Fintype.card I:ℝ) = x^4) (hr : (r:ℝ) ≤ K*x) :
    (subsetMean r (fun R => ((sampledExceptional H R).card : ℚ)) : ℝ) ≤ 4*K^4 := by
  have h := (Rat.cast_le (K := ℝ)).mpr (sampled_exceptional_count_mean_le hh r hrn)
  simp only [order,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at h
  have e := critical_term hx hn (Nat.cast_nonneg r) hr 3 4 0 (by decide)
  rw [pow_zero,div_one] at e
  linarith only [h,e]

def controlConstant (K : ℝ) :=
  4*K^4 + 2560000000*(K+1)*defectConstant K

theorem control_rate (hh : ButsonTowers.IsHadamard H) (hrn : r ≤ Fintype.card I)
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hn : (Fintype.card I:ℝ) = x^4)
    (hr : (r:ℝ) ≤ K*x) (hc : (c:ℝ) ≤ K*x) {y : ℝ} (hy : 1 ≤ y) (hyx : y^2 = x) :
    uniform r (fun R => ¬Controlled H r c R) ≤ controlConstant K / y := by
  have hp : 0 < y := by linarith
  have hx' : 0 < x := by linarith
  have h0 : 0 ≤ defectConstant K := by unfold defectConstant; positivity
  refine (control_probability H r c hp).trans ?_
  have hA := mul_le_mul_of_nonneg_left (exception_mean_rate hh hrn hx hn hr)
    (inv_nonneg.mpr hp.le)
  have hB := mul_le_mul_of_nonneg_left (defect_mean_rate hh hrn hx hK hn hr hc)
    (by positivity : 0 ≤ 1280000000 * (r+1:ℝ) * (y+1))
  have hG : 1280000000 * (r+1:ℝ) * (y+1) ≤ 1280000000 * ((K+1)*x) * (2*y) := by
    gcongr <;> nlinarith
  refine (add_le_add hA (hB.trans (mul_le_mul_of_nonneg_right hG (by positivity)))).trans ?_
  unfold controlConstant
  rw [← hyx]
  field_simp
  ring_nf
  exact le_rfl


def spanConstant (K : ℝ) := controlConstant K + 96*(K^7 + K^6 + K^5) + 4*K^5

theorem event_rate {n r c : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K) (hn : n = x^4)
    (hr0 : 0 ≤ r) (hc0 : 0 ≤ c) (hr : r ≤ K*x) (hc : c ≤ K*x)
    {y : ℝ} (hy : 1 ≤ y) (hyx : y^2 = x) :
    controlConstant K / y +
      (96*(n^5*(r/n)^7 + n^4*(r/n)^6 + n^3*(r/n)^5) + 4*n^3*(r/n)^4*(c/n)) ≤
      spanConstant K / y := by
  have h := critical_term hx hn hr0 hr
  have ha := h 5 7 1 (by decide)
  have hb := h 4 6 1 (by decide)
  have hd := h 3 5 1 (by decide)
  have he := h 3 4 0 (by decide)
  have hf := critical_term hx hn hc0 hc 0 1 1 (by decide)
  simp only [pow_zero,pow_one,div_one,one_mul] at ha hb hd he hf
  have hp : 0 < y := by linarith
  have hn' : 0 < n := hn.symm ▸ pow_pos (by linarith) _
  have hh := mul_le_mul he hf (by positivity) (by positivity)
  have hz : (96*(K^7+K^6+K^5)+4*K^5)/x ≤ (96*(K^7+K^6+K^5)+4*K^5)/y :=
    div_le_div_of_nonneg_left (by positivity) hp (by nlinarith)
  unfold spanConstant
  rw [add_assoc (controlConstant K),add_div (controlConstant K)]
  apply add_le_add_right
  refine le_trans ?_ hz
  simp only [div_eq_mul_inv] at ha hb hd hh ⊢
  linarith only [ha,hb,hd,hh]

theorem extra_union {r c : ℕ}
    (h : ∀ R C, R.card = r → C.card = c → Controlled H r c R →
      Separated H R → Witnesses H R C → ¬extraLine H R C) :
    both r c (extraLine H) ≤ uniform r (fun R => ¬Controlled H r c R) +
      (uniform r (fun R => ¬Separated H R) + both r c (fun R C => ¬Witnesses H R C)) := by
  let P (R _ : Finset I) := ¬Controlled H r c R
  let Q (R _ : Finset I) := ¬Separated H R
  let W (R C : Finset I) := ¬Witnesses H R C
  have hh : both r c (extraLine H) ≤ both r c P + both r c (fun R C => Q R C ∨ W R C) := by
    apply both_union
    intro R C hR hC he
    unfold P Q W
    by_contra! hg
    exact h R C hR hC hg.1 hg.2.1 hg.2.2 he
  exact hh.trans (add_le_add (both_le_left P _ (fun _ _ _ _ h => h))
    ((both_union _ Q W (fun _ _ _ _ h => h)).trans
      (add_le_add (both_le_left Q _ (fun _ _ _ _ h => h)) le_rfl)))

end WholeLines
