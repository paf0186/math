import Teravainen.Uniformity
import WithBV.AfterYoung

/-! The eighteen-form application using only order 17. -/

open Filter Real Review.Almost Review.Lemma1
noncomputable section
namespace Teravainen

private theorem eventually_log (m : Nat) {a : Real} (ha : 0 < a) (D : Real) :
    Filter.Eventually (fun n : Nat => D * Real.log (Lg n) ^ m <= Lg n ^ a) atTop := by
  have t := ((lim_log_pow m a ha).const_mul D).comp tendsto_Lg
  filter_upwards [t.eventually (gt_mem_nhds (show D * 0 < 1 by simp)),
    tendsto_Lg.eventually (eventually_gt_atTop 0)] with n h hn
  change D * (Real.log (Lg n) ^ m * Lg n ^ (-a)) < 1 at h
  rw [Real.rpow_neg hn.le, <- mul_assoc, <- div_eq_mul_inv,
    div_lt_one (Real.rpow_pos_of_pos hn a)] at h
  exact h.le

-- The port writes the spacing and its two lemmas with capital delta.
local macro "port_const" s:str : term => return Lean.mkIdent s.getString.toName
private abbrev spacing := port_const "Review.Almost.\u0394"

private theorem main_bound (n : Nat) (hy : 1 <= Y n) :
    M0r (spacing n) (Nn n) (Y n) <=
      (35 ^ 7 * 2 ^ 17) * (Y n ^ 7 / (spacing n : Real) ^ 6) := by
  have hd := (port_const "Review.Almost.\u0394_pos") n
  refine (M0r_le _ _ hd _).trans ?_
  rw [<- mul_div_assoc, show (35 : Real) ^ 7 * 2 ^ 17 * Y n ^ 7 =
    (35 * Y n) ^ 7 * 2 ^ 17 by ring]
  have := twoN_le n hy
  gcongr

theorem weak17 (h : UniformAt 17 (1/8)) : Lemma1Weak := by
  cases h with | intro c hc =>
  cases hc.2 with | intro C hC =>
  refine Exists.intro (35 ^ 7 * 2 ^ 17) (And.intro (by positivity) ?_)
  intro z hz eps he
  have t := (tendsto_Ffun z C c 1 hc.1 one_pos).comp tendsto_Lg
  have hK := K1z_pos z
  have hd := port_const "Review.Lemma1.ev_\u0394_le"
  filter_upwards [t.eventually (gt_mem_nhds he), ev_Y_sq, hd,
    tendsto_Lg.eventually_ge_atTop (70 ^ 4),
    tendsto_Lg.eventually_ge_atTop (100 * ((z : Real) + 1)),
    (Real.tendsto_log_atTop.comp tendsto_Lg).eventually_ge_atTop 1,
    eventually_log 3 one_pos (4 * K1z z + 4),
    eventually_log 1 (by norm_num : (0 : Real) < 1/10) C1]
    with n hf hy hstep hl hz' hlog h3 h10
  have hy1 : 1 <= Y n := by rw [Y_eq]; exact Real.one_le_exp (by linarith)
  refine Exists.intro (M0r (spacing n) (Nn n) (Y n)) (And.intro (M0r_nonneg _ _ _)
    (And.intro (main_bound n hy1) ?_))
  intro s
  rw [Real.rpow_one] at h3
  rw [pow_one] at h10
  have b := sigma_final (c0 := level) (w0 := 2) hc.1 hC.1 one_pos hC.2
    (by
      intro w hw m _
      rw [siegel_eq hw, sub_self, norm_zero]
      exact mul_nonneg (cramer_nonneg _ _) (Real.rpow_nonneg (by positivity) _))
    hz hl hz' (by linarith) hlog hstep
    (by field_simp; linarith only [h3])
    h10 (by nlinarith only [hy, hy1]) s
  refine b.trans ?_
  rw [mul_comm eps]
  exact mul_le_mul_of_nonneg_left hf.le (by have := Y_pos n; positivity)

theorem forms17 (h : CutoffAt 17 (1/32)) : Forms18 :=
  forms18_of_weak (weak17 (uniform17 h))

end Teravainen
