import Teravainen.Uniformity
import WithBV.AfterYoung

/-! The fourth moment transfer using only order 17. -/

open Filter Real Review.Lemma1 Young.FD Young.Review Young.FM
noncomputable section
namespace Teravainen

private abbrev exponent : Nat := 31 * 2 ^ 19

private theorem weight_bound (a : Nat) (ha : 1 <= a) :
    Filter.Eventually (fun X : Real => 3 <= log X ^ a /\
      forall m : Nat, |Cz (log X ^ a) m| <= log X) atTop := by
  filter_upwards [ev_log (eventually_ge_atTop 3), ev_euler_le a ha] with X hu he
  have h : 3 <= log X ^ a := hu.trans (by
    have h1 : 1 <= log X := by linarith
    exact le_trans (pow_one _).symm.le (by gcongr))
  refine And.intro h fun m => ?_
  rw [abs_of_nonneg (Cz_nonneg _ _)]
  exact (Cz_le_euler h m).trans he

private theorem scale_bound :
    Filter.Eventually (fun X : Real =>
      60 ^ 6 * 12 * log X ^ 31 <= Real.sqrt (Yof X)) atTop := by
  filter_upwards [ev_log (eventually_ge_atTop (60 ^ 6 * 12)),
    ev_pow_le_Ypow 32 (1/2) (by norm_num)] with X hu he
  have hu0 : 0 <= log X := by linarith
  rw [sqrt_Yof, show log X ^ (9/10:Real) / 2 = 1/2 * log X ^ (9/10:Real) by ring]
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 <= log X ^ 31)).trans
    (by rw [<- pow_succ']; exact he)

private theorem norm_bound {c C : Real} (hc : 0 < c) (hC : 0 < C)
    (h : forall X H w : Real, 2 <= X ^ (5/8+1/8:Real) -> X ^ (5/8+1/8:Real) <= H ->
      H <= X -> 2 <= w -> w <= cutoff X ->
      normI 17 X H (diffT level w) <= C * rate 17 c X w) :
    Filter.Eventually (fun X : Real => forall x H : Real,
      3 * Yof X <= x -> 2 <= x ^ (5/8+1/8:Real) -> x ^ (5/8+1/8:Real) <= H ->
      H <= x -> log X ^ exponent <= cutoff x ->
      normI 17 x H (diffT level (log X ^ exponent)) <= 2 * C / log X ^ 31) atTop := by
  filter_upwards [ev_log (eventually_ge_atTop 1),
    weight_bound exponent (by decide),
    ev_log (ev_pow_le_exp 31 1 (9/10 * c) one_pos (by positivity))]
    with X hu hw he x H hx ha hb hm hwc
  have hu0 : 0 < log X := by linarith
  have hlog := Real.log_le_log (by have := Yof_pos X; positivity) hx
  have hpow := (log3Y_pow_ge hu hc.le).trans
    (Real.rpow_le_rpow (by have := log3Y_ge X; exact le_trans (by positivity) this) hlog hc.le)
  rw [one_mul] at he
  have he' := he.trans (Real.exp_le_exp.mpr hpow)
  refine (h x H _ ha hb hm (by linarith [hw.1]) hwc).trans ?_
  unfold rate saving exponent
  rw [R_tera hu0, Real.exp_neg, <- one_div]
  calc
    _ <= C * (1 / log X ^ 31 + 1 / log X ^ 31) := by gcongr
    _ = _ := by ring

theorem transfer17 (hh : CutoffAt 17 (1/32)) : TransferHyp := by
  cases uniform17 hh with | intro c hc =>
  cases hc.2 with | intro C hC =>
  have cp := hC.1
  refine Exists.intro exponent (And.intro (by decide)
    (Exists.intro (18 * (2 * C * 432 ^ 7 + 2)) (And.intro (by positivity) ?_)))
  filter_upwards [ev_Y_ge (1200 ^ 4), ev_log (eventually_ge_atTop 1),
    ev_log (ev_pow_le_exp exponent 1 (9/10 * (1/10)) one_pos (by norm_num)),
    ev_log11Y, ev_log12Y, weight_bound 12 (by decide), weight_bound exponent (by decide),
    scale_bound, norm_bound hc.1 cp hC.2] with X hy hu hr hl hl' hz hw hs hn S _
  have yp := Yof_pos X
  have up : 0 < log X := by linarith
  have hcut : log X ^ exponent <= cutoff (3 * Yof X) := by
    rw [one_mul] at hr
    exact hr.trans (Real.exp_le_exp.mpr (log3Y_pow_ge hu (by norm_num)))
  have hlm (m : Nat) (hm : (m : Real) <= 11 * Yof X) : |lam m| <= log X := by
    unfold lam
    split
    next hp =>
      have h1 : 1 <= (m : Real) := by exact_mod_cast hp.pos
      rw [abs_of_nonneg (Real.log_nonneg h1)]
      exact (Real.log_le_log (by linarith) hm).trans hl
    next => simpa using up.le
  have hw2 : 2 <= log X ^ exponent := by linarith [hw.1]
  have hcorr : 60 ^ 6 * 12 * log X ^ 31 * (3 * Yof X) ^ (-(1/2 : Real)) <= 1 := by
    rw [Real.rpow_neg (by positivity), <- Real.sqrt_eq_rpow, <- div_eq_mul_inv,
      div_le_one (by positivity)]
    exact hs.trans (Real.sqrt_le_sqrt (by linarith))
  have h2 : 60 ^ 6 * 8 * log X ^ 31 <= Real.sqrt (Yof X) :=
    le_trans (by gcongr; norm_num) hs
  have b := transfer_at (c0 := level) (by linarith) (jfact hy) hu hw2 hcut
    _ S hlm hz.2 hw.2 (by norm_num : (0 : Real) <= 1/2)
    (fun s => False.elim (no_zero hw2 (Nonempty.intro s))) cp.le hn hl' h2 hcorr
  exact b.trans_eq (by ring)

end Teravainen
