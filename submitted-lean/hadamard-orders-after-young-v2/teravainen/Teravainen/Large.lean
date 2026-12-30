import Teravainen.Blocks
import Teravainen.Lengths
import TeraSieve

/-! Comparison and block extension for T Theorem 1.1. -/

open Real Review.Lemma1
noncomputable section
namespace Teravainen

variable {k : Nat} {d c Y X L H w : Real}

/-- T (6.14) on blocks with a factor of two to spare for rounding. -/
theorem compare_models (hk : 2 <= k) (hd : 0 < d) :
    exists C : Real, 0 < C /\ exists U : Real, 3 <= U /\
      forall Y L w : Real, U <= Y -> ShortBlock d Y L ->
        2 <= w -> w <= cutoff Y ->
        normI k Y L (complexify (fun n => model (cutoff Y) n - model w n)) <=
          C * saving k w := by
  cases mixedModels k hk d hd with | intro C hC =>
  cases hC.2 with | intro U hu =>
  refine Exists.intro (2*(C+1)) (And.intro (by linarith [hC.1])
    (Exists.intro U (And.intro hu.1 ?_)))
  intro Y L w hy hb hw hwc
  have hf := hb.facts (by linarith [hu.1]) hd
  have hm := hu.2 Y (Int.floor Y) (seg Y L).card w (cutoff Y) hy
    (Int.lt_floor_add_one Y).le hf.2.2.2.2.2 hf.2.2.2.1 hf.2.2.2.2.1 hw hwc le_rfl
  simp only [<- seg_eq (X := Y) (show 0 <= L by linarith [hf.1])] at hm
  exact model_comparison (by omega) hw hC.1 hf.1 hm

def rate (k : Nat) (c X w : Real) : Real :=
  saving k w + Real.exp (-(Real.log X ^ c))

theorem rate_pos (k : Nat) (c X : Real) (hw : 0 < w) : 0 < rate k c X w :=
  add_pos (saving_pos k hw) (Real.exp_pos _)

theorem short_range (h : CutoffAt k d) (hk : 2 <= k) (hd : 0 < d) :
    exists c : Real, 0 < c /\ exists C : Real, 0 < C /\ exists U : Real, 3 <= U /\
      forall Y L w : Real, U <= Y -> ShortBlock d Y L -> 2 <= w -> w <= cutoff Y ->
        normI k Y L (complexify (delta w)) <= C * rate k c Y w := by
  cases compare_models hk hd with | intro A ha =>
  cases ha.2 with | intro U hu =>
  cases h with | intro c hc =>
  cases hc.2 with | intro D hd0 =>
  cases hd0.2 with | intro V hv =>
  have hA := ha.1
  have hD := hd0.1
  refine Exists.intro c (And.intro hc.1 (Exists.intro (2 * (A+D))
    (And.intro (by positivity) (Exists.intro (max U V)
      (And.intro (hu.1.trans (le_max_left _ _)) ?_)))))
  intro Y L w hy hb hw hwc
  have hU := (le_max_left _ _).trans hy
  have hV := (le_max_right _ _).trans hy
  have hf := hb.facts (by linarith [hu.1]) hd
  have m := hu.2 Y L w hU hb hw hwc
  have p := hv.2 Y L hV hf.2.1 hf.2.2.1
  have hw0 : 0 < w := by linarith
  have hs := saving_pos k hw0
  have hex := Real.exp_pos (-(Real.log Y ^ c))
  have eq : delta w = fun n => delta (cutoff Y) n + (model (cutoff Y) n - model w n) := by
    funext n
    unfold delta
    ring
  rw [eq, mul_assoc]
  refine norm_add (by omega) hf.1 _ _
    (mul_nonneg (by positivity) (rate_pos k c Y hw0).le) (p.trans ?_) (m.trans ?_)
  all_goals unfold rate; nlinarith

theorem large_range {e : Real} (h : CutoffAt k (min (e/2) (1/32)))
    (hk : 2 <= k) (he : 0 < e) :
    exists c : Real, 0 < c /\ exists C : Real, 0 < C /\ exists U : Real, 3 <= U /\
      forall X H w : Real, U <= X -> X ^ (5/8 + e) <= H -> H <= X ->
        2 <= w -> w <= cutoff X ->
        normI k X H (complexify (delta w)) <= C * rate k c X w := by
  let d := min (e/2) (1/32)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd' : d <= 1/32 := min_le_right _ _
  have hde : 2*d <= e := by linarith [show d <= e/2 from min_le_left _ _]
  cases short_range h hk hd with | intro c hc =>
  cases hc.2 with | intro C hC =>
  cases hC.2 with | intro U hu =>
  have cp := hC.1
  have lp := loss_pos k
  refine Exists.intro c (And.intro hc.1 (Exists.intro ((loss k + 1)*C)
    (And.intro (by positivity) (Exists.intro (max U (4 ^ (1/d)))
      (And.intro (hu.1.trans (le_max_left _ _)) ?_)))))
  intro X H w hx hmin hmax hw hwc
  have hU := (le_max_left _ _).trans hx
  have x1 : 1 <= X := by linarith [hu.1]
  have big : 4 <= X ^ d := by
    have h4 := (le_max_right _ _).trans hx
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by norm_num) (by linarith) hd] at h4
    exact h4
  cases choose_blocks hd hd' hde x1 big hmin hmax with | intro B hb =>
  cases hb with | intro L hl =>
  have h2 : 2 <= H := by
    have le := Real.rpow_le_rpow_of_exponent_le x1 (show d <= 5/8 + e by linarith)
    linarith
  have rp := rate_pos k c X (by linarith : 0 < w)
  rw [mul_assoc]
  refine norm_blocks (by omega) _ h2 hl.2.1 hl.1 (by positivity) ?_
  intro a
  have ha := hl.2.2 a
  have log0 := Real.log_nonneg x1
  have logle := Real.log_le_log (by linarith : 0 < X) ha.1
  have cut : cutoff X <= cutoff (start X L a) :=
    exp_le_exp.mpr (Real.rpow_le_rpow log0 logle (by norm_num))
  refine (hu.2 _ _ _ (hU.trans ha.1) ha.2 hw (hwc.trans cut)).trans ?_
  apply mul_le_mul_of_nonneg_left _ cp.le
  exact add_le_add le_rfl (Real.exp_le_exp.mpr
    (neg_le_neg (Real.rpow_le_rpow log0 logle hc.1.le)))

end Teravainen
