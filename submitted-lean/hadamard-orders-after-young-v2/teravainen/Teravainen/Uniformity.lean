import Teravainen.Large
import Teravainen.NoZero

/-! T Theorem 1.1 from Proposition 7.2. -/

open Review.Lemma1 Real
noncomputable section
namespace Teravainen

theorem bounded_range {k : Nat} (hk : 0 < k) {U : Real} (hu : 3 <= U) (c : Real) :
    exists D : Real, 0 <= D /\ forall X H w : Real, X <= U -> 2 <= H -> H <= X ->
      2 <= w -> w <= cutoff X -> normI k X H (complexify (delta w)) <= D * rate k c X w := by
  let A := Real.log (2 * U) + (Pw (cutoff U) : Real)
  have ha : 0 <= A := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hu0 : 0 < cutoff U := Real.exp_pos _
  have hs := saving_pos k hu0
  let D := A / saving k (cutoff U)
  have hD : 0 <= D := div_nonneg ha hs.le
  refine Exists.intro D (And.intro hD ?_)
  intro X H w hx hh hmax hw hwc
  have hwU := hwc.trans (cutoff_mono (by linarith) hx)
  have hlow : saving k (cutoff U) <= rate k c X w := by
    unfold rate
    refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
    apply Real.rpow_le_rpow_of_nonpos (by linarith) hwU
    exact neg_nonpos.mpr (by positivity)
  refine le_trans (b := A) ?_ ?_
  next =>
    apply (norm_iff hk hh _ ha).mpr
    refine energy_bound _ _ _ fun n hn => ?_
    have hi := mem_seg.mp hn
    have n0 : (0 : Real) < n := by linarith [hi.1]
    exact abs_delta_le hwU (by exact_mod_cast n0) (by linarith [hi.2])
  next =>
    calc
      A = D * saving k (cutoff U) := by unfold D; field_simp
      _ <= _ := mul_le_mul_of_nonneg_left hlow hD

def UniformAt (k : Nat) (e : Real) : Prop :=
  exists c : Real, 0 < c /\ exists C : Real, 0 < C /\ forall X H w : Real,
    2 <= X ^ (5/8 + e) -> X ^ (5/8 + e) <= H -> H <= X ->
    2 <= w -> w <= cutoff X ->
    normI k X H (diffT level w) <= C * rate k c X w

theorem uniform_at {k : Nat} {e : Real} (hk : 2 <= k) (he : 0 < e)
    (h : CutoffAt k (min (e/2) (1/32))) : UniformAt k e := by
  cases large_range h hk he with | intro c hc =>
  cases hc.2 with | intro C hC =>
  cases hC.2 with | intro U hu =>
  cases bounded_range (k := k) (by omega) hu.1 c with | intro D hd =>
  refine Exists.intro c (And.intro hc.1 (Exists.intro (max C D)
    (And.intro (hC.1.trans_le (le_max_left _ _)) ?_)))
  intro X H w h2 hmin hmax hw hwc
  have hh := h2.trans hmin
  have hr := rate_pos k c X (by linarith : 0 < w)
  rw [norm_diff_eq k (by linarith) hw]
  rcases le_total U X with hx | hx
  next =>
    exact (hu.2 X H w hx hmin hmax hw hwc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  next =>
    exact (hd.2 X H w hx hh hmax hw hwc).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)

/-- T Theorem 1.1, arXiv:2610.03707v2, with only the large-X,
maximal-cutoff estimate (7.16) in the short range (7.14) left open. -/
theorem theorem11 (h : MaximalCutoff) : TeravainenThm11 := by
  refine Exists.intro level (And.intro level_pos ?_)
  intro k hk e he
  exact uniform_at hk he (h k hk _ (lt_min (by positivity) (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))

theorem uniform17 (h : CutoffAt 17 (1/32)) : UniformAt 17 (1/8) := by
  apply uniform_at (by norm_num) (by norm_num)
  rwa [min_eq_right (by norm_num)]

end Teravainen
