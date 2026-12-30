import Masks.DistanceColoring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Large fixed masks that retain almost the full minimum distance. -/

namespace Masks

open Finset Filter
open scoped Topology

noncomputable section

private theorem eventually_color_budget (l : Nat) :
    Filter.Eventually (fun n : Nat => n ^ 2 * 2 ^ (3 * l) < 2 ^ n) atTop := by
  let L : Real := (2 : Real) ^ (3 * l)
  have hL : 0 < L := by dsimp [L]; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : Real) < 2 by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < 1 / L by positivity))] with n hn
  have hp : (0 : Real) < 2 ^ n := by positivity
  change (n : Real)^2 / 2^n < 1 / L at hn
  have hh' : (n : Real)^2 * L < (2 : Real)^n := by
    field_simp [hp, hL] at hn
    simpa [mul_comm] using hn
  unfold L at hh'
  exact_mod_cast hh'

private theorem eventually_log_budget {l : Nat} (hl : 0 < l) :
    Filter.Eventually (fun n : Nat => 1 <= Real.log (n : Real) /\
      128 * (l : Real) * Real.log n <= n) atTop := by
  have hu : (0 : Real) < 128 * (l : Real) := by positivity
  have hlog : Tendsto (fun n : Nat => Real.log (n : Real)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hreal : Filter.Eventually (fun x : Real => 128 * (l : Real) * Real.log x <= x) atTop := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (128 * (l : Real))
      by positivity), eventually_ge_atTop (1 : Real)] with x hx hx1
    have h : Real.log x <= 1 / (128 * (l : Real)) * x := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
        abs_of_nonneg (show 0 <= x by linarith)] using hx
    rw [one_div_mul_eq_div] at h
    field_simp [hu] at h
    nlinarith only [h]
  exact (hlog.eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually hreal)

/-- Uniformly over labelled Hadamards of order n, a fixed set of order
n^2 / log(n)^2 holes retains at least (1 - eps) * n visible differences. -/
theorem exists_visible_distance (eps : Real) (heps : 0 < eps) (_heps_one : eps < 1) :
    exists c : Real, 0 < c /\ exists N : Nat, forall n : Nat, N <= n ->
      exists M : Mask n, c * (n : Real)^2 / (Real.log n)^2 <= M.card /\
        forall H Y : Mat n, H.IsHadamard -> Y.IsHadamard -> Ne H Y ->
          (1 - eps) * (n : Real) <= visibleDistance M H Y := by
  cases exists_nat_gt (max (1 : Real) (1 / eps))
  rename_i l hl
  have hl' : (1 : Real) < l := (le_max_left _ _).trans_lt hl
  have hl0 : 0 < l := by exact_mod_cast (show (0 : Real) < l by linarith)
  have hl_eps : 1 <= eps * (l : Real) := by
    have h : 1 / eps < (l : Real) := (le_max_right _ _).trans_lt hl
    field_simp [heps] at h
    linarith
  let L : Real := (2 : Real) ^ (3 * l)
  let K : Real := 64 * (l : Real)
  let c : Real := 1 / (4 * K ^ 2 * L)
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hsize : Filter.Eventually (fun n : Nat => 2 <= n /\
      n ^ 2 * 2 ^ (3 * l) < 2 ^ n /\
      1 <= Real.log (n : Real) /\ 128 * (l : Real) * Real.log n <= n) atTop :=
    (eventually_ge_atTop 2).and ((eventually_color_budget l).and (eventually_log_budget hl0))
  cases eventually_atTop.mp hsize
  rename_i N hN
  refine Exists.intro c (And.intro (by dsimp [c]; positivity) (Exists.intro N ?_))
  intro n hnN
  have hn' := hN n hnN
  have hn := hn'.1
  have hbudget := hn'.2.1
  have hlog := hn'.2.2.1
  have hsmall := hn'.2.2.2
  let z : Real := (n : Real) / (K * Real.log n)
  let r : Nat := Nat.floor z
  have hlog_pos : 0 < Real.log (n : Real) := by linarith
  have hden : 0 < K * Real.log (n : Real) := by positivity
  have hz : 2 <= z := by
    dsimp [z]
    field_simp [hden, hK, hlog_pos]
    dsimp [K]
    nlinarith only [hsmall]
  have hr : (r : Real) <= z := Nat.floor_le (by linarith)
  have hzr : z <= 2 * (r : Real) := by linarith [Nat.lt_floor_add_one z]
  have hsl : 64 * ((l * r : Nat) : Real) * Real.log n <= n := by
    have h := hr
    dsimp [z] at h
    field_simp [hden, hK, hlog_pos] at h
    push_cast
    dsimp [K] at h
    nlinarith only [h]
  have hs : l * r <= n := by
    have h : ((l * r : Nat) : Real) <= n := by
      nlinarith only [hsl, mul_le_mul_of_nonneg_right hlog
        (show 0 <= ((l * r : Nat) : Real) by positivity)]
    exact_mod_cast h
  have hrn : r <= n := le_trans (by simpa using Nat.mul_le_mul_right r (show 1 <= l by omega)) hs
  cases exists_finite_visible_mask hn hl0 hrn hs hsl hbudget
  rename_i M hM
  have hMc : (r : Real)^2 <= L * (M.card : Real) := by
    unfold L
    exact_mod_cast hM.1
  refine Exists.intro M (And.intro ?_ ?_)
  . have hrz : z^2 <= 4 * (r : Real)^2 := by nlinarith
    have he : c * (n : Real)^2 / (Real.log n)^2 = z^2 / (4 * L) := by
      dsimp [c, z]
      field_simp [hK.ne', hL.ne', hlog_pos.ne']
    rw [he]
    field_simp [hL]
    nlinarith only [hrz, hMc]
  . intro H Y hH hY hne
    have hv : (l : Real) * n <= (l : Real) * (visibleDistance M H Y : Real) + n := by
      exact_mod_cast hM.2 H Y hH hY hne
    apply le_of_mul_le_mul_left _ (show (0 : Real) < l by linarith)
    have hm := mul_le_mul_of_nonneg_right hl_eps (show 0 <= (n : Real) by positivity)
    nlinarith only [hv, hm]

/-- The distance condition gives at most one completion of the received
entries. The set E marks further erasures and X stores the received values.
The union of M and E marks all invisible entries. -/
theorem unique_of_visible_distance {n e h : Nat} {b : Real} {M E : Mask n} {X H Y : Mat n}
    (hsep : forall H Y : Mat n, H.IsHadamard -> Y.IsHadamard -> Ne H Y ->
      b <= (visibleDistance M H Y : Real))
    (hbudget : (2 : Real) * e + h < b) (hE : E.card <= h)
    (hH : H.IsHadamard) (hY : Y.IsHadamard)
    (hXH : visibleDistance (max M E) X H <= e) (hXY : visibleDistance (max M E) X Y <= e) :
    H = Y := by
  let U := cells (delta X H) \ (max M E)
  let V := cells (delta X Y) \ (max M E)
  have hsub : cells (delta H Y) \ M <= max E (max U V) := by
    intro p hp
    have h := mem_sdiff.mp hp
    by_cases hpE : Membership.mem E p
    . exact mem_union_left _ hpE
    have hout : Not (Membership.mem (max M E) p) := by
      intro hmem
      exact (mem_union.mp hmem).elim h.2 hpE
    apply mem_union_right
    by_cases hx : X p.1 p.2 = H p.1 p.2
    . exact mem_union_right _ (mem_sdiff.mpr (And.intro (mem_cells_delta.mpr
        (hx.trans_ne (mem_cells_delta.mp h.1))) hout))
    . exact mem_union_left _ (mem_sdiff.mpr (And.intro (mem_cells_delta.mpr hx) hout))
  have hle : visibleDistance M H Y <= 2 * e + h := by
    have hu := (card_le_card hsub).trans (card_union_le E (max U V))
    have hv := card_union_le U V
    change U.card <= e at hXH
    change V.card <= e at hXY
    change visibleDistance M H Y <= _ at hu
    omega
  by_contra hne
  have hc : (visibleDistance M H Y : Real) <= 2 * (e : Real) + h := by exact_mod_cast hle
  exact (not_le.mpr hbudget) ((hsep H Y hH hY hne).trans hc)

end

end Masks
