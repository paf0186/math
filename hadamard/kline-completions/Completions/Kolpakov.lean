import Completions.Truncation

namespace Completions
open Filter PartialHad

/-- The first-log case of Kolpakov, 2612.00445v3, Corollary 2. -/
def Kolpakov : Prop := forall eps : Real, 0 < eps ->
  Filter.Eventually (fun n : Nat => Exists fun r : Nat =>
    0 < r /\ (r:Real) <= Real.log n ^ eps /\ Young.H (n+r)) atTop

theorem small_gap (eps : Real) :
    Filter.Eventually (fun n : Nat => (Real.log n ^ eps)^2 <= (n:Real)) atTop := by
  have h := (isLittleO_log_rpow_rpow_atTop (eps+eps) (show (0:Real) < 1 by norm_num)).bound
    (show (0:Real) < 1 by norm_num)
  have hn := (tendsto_natCast_atTop_atTop (R := Real)).eventually h
  filter_upwards [hn, eventually_gt_atTop 1] with n hle hn1
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  simp only [Real.norm_eq_abs, Real.rpow_one, one_mul,
    abs_of_nonneg (Nat.cast_nonneg n : 0 <= (n:Real)),
    Real.rpow_add hl] at hle
  simpa only [sq] using (le_abs_self _).trans hle

theorem unrestricted (hk : Kolpakov) (eps : Real) (he : 0 < eps) :
    Filter.Eventually (fun n : Nat => Exists fun X : Matrix (Fin n) (Fin n) Int =>
      IsSignMat X /\ (energy X : Real) <= (n:Real)^2 * Real.log n ^ eps) atTop := by
  filter_upwards [hk eps he, small_gap eps] with n hn heps
  cases hn with
  | intro r hr =>
    have ha := mul_le_mul hr.2.1 hr.2.1 (by positivity) ((Nat.cast_nonneg r).trans hr.2.1)
    rw [<- sq, <- sq] at ha
    have hb : r^2 <= n := by exact_mod_cast ha.trans heps
    cases truncate hr.2.2 hb with
    | intro X hx =>
      refine Exists.intro X (And.intro hx.1 ?_)
      exact le_trans (by exact_mod_cast hx.2 : (energy X : Real) <= (n:Real)^2 * r)
        (mul_le_mul_of_nonneg_left hr.2.1 (sq_nonneg _))

end Completions
