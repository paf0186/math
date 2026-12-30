import Eight.PrimeReplacement

/- Uniform form of the cofactor count in Young 2612.10047, Sections 9
and 11. The short interval estimate permits counting failures directly. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.Eight.Primes
open PrimeOrders

def misses (N : Nat) (s : Stage) : Finset Nat :=
  (Icc N (2*N)).filter fun n => Not (pass s n)

theorem misses_le {N : Nat} {s : Stage} (sz : Sized N s) :
    ((misses N s).card : Real) <= (weak N s.q s.h).card +
      4 * (Icc N (2*N)).sum (fun n => (test s n - first s n)^2) := by
  let W := weak N s.q s.h
  let T := SDiff.sdiff (misses N s) W
  have qp : 0 < s.q := sz.dy.elim fun k eq => by rw [eq]; positivity
  have tp := Nat.totient_pos.mpr qp
  have hp := sz.hp
  have low : (T.card : Real) * (1/4) <=
      (Icc N (2*N)).sum (fun n => (test s n - first s n)^2) := by
    calc
      _ = T.sum (fun _ => (1/4 : Real)) := by simp
      _ <= T.sum (fun n => (test s n - first s n)^2) := by
        apply sum_le_sum
        intro n hn
        have h := mem_sdiff.mp hn
        have m := mem_filter.mp h.1
        have pos : (s.h : Real) / Nat.totient s.q / 2 <=
            theta s.q (cls s.q n) (base s.h n) s.h :=
          le_of_not_gt fun lt => h.2 (mem_filter.mpr (And.intro m.1 lt))
        have big : 1/2 <= first s n := by
          apply le_trans _ (mul_le_mul_of_nonneg_left pos
            (by positivity : 0 <= (s.q.totient : Real) / s.h))
          exact le_of_eq (by field_simp)
        rw [zero_of_fail m.2, zero_sub, neg_sq]
        nlinarith
      _ <= _ := sum_le_sum_of_subset_of_nonneg
        (sdiff_subset.trans (filter_subset _ _)) (fun _ _ _ => sq_nonneg _)
  have size : ((misses N s).card : Real) <= T.card + (W.card : Real) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := misses N s) (t := W))
  unfold W at size
  linarith only [size, low]

theorem cofactor_count (rep : UniformReplacement) (si : SI) :
    Exists fun A : Real => 0 < A /\ Filter.Eventually (fun N : Nat =>
      forall s : Stage, Sized N s -> Real.log N ^ 200 <= s.h ->
      ((misses N s).card : Real) * Real.log N <= A * N) atTop := by
  refine si.elim fun C h => ?_
  have cp := h.1
  have sliding := h.2
  refine Exists.intro (16*C+4) (And.intro (by positivity) ?_)
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [sliding, rep, inf.eventually (eventually_ge_atTop 16)]
    with N bound err big
  intro s sz long
  change 16 <= Real.log N at big
  have pos : 0 < Real.log N := by linarith
  have qp : 0 < s.q := sz.dy.elim fun k eq => by rw [eq]; positivity
  let _ : NeZero s.q := NeZero.of_pos qp
  have grid := restrictStarts (bound _ sz.dy sz.qx _ sz.hp sz.short)
  have len : Real.log N ^ (7+9 : Nat) <= s.h :=
    by
      have one : 1 <= Real.log N := by linarith
      apply le_trans _ long
      gcongr
      decide
  have rare := grid_budget sz len big cp
    (by positivity : 0 < 16*C/Real.log N) (by field_simp; exact le_rfl) grid
  calc
    _ <= (((weak N s.q s.h).card : Real) + 4 *
          (Icc N (2*N)).sum (fun n => (test s n - first s n)^2)) * Real.log N :=
      mul_le_mul_of_nonneg_right (misses_le sz) pos.le
    _ <= (16*C/Real.log N * N + 4 * (N / Real.log N)) * Real.log N := by
      gcongr
      exact err s sz long
    _ = _ := by field_simp

end Young.Eight.Primes
