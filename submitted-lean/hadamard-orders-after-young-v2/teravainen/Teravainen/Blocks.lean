import Teravainen.Labels
import Teravainen.Bounds

/-! T pp. 51 to 52, with equal real block lengths to avoid a remainder. -/

open Finset Review.Lemma1
noncomputable section
namespace Teravainen

variable {k B : Nat} {X H L M : Real}

theorem block_subset (a : Fin B) (hL : 0 < L) (eq : H = B * L)
    {n : Int} (hn : n IN seg (start X L a) L) : n IN seg X H := by
  rw [mem_seg, start] at hn
  have h : (a.val : Real) + 1 <= B := by exact_mod_cast a.isLt
  rw [mem_seg, eq]
  constructor <;> nlinarith [show (0 : Real) <= a.val by positivity]

theorem energy_blocks (k : Nat) (f : Int -> Real) (hL : 0 < L) (eq : H = B * L)
    (hm : 0 <= M) (h : forall a : Fin B, energy k (seg (start X L a) L) f <= M) :
    energy k (seg X H) f <= (B : Real) ^ (k + 1) * multiplicity k * M := by
  classical
  let S := seg X H
  let g (a : Fin B) := mask (seg (start X L a) L) f
  let val (j : Vertex k -> Fin B) := mix S (fun v => g (j v))
  have dec : energy k S f = univ.sum val := by
    have pa : mask S f = fun n => univ.sum fun a => g a n := by
      funext n
      unfold S
      rw [eq]
      exact partition B X hL f n
    have r : energy k S (mask S f) = energy k S f :=
      mix_restrict (fun _ : Vertex k => f) (fun _ hn => hn)
    rw [<- r, pa, energy_sum]
  have vanish : forall j, j IN univ -> Not (j IN labels k B X L) -> val j = 0 := by
    intro j _ hj
    refine sum_eq_zero fun p _ => ?_
    have n : Not (forall v, vtx p.1 p.2 v IN seg (start X L (j v)) L) :=
      fun hh => hj (mem_filter.mpr (And.intro (mem_univ _) (Exists.intro p hh)))
    push Not at n
    cases n with | intro v hv =>
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)
  rw [dec, <- sum_subset (subset_univ (labels k B X L)) vanish]
  have bound (j : Vertex k -> Fin B) : val j <= M := by
    refine mix_le S _ fun v => ?_
    unfold energy g
    rw [mix_restrict (fun _ : Vertex k => f) (fun _ hn => block_subset (j v) hL eq hn)]
    exact h (j v)
  refine (sum_le_sum (g := fun _ => M) (fun j _ => bound j)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast labels_card k B X hL) hm

def loss (k : Nat) : Real :=
  (multiplicity k : Real) * (4 * (k + 1 : Real)) ^ (k + 1)

theorem loss_pos (k : Nat) : 0 < loss k := by
  unfold loss multiplicity
  positivity

theorem norm_blocks (hk : 0 < k) (f : Int -> Real) (hH : 2 <= H) (hL : 2 <= L)
    (eq : H = B * L) (hm : 0 <= M)
    (h : forall a : Fin B, normI k (start X L a) L (complexify f) <= M) :
    normI k X H (complexify f) <= (loss k + 1) * M := by
  have lp := loss_pos k
  have l0 : 0 < L := by linarith
  have b (a : Fin B) :
      energy k (seg (start X L a) L) f <= M ^ (2 ^ k) * (2*L) ^ (k+1) := by
    refine ((norm_iff hk hL f hm).mp (h a)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans (b := ((seg (start X L a) L).card : Real) ^ (k+1))
      (by exact_mod_cast cubes_upper k (seg (start X L a) L)) ?_
    have sz := (seg_size (X := start X L a) l0.le).2
    gcongr
    linarith
  apply (norm_iff hk hH f (by positivity)).mpr
  refine (energy_blocks k f l0 eq (by positivity) b).trans ?_
  have up : loss k <= (loss k + 1) ^ (2 ^ k) := by
    calc
      loss k <= (loss k + 1) ^ 1 := by simp
      _ <= _ := by gcongr <;> first | linarith | exact Nat.one_le_two_pow
  calc
    _ = loss k * M ^ (2 ^ k) * (H / (2 * (k + 1 : Real))) ^ (k + 1) := by
      rw [eq, loss, mul_right_comm _ (M ^ (2 ^ k)), mul_assoc (multiplicity k : Real),
        <- mul_pow, show 4 * (k + 1 : Real) * (B * L / (2 * (k + 1 : Real))) =
          B * (2 * L) by field_simp; ring, mul_pow]
      ring
    _ <= _ := by
      rw [mul_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_right up (by positivity))
        (seg_lower k X H hH) (by positivity) (by positivity)

end Teravainen
