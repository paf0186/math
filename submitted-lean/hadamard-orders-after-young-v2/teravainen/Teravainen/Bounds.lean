import Teravainen.Faces
import Teravainen.Count

/-! Norm bounds and cancellation of the common term in T (6.7). -/

open Finset Review.Lemma1 Real
noncomputable section
namespace Teravainen

variable {k : Nat} {X H M : Real}

theorem norm_iff (hk : 0 < k) (hH : 2 <= H) (f : Int -> Real) (hM : 0 <= M) :
    normI k X H (complexify f) <= M <->
      energy k (seg X H) f <= M ^ (2 ^ k) * (cubes k (seg X H)).card := by
  have hcard : 0 < ((cubes k (seg X H)).card : Real) := by
    exact_mod_cast cubes_pos k (seg_pos hH)
  have hn := energy_nonneg (seg X H) hk f
  rw [norm_eq, <- div_rpow hn hcard.le, one_div, rpow_inv_le_iff_of_pos
    (by positivity) hM (by positivity), show (2 : Real) ^ k = ((2 ^ k : Nat) : Real)
      by push_cast; rfl, Real.rpow_natCast]
  constructor <;> intro h <;> field_simp at * <;> assumption

theorem norm_add (hk : 0 < k) (hH : 2 <= H) (f g : Int -> Real) (hM : 0 <= M)
    (hf : normI k X H (complexify f) <= M) (hg : normI k X H (complexify g) <= M) :
    normI k X H (complexify (fun n => f n + g n)) <= 2 * M := by
  apply (norm_iff hk hH _ (by positivity)).mpr
  rw [mul_pow, mul_assoc]
  exact energy_add _ _ _ _ ((norm_iff hk hH _ hM).mp hf) ((norm_iff hk hH _ hM).mp hg)

/-- A signed expansion over the choices of cutoff. -/
theorem cancel (S : Finset Int) (a : Bool -> Int -> Real) (B E : Real)
    (h : forall j : Vertex k -> Bool, |mix S (fun v => a (j v)) - B| <= E) :
    energy k S (fun n => a true n - a false n) <= (2 : Real) ^ (2 ^ k) * E := by
  let sg : Bool -> Real := fun b => if b then 1 else -1
  let coeff (j : Vertex k -> Bool) := univ.prod fun v => sg (j v)
  have zero : univ.sum coeff = 0 := by
    unfold coeff
    rw [<- Fintype.prod_sum (fun _ : Vertex k => sg)]
    simp [sg]
  have val (j : Vertex k -> Bool) : |coeff j| = 1 := by
    unfold coeff
    rw [abs_prod]
    have e (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]
    simp [e]
  have e : (fun n => a true n - a false n) =
      fun n => univ.sum (fun b => sg b * a b n) := by
    funext n
    simp [sg, sub_eq_add_neg]
  rw [e, energy_sum]
  have main (j : Vertex k -> Bool) :
      mix S (fun v n => sg (j v) * a (j v) n) =
        coeff j * mix S (fun v => a (j v)) := by
    unfold mix coeff
    rw [mul_sum]
    exact sum_congr rfl fun p _ => prod_mul_distrib
  simp_rw [main]
  calc
    _ = univ.sum (fun j => coeff j * (mix S (fun v => a (j v)) - B)) := by
      simp_rw [mul_sub, sum_sub_distrib, <- sum_mul, zero, zero_mul, sub_zero]
    _ <= univ.sum (fun _ : Vertex k -> Bool => E) := by
      refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul, val, one_mul]
      exact h j
    _ = _ := by simp [nsmul_eq_mul]

def saving (k : Nat) (w : Real) : Real :=
  w ^ (-((2 : Real) ^ (-(k : Real) - 2)))

theorem saving_pos (k : Nat) {w : Real} (hw : 0 < w) : 0 < saving k w :=
  Real.rpow_pos_of_pos hw _

theorem saving_pow (k : Nat) {w : Real} (hw : 1 <= w) :
    1 / w <= saving k w ^ (2 ^ k) := by
  have w0 : 0 < w := by linarith
  unfold saving
  rw [one_div, <- Real.rpow_neg_one, <- Real.rpow_mul_natCast w0.le]
  apply Real.rpow_le_rpow_of_exponent_le hw
  rw [neg_mul, show ((2 ^ k : Nat) : Real) = (2 : Real) ^ (k : Real) by
        rw [Real.rpow_natCast]; push_cast; rfl, <- Real.rpow_add (by norm_num),
        show -(k : Real) - 2 + k = -2 by ring]
  norm_num

theorem model_comparison (hk : 0 < k) {w z C : Real} (hw : 2 <= w) (hC : 0 < C)
    (hH : 2 <= H)
    (hm : exists B : Real, forall choice : Vertex k -> Bool,
      |mix (seg X H) (fun v => model (if choice v then z else w)) - B| <=
        (C / w) * (cubes k (seg X H)).card) :
    normI k X H (complexify (fun n => model z n - model w n)) <=
      2 * (C + 1) * saving k w := by
  have hw0 : 0 < w := by linarith
  have hs := saving_pos k hw0
  cases hm with | intro B hb =>
  apply (norm_iff hk hH _ (by positivity)).mpr
  have h := cancel (k := k) (seg X H) (fun b => model (if b then z else w))
    B _ hb
  refine le_trans h ?_
  rw [mul_pow, mul_pow, <- mul_assoc, mul_assoc _ ((C + 1) ^ (2 ^ k)) (saving k w ^ (2 ^ k))]
  have hc : C <= (C + 1) ^ (2 ^ k) := by
    calc
      C <= (C + 1) ^ 1 := by simp
      _ <= _ := by gcongr <;> first | linarith | exact Nat.one_le_two_pow
  have he : C / w <= (C + 1) ^ (2 ^ k) * saving k w ^ (2 ^ k) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hc (saving_pow k (by linarith)) (by positivity) (by positivity)
  gcongr

end Teravainen
