import Teravainen.Dyadic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit number and coefficient mass of the terms of (6.27)
in arXiv:2610.03707v2, with the tenfold truncation of Lemma 6.6. -/

open Finset Real
noncomputable section
namespace Teravainen.Identity

def width (X : Real) := Nat.ceil (2 * log (3*X)) + 1
def root (X : Real) := Nat.floor ((3*X) ^ (1/10 : Real))
abbrev Indices (X : Real) := Index 10 (width X)

def coefficient {X : Real} (p : Indices X) : Complex := (coeff 10 p.1.val : Complex)

def weight (X : Real) (p : Indices X) (n : Int) : Complex :=
  (boxTerm (root X) ArithmeticFunction.log p.2 n.toNat : Complex)

variable {X : Real}

theorem cover (hx : 3 <= X) :
    Nat.clog 2 (Nat.floor (3*X)) < width X := by
  let d := Nat.ceil (2 * log (3*X))
  have hp : 0 < 3*X := by linarith
  have h : 3*X <= (2 : Real) ^ d := by
    apply (Real.log_le_log_iff hp (by positivity)).mp
    rw [Real.log_pow]
    have hd : 2 * log (3*X) <= d := Nat.le_ceil _
    nlinarith [Real.log_two_gt_d9, show 0 <= (d : Real) by positivity]
  exact Nat.lt_succ_of_le (Nat.clog_le_of_le_pow
    (show Nat.floor (3*X) <= 2 ^ d by exact_mod_cast (Nat.floor_le hp.le).trans h))

theorem root_bound (hx : 3 <= X) {n : Nat} (hn : (n : Real) <= 3*X) :
    n < (root X + 1) ^ 10 := by
  have hp : 0 < 3*X := by linarith
  have h : (3*X) ^ (1/10 : Real) < root X + (1 : Real) := Nat.lt_floor_add_one _
  have e : ((3*X) ^ (1/10 : Real)) ^ 10 = 3*X := by
    rw [<- Real.rpow_mul_natCast hp.le]
    norm_num
  have h' : 3*X < ((root X : Real) + 1) ^ 10 := by
    conv_lhs => rw [<- e]
    gcongr
  exact_mod_cast hn.trans_lt h'

theorem identity (hx : 3 <= X) {n : Int} (hn : 0 <= n) (hu : (n : Real) <= 3*X) :
    (ArithmeticFunction.vonMangoldt n.toNat : Complex) =
      univ.sum fun p : Indices X => coefficient p * weight X p n := by
  have hn' : (n.toNat : Real) <= 3*X := by
    rwa [show (n.toNat : Real) = n by exact_mod_cast Int.toNat_of_nonneg hn]
  have h := dyadic_mangoldt (cover hx) (Nat.le_floor hn') (root_bound hx hn')
  rw [h, Complex.ofReal_sum]
  simp only [coefficient, weight, Complex.ofReal_mul, Complex.ofReal_intCast]

theorem width_bound (hx : 3 <= X) (hl : 10 <= log X) :
    (width X : Real) <= log X ^ 2 := by
  have h : log (3*X) <= 2 * log X := by
    rw [show 2 * log X = log (X ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hz : 0 <= log (3*X) := Real.log_nonneg (by linarith)
  unfold width
  push_cast
  nlinarith [Nat.ceil_lt_add_one (show 0 <= 2 * log (3*X) by linarith)]

theorem coefficient_bound (p : Indices X) : Norm.norm (coefficient p) <= 2 ^ 10 := by
  unfold coefficient coeff
  push_cast
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  exact_mod_cast Nat.choose_le_two_pow 10 (p.1.val+1)

theorem count_and_mass (hx : 3 <= X) (hl : 10240 <= log X) :
    (Fintype.card (Indices X) : Real) <= log X ^ 41 /\
    univ.sum (fun p : Indices X => Norm.norm (coefficient p)) <= log X ^ 41 := by
  have hn := index_card (L := 10) (show 1 <= width X by unfold width; omega)
  have hn' : (Fintype.card (Indices X) : Real) <= 10 * (width X : Real) ^ 20 := by
    exact_mod_cast hn
  have hw := width_bound hx (by linarith)
  have main : (Fintype.card (Indices X) : Real) * 2 ^ 10 <= log X ^ 41 := by
    calc
      _ <= 10 * (log X ^ 2) ^ 20 * 2 ^ 10 := by
        refine mul_le_mul_of_nonneg_right (hn'.trans ?_) (by positivity)
        gcongr
      _ = 10240 * log X ^ 40 := by ring
      _ <= log X * log X ^ 40 := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  refine And.intro ((le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_num : (1 : Real) <= 2 ^ 10)).trans main) ?_
  exact (sum_le_sum (fun i _ => coefficient_bound (X := X) i)).trans
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact main)

end Teravainen.Identity
