import Signed.MatchSum

/-! The rotation cells give fourth-root complex Hadamard matrices.
This is the complex representation of the cells in Kline, Zenodo
24597897 v0.1.0, Section 2. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open Matrix Finset OddPart
open scoped Classical

def Quaternary (m : Nat) : Prop :=
  _root_.Exists fun A : Matrix (Fin m) (Fin m) Complex =>
    A.IsHadamard /\ forall i j, A i j ^ 4 = 1

/-- The real and imaginary coordinates of (a + i*b)/(1 + i). -/
private def phase (a b : Real) : Complex :=
  Complex.mk ((a+b)/2) ((b-a)/2)

private theorem phase_values {a b : Real} (ha : a^2 = 1) (hb : b^2 = 1) :
    phase a b = 1 \/ phase a b = -1 \/ phase a b = Complex.I \/ phase a b = -Complex.I := by
  have as : a = 1 \/ a = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using ha)
  have bs : b = 1 \/ b = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hb)
  rcases as with a|a
  . rcases bs with b|b
    . exact Or.inl (by apply Complex.ext <;> norm_num [phase, a, b])
    . exact Or.inr (Or.inr (Or.inr (by apply Complex.ext <;> norm_num [phase, a, b])))
  . rcases bs with b|b
    . exact Or.inr (Or.inr (Or.inl (by apply Complex.ext <;> norm_num [phase, a, b])))
    . exact Or.inr (Or.inl (by apply Complex.ext <;> norm_num [phase, a, b]))

private theorem phase_real (a b c d : Real) :
    (phase a b * star (phase c d)).re = (a*c+b*d)/2 := by
  simp only [phase, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem phase_imag (a b c d : Real) :
    (phase a b * star (phase c d)).im = (b*c-a*d)/2 := by
  simp only [phase, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem Cells.quaternary {m : Nat} (h : Cells m) : Quaternary m := by
  by_cases empty : m = 0
  . subst m
    exact Exists.intro (0 : Matrix (Fin 0) (Fin 0) Complex) (And.intro
      (Matrix.IsHadamard.mk (fun i => i.elim0) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      (fun i => i.elim0))
  choose A hA using h
  let a := fun i j : Fin m => A (i,false) (j,false)
  let b := fun i j : Fin m => A (i,false) (j,true)
  let Z : Matrix (Fin m) (Fin m) Complex := Matrix.of fun i j => phase (a i j) (b i j)
  have signs (i j : Fin m) :
      Z i j = 1 \/ Z i j = -1 \/ Z i j = Complex.I \/ Z i j = -Complex.I :=
    phase_values (sign_sq (hA.1.apply_mem (i,false) (j,false)))
      (sign_sq (hA.1.apply_mem (i,false) (j,true)))
  have dot (i j : Prod (Fin m) Bool) :
      (univ.sum fun k => A i k * A j k) = if i = j then 2*(m : Real) else 0 := by
    have ha := congrArg (fun M : Matrix (Prod (Fin m) Bool) (Prod (Fin m) Bool) Real => M i j)
      hA.1.mul_conjTranspose
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite, Fintype.card_prod, mul_comm] using ha
  have realDot (i j : Fin m) :
      (univ.sum fun k => a i k*a j k + b i k*b j k) = if i = j then 2*(m : Real) else 0 := by
    simpa [a, b, Fintype.sum_prod_type, Fintype.sum_bool, add_comm] using dot (i,false) (j,false)
  have imagDot (i j : Fin m) : (univ.sum fun k => b i k*a j k - a i k*b j k) = 0 := by
    have h := dot (i,false) (j,true)
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, ite_false,
      Fintype.sum_prod_type, Fintype.sum_bool] at h
    simpa [a, b, fun k => (hA.2 j k).1, fun k => (hA.2 j k).2, sub_eq_add_neg, add_comm] using h
  have unit (i j : Fin m) : Membership.mem (unitary Complex) (Z i j) := by
    rcases signs i j with h|h|h|h <;>
      simp [h, Unitary.mem_iff, Complex.I_mul_I]
  have I4 : Complex.I^4 = 1 := by
    rw [show (4 : Nat) = 2*2 by decide, pow_mul, Complex.I_sq]
    norm_num
  have power (i j : Fin m) : Z i j ^ 4 = 1 := by
    have even : Even (4 : Nat) := by decide
    rcases signs i j with h|h|h|h <;> simp [h, I4, even.neg_pow]
  refine Exists.intro Z (And.intro (Matrix.IsHadamard.of_mul_conjTranspose unit ?_ ?_) power)
  . apply Matrix.ext
    intro i j
    have entry : ((m : Complex) .* (1 : Matrix (Fin m) (Fin m) Complex)) i j =
        if i = j then (m : Complex) else 0 := by
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    rw [Fintype.card_fin, entry, Matrix.mul_apply]
    simp only [conjTranspose_apply]
    apply Complex.ext
    . rw [Complex.re_sum]
      change (univ.sum fun k => (phase (a i k) (b i k) * star (phase (a j k) (b j k))).re) = _
      simp_rw [phase_real]
      rw [<- Finset.sum_div, realDot]
      by_cases e : i = j <;> simp [e]
    . rw [Complex.im_sum]
      change (univ.sum fun k => (phase (a i k) (b i k) * star (phase (a j k) (b j k))).im) = _
      simp_rw [phase_imag]
      rw [<- Finset.sum_div, imagDot, zero_div]
      by_cases e : i = j <;> simp [e]
  . apply IsRegular.of_ne_zero
    rw [Fintype.card_fin]
    exact_mod_cast empty

end Young.Eight.Rows.Signed
