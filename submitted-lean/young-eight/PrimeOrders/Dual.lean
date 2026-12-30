import PrimeOrders.Gaussian

open MeasureTheory Finset Real ShortKhale
noncomputable section
namespace Young.PrimeOrders

def phase (v : Real) (n : Nat) (t : Real) : Complex :=
  Complex.exp (-(2 * (Real.pi : Complex) * t * freq v n) * Complex.I)

def coefficient (X : Nat) (v : Real) (f : Real -> Complex) (n : Nat) : Complex :=
  integral (band X) (fun t => f t * phase v n t)

theorem band_int {X : Nat} {f : Real -> Complex} (hf : Continuous f) :
    Integrable f (band X) := hf.integrableOn_Ioc

theorem band_sq {X : Nat} {f : Real -> Complex} (hf : Continuous f) :
    Integrable (fun t => Norm.norm (f t)^2) (band X) := (hf.norm.pow 2).integrableOn_Ioc

theorem band_pair {X : Nat} {f g : Real -> Complex} (hf : Continuous f)
    (hg : Continuous g) {K : Real} (kp : 0 < K) :
    2*K*Norm.norm (integral (band X) (fun t => f t*g t)) <=
      K^2 * integral (band X) (fun t => Norm.norm (f t)^2) +
        integral (band X) (fun t => Norm.norm (g t)^2) := by
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
  rw [<- integral_const_mul, <- integral_const_mul, <- integral_add
    ((band_sq hf).const_mul (K^2)) (band_sq hg)]
  apply integral_mono (((band_int (hf.mul hg)).norm).const_mul _)
    (((band_sq hf).const_mul _).add (band_sq hg))
  intro t
  simp only [Pi.add_apply, Pi.mul_apply, norm_mul]
  nlinarith [sq_nonneg (K*Norm.norm (f t) - Norm.norm (g t))]

def dual (X : Nat) (v : Real) (f : Real -> Complex) (n : Nat) : Complex :=
  starRingEnd Complex (coefficient X v f n)

theorem duality {X : Nat} {v : Real} {f : Real -> Complex} (hf : Continuous f) :
    integral (band X) (fun t => f t * dpoly (starts X) (dual X v f) (freq v) t) =
    (((starts X).sum fun n => Norm.norm (coefficient X v f n)^2 : Real) : Complex) := by
  let F := fun n t => dual X v f n * (f t * phase v n t)
  have int : forall n, Membership.mem (starts X) n -> Integrable (F n) (band X) := by
    intro n _
    apply band_int
    unfold F phase
    fun_prop
  have eq : (fun t => f t * dpoly (starts X) (dual X v f) (freq v) t) =
      fun t => (starts X).sum fun n => F n t := by
    funext t
    unfold dpoly
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold F phase
    ring
  rw [eq, integral_finsetSum _ int, Complex.ofReal_sum]
  apply sum_congr rfl
  intro n _
  unfold F
  rw [integral_const_mul, Complex.ofReal_pow]
  exact Complex.conj_mul' _

theorem coefficient_mean {X : Nat} {v : Real} {f : Real -> Complex}
    (hX : 8 <= X) (v0 : 0 <= v) (vx : v <= X) (hf : Continuous f) :
    (starts X).sum (fun n => Norm.norm (coefficient X v f n)^2) <=
      gaussCost * X * integral (band X) (fun t => Norm.norm (f t)^2) := by
  let K := gaussCost * X
  have kp : 0 < K := by
    have := gaussCost_pos
    unfold K
    positivity
  have p := band_pair (X := X) hf (poly_cont (starts X) (dual X v f) (freq v)) kp
  have d := poly_mean hX v0 vx (dual X v f)
  have same : (starts X).sum (fun n => Norm.norm (dual X v f n)^2) =
      (starts X).sum (fun n => Norm.norm (coefficient X v f n)^2) := by
    simp [dual]
  rw [same] at d
  have nonneg : 0 <= (starts X).sum (fun n => Norm.norm (coefficient X v f n)^2) :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  rw [duality hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonneg] at p
  apply le_of_mul_le_mul_left _ kp
  unfold K at *
  linarith only [p,d]

end Young.PrimeOrders
