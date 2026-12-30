import PrimeOrders.Intervals
import BombieriVinogradov.Helpers.DirichletCharacter.FiniteWeightedOrthogonality
import PrimeNumberTheoremAnd.ZetaBounds

open Finset Filter
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace Young.PrimeOrders

def psiClass (q a n h : Nat) : Real :=
  (Ioc n (n+h)).sum fun m => if (a : ZMod q) = m then vonMangoldt m else 0

private theorem psi_diff {q : Nat} (chi : DirichletCharacter Complex q) (n h : Nat) :
    psi chi (n+h) - psi chi n =
      (Ioc n (n+h)).sum fun m => (vonMangoldt m : Complex) * chi m := by
  have pieces := sum_Ioc_consecutive (fun m => chi m * (vonMangoldt m : Complex))
    (Nat.zero_le n) (Nat.le_add_right n h)
  have eq (k : Nat) : Icc 1 k = Ioc 0 k := Icc_succ_left_eq_Ioc 0 k
  rw [psi, psi, eq, eq, <- pieces, add_sub_cancel_left]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable {q a : Nat} [NeZero q]

/-- The principal character contributes h, including at modulus one. -/
theorem psiClass_orthogonality (ha : Nat.Coprime a q) (n h : Nat) :
    univ.sum (fun chi : DirichletCharacter Complex q =>
      chi (Inv.inv (a : ZMod q)) * (psi chi (n+h) - psi chi n - main chi h)) =
    (q.totient : Complex) * ((psiClass q a n h - (h : Real) / q.totient : Real) : Complex) := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hi : IsUnit (Inv.inv (a : ZMod q)) :=
    IsUnit.of_mul_eq_one (a : ZMod q) (by rw [mul_comm, ZMod.mul_inv_of_unit _ hu])
  have hp : Ne (q.totient : Complex) 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have cancel : (q.totient : Complex) * (h / (q.totient : Complex)) = h := by field_simp
  have orth := BombieriVinogradov.DirichletCharacter.sum_characters_weighted_eq_totient_mul_residue
    (ZMod.unitOfCoprime a ha) (Ioc n (n+h)) (fun m => (vonMangoldt m : Complex))
  rw [ZMod.coe_unitOfCoprime] at orth
  have center : univ.sum (fun chi : DirichletCharacter Complex q =>
      chi (Inv.inv (a : ZMod q)) * main chi h) = (h : Complex) := by
    rw [sum_eq_single_of_mem 1 (mem_univ _) (fun chi _ hc => by simp [main, hc])]
    simp [main, MulChar.one_apply hi]
  simp_rw [psi_diff, mul_sub]
  rw [sum_sub_distrib, orth, center, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, mul_sub, cancel]
  simp only [psiClass, Complex.ofReal_sum, apply_ite, Complex.ofReal_zero]

private theorem card_characters :
    (univ : Finset (DirichletCharacter Complex q)).card = q.totient := by
  rw [card_univ, <- Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

private theorem psiClass_sq (ha : Nat.Coprime a q) (n h : Nat) :
    (q.totient : Real) * (psiClass q a n h - (h : Real) / q.totient)^2 <=
      univ.sum (fun chi : DirichletCharacter Complex q =>
        Norm.norm (psi chi (n+h) - psi chi n - main chi h)^2) := by
  let E := fun chi : DirichletCharacter Complex q => psi chi (n+h) - psi chi n - main chi h
  let D := psiClass q a n h - (h : Real) / q.totient
  have hp : (0 : Real) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have tri : (q.totient : Real) * |D| <= univ.sum (fun chi => Norm.norm (E chi)) := by
    rw [<- Real.norm_eq_abs, <- Complex.norm_real, <- Complex.norm_natCast q.totient,
      <- norm_mul, <- psiClass_orthogonality ha n h]
    refine (norm_sum_le _ _).trans (sum_le_sum fun chi _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ((q.totient : Real) * |D|)^2 := by rw [mul_pow, sq_abs]; unfold D; ring
    _ <= (univ.sum fun chi => Norm.norm (E chi))^2 :=
      sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (by positivity)) tri
    _ <= _ := by
      simpa only [card_characters] using
        (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun chi => Norm.norm (E chi)))

/-- A common bound for the characters gives the same bound in every reduced class. -/
theorem psiClass_mean_square (ha : Nat.Coprime a q) (s : Finset Nat) (h : Nat) {B : Real}
    (bound : forall chi : DirichletCharacter Complex q, s.sum (fun n =>
      Norm.norm (psi chi (n+h) - psi chi n - main chi h)^2) <= B) :
    s.sum (fun n => (psiClass q a n h - (h : Real) / q.totient)^2) <= B := by
  have hp : (0 : Real) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum fun n _ => psiClass_sq ha n h).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun chi _ => bound chi).trans_eq (by
    rw [sum_const, card_characters, nsmul_eq_mul])

private def powerWeight (q a m : Nat) : Real :=
  if And (Not m.Prime) ((a : ZMod q) = m) then vonMangoldt m else 0

private theorem psiClass_sub_theta (q a n h : Nat) :
    psiClass q a n h - theta q a n h = (Ioc n (n+h)).sum (powerWeight q a) := by
  rw [psiClass, theta, sum_filter, <- sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  have he : Nat.ModEq q m a <-> (a : ZMod q) = m :=
    (ZMod.natCast_eq_natCast_iff m a q).symm.trans eq_comm
  by_cases pm : m.Prime
  case pos => simp [powerWeight, pm, he, ArithmeticFunction.vonMangoldt_apply_prime pm]
  case neg => simp [powerWeight, pm]

/-- At a fixed offset each proper power occurs at most once. -/
private theorem offset_sq_le (q a X k : Nat) (hX : 1 <= X) (hk : k < X) :
    (starts X).sum (fun n => powerWeight q a (n+1+k)^2) <=
      Real.log (5*X) * (Chebyshev.psi (5*X) - Chebyshev.theta (5*X)) := by
  have f : Nat.floor (5*(X : Real)) = 5*X := by
    rw [show 5*(X : Real) = ((5*X : Nat) : Real) by push_cast; rfl, Nat.floor_natCast]
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, f, sum_filter, mul_sum]
  have l : 0 <= Real.log (5*X) := Real.log_nonneg (by
    have : (1 : Real) <= X := by exact_mod_cast hX
    linarith)
  have hn (n : Nat) (hs : Membership.mem (starts X) n) :
      Membership.mem (Ioc 0 (5*X)) (n+1+k) := by
    have := (mem_Icc.mp hs).2
    rw [mem_Ioc]
    omega
  refine sum_le_sum_of_injOn (fun n => n+1+k) ?_ ?_ ?_ ?_
  next => exact fun _ _ _ _ e => Nat.add_right_cancel (Nat.add_right_cancel e)
  next => exact image_subset_iff.mpr hn
  next =>
    intro n hs
    have u := mem_Ioc.mp (hn n hs)
    have ll : vonMangoldt (n+1+k) <= Real.log (5*X) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by positivity) (by exact_mod_cast u.2))
    by_cases pm : (n+1+k).Prime
    case pos => simp [powerWeight, pm]
    case neg =>
      simp only [powerWeight, pm, not_false_eq_true, true_and, ite_true]
      split
      next => exact (sq _).trans_le (mul_le_mul_of_nonneg_right ll
        ArithmeticFunction.vonMangoldt_nonneg)
      next => rw [zero_pow (by decide : Ne 2 0)]; positivity
  next =>
    intro m _ _
    split <;> positivity

private theorem powers_sq_bound (q a X h : Nat) (hX : 1 <= X) (hh : h <= X) :
    (starts X).sum (fun n => (psiClass q a n h - theta q a n h)^2) <=
      (h : Real)^2 * (Real.log (5*X) * (Chebyshev.psi (5*X) - Chebyshev.theta (5*X))) := by
  calc
    _ <= (starts X).sum (fun n =>
        (h : Real) * (range h).sum (fun k => powerWeight q a (n+1+k)^2)) := by
      apply sum_le_sum
      intro n _
      rw [psiClass_sub_theta, <- Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range,
        show n+h+1-(n+1) = h by omega]
      simpa only [card_range] using
        (sq_sum_le_card_mul_sum_sq (s := range h) (f := fun k => powerWeight q a (n+1+k)))
    _ <= _ := by
      rw [<- mul_sum, sum_comm, sq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_sum fun k hk =>
        offset_sq_le q a X k hX ((mem_range.mp hk).trans_le hh)).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul]

/-- Removing proper prime powers costs at most O(X h log^2 X) in the mean square. -/
theorem primePower_mean_square (q a X h : Nat) (hX : 5 <= X) (hh : 100*h^2 <= X) :
    (starts X).sum (fun n => (psiClass q a n h - theta q a n h)^2) <=
      8 * X * h * Real.log X ^ 2 := by
  have hx : 5 <= (X : Real) := by exact_mod_cast hX
  have hx1 : (1 : Real) <= 5*X := by linarith
  have ll := Real.log_nonneg hx1
  have lu : Real.log (5*X) <= 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num : (0 : Real) < 5) hx]
  have hs : (h : Real) * Real.sqrt (5*X) <= X := by
    have hb : 5 * (h : Real)^2 <= X := by exact_mod_cast (show 5*h^2 <= X by omega)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb (by positivity : (0 : Real) <= X)]
  calc
    _ <= _ := powers_sq_bound q a X h (by omega) (by nlinarith)
    _ <= (h : Real)^2 * (Real.log (5*X) * (2 * Real.sqrt (5*X) * Real.log (5*X))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hx1) ll)
        (sq_nonneg _)
    _ = 2 * h * ((h : Real) * Real.sqrt (5*X)) * Real.log (5*X)^2 := by ring
    _ <= 2 * h * (X : Real) * (2 * Real.log X)^2 := by gcongr
    _ = _ := by ring

/-- Character mean squares imply the sliding estimate, uniformly in q and a. -/
theorem si_of_characterSI (h : CharacterSI) : SI := by
  refine h.elim fun C hc => ?_
  have hC := hc.1
  refine Exists.intro (2*C+16) (And.intro (by positivity) ?_)
  filter_upwards [hc.2, eventually_ge_atTop 5] with X bound hX
  intro q inst hq hqx r hr hsize a _ ha
  have hp := psiClass_mean_square ha (starts X) r
    (fun chi => bound q hq hqx chi r hr hsize)
  have hd := primePower_mean_square q a X r hX hsize
  have hl : 1 <= Real.log X := (logt_gt_one (by exact_mod_cast (show 3 <= X by omega))).le
  calc
    _ <= (starts X).sum (fun n =>
        2 * (psiClass q a n r - (r : Real) / q.totient)^2 +
        2 * (psiClass q a n r - theta q a n r)^2) := by
      apply sum_le_sum
      intro n _
      linarith only [sq_nonneg (2 * psiClass q a n r - theta q a n r - (r : Real) / q.totient)]
    _ <= 2 * (C * X * r * Real.log X ^ 7) + 2 * (8 * X * r * Real.log X ^ 2) := by
      rw [sum_add_distrib, <- mul_sum, <- mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
        (mul_le_mul_of_nonneg_left hd (by norm_num))
    _ <= 2 * (C * X * r * Real.log X ^ 7) + 2 * (8 * X * r * Real.log X ^ 7) := by
      have hlog : Real.log X ^ 2 <= Real.log X ^ 7 := by
        gcongr
        norm_num
      gcongr
    _ = _ := by ring

end Young.PrimeOrders
