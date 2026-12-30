import Eight.Squares
import Eight.ProjectiveFactor
import Eight.BinaryFactor
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds

/- Young 2612.10047, Lemma 4.1. The sum of divisors of the weight
bounds each prime power order and multiplies over coprime weights. -/
namespace Young.Eight.SquareFactors
open Second OddPart Finset ArithmeticFunction
open Matrix hiding Exists

def Bounded (r : Nat) : Prop :=
  Exists fun b : Nat => Odd b /\ b <= sigma 1 (r^2) /\
    Exists fun A : Mat (Fin b) => Factor A ((r^2 : Nat) : Real)

variable {r s : Nat}

private theorem of_matrix {I : Type} [Fintype I] [DecidableEq I] {A : Mat I}
    (factor : Factor A ((r^2 : Nat) : Real)) (odd : Odd (Fintype.card I))
    (le : Fintype.card I <= sigma 1 (r^2)) : Bounded r := by
  let e := Fintype.equivFin I
  refine Exists.intro _ (And.intro odd (And.intro le
    (Exists.intro (reindex e e A) (Factor.mk ?_ ?_ ?_))))
  . exact fun i j => factor.entries (e.symm i) (e.symm j)
  . rw [transpose_reindex, factor.tr]
  . simp only [reindex_apply, submatrix_mul_equiv, factor.square]
    change ((r^2 : Nat) : Real) .* ((1 : Mat I).submatrix e.symm e.symm) = _
    rw [submatrix_one_equiv]

private theorem product (cop : r.Coprime s) (a : Bounded r) (b : Bounded s) :
    Bounded (r*s) := by
  cases a with | intro m h =>
  cases b with | intro n g =>
  cases h.2.2 with | intro A ha =>
  cases g.2.2 with | intro B hb =>
  apply of_matrix (A := A *K B)
  . refine Factor.mk (fun i j => (ha.entries i.1 j.1).mul (hb.entries i.2 j.2)) ?_ ?_
    . rw [<- kroneckerMap_transpose, ha.tr, hb.tr]
    . rw [<- mul_kronecker_mul, ha.square, hb.square, smul_kronecker, kronecker_smul,
        one_kronecker_one, smul_smul, mul_pow, Nat.cast_mul]
  . simpa using h.1.mul g.1
  . rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (cop.pow 2 2)]
    simpa using Nat.mul_le_mul h.2.1 g.2.1

private theorem projective_bound (hr : 1 < r) : r^2+r+1 <= sigma 1 (r^2) := by
  have lt : r < r^2 := by nlinarith
  have pos : r^2 <> 0 := by omega
  rw [sigma_one_apply]
  calc
    _ = ({r^2,r,1} : Finset Nat).sum id := by
      simp [lt.ne', hr.ne', add_assoc]
    _ <= _ := by
      apply sum_le_sum_of_subset_of_nonneg
      . rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
        exact And.intro (Nat.mem_divisors_self _ pos) (And.intro
          (Nat.mem_divisors.mpr (And.intro (dvd_pow_self _ (by decide)) pos))
          (Nat.one_mem_divisors.mpr pos))
      . exact fun _ _ _ => Nat.zero_le _

private theorem projective {p n : Nat} (hp : p.Prime) (h : p <> 2) (hn : 0 < n) :
    Bounded (p^n) := by
  classical
  let : Fact p.Prime := Fact.mk hp
  let F := GaloisField p n
  let : Fintype F := Fintype.ofFinite _
  let : Fintype (ProjectiveFactor.Plane F) := Fintype.ofFinite _
  have size : Fintype.card F = p^n := by
    rw [<- Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  have odd : Odd (p^n) := (hp.odd_of_ne_two h).pow
  apply of_matrix (A := ProjectiveFactor.matrix F)
  . rw [Nat.cast_pow, <- size]
    exact ProjectiveFactor.factor (by rw [ringChar.eq F p]; exact h)
  . rw [ProjectiveFactor.order, size]
    exact (odd.pow.add_odd odd).add_one
  . rw [ProjectiveFactor.order, size]
    exact projective_bound (Nat.one_lt_pow hn.ne' hp.one_lt)

private theorem binary (n : Nat) : Bounded (2^n) := by
  classical
  let F := GaloisField 2 (2*n+1)
  let : Fintype F := Fintype.ofFinite _
  have size : Fintype.card F = 2^(2*n+1) := by
    rw [<- Nat.card_eq_fintype_card, GaloisField.card 2 _ (by omega)]
  apply of_matrix (BinaryFactor.factor size)
  . rw [Fintype.card_units, size, pow_succ', Nat.odd_iff]
    have : 0 < 2^(2*n) := by positivity
    omega
  . rw [Fintype.card_units, size, <- pow_mul, mul_comm n 2, sigma_one_apply_prime_pow Nat.prime_two,
      Nat.geomSum_eq (by decide : 2 <= 2)]
    simp

theorem bounded (r : Nat) (hr : 0 < r) : Bounded r := by
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simpa using binary 0
  | prime_pow p n hp hn =>
    by_cases e : p = 2
    . subst p; exact binary n
    . exact projective hp e hn
  | coprime a b ha hb cop ia ib => exact product cop (ia (by omega)) (ib (by omega))

private theorem sigma_bound (m : Nat) :
    (sigma 1 m : Real) <= m*(1+Real.log m) := by
  have le : m.divisors.sum (fun d => Inv.inv (d : Real)) <= 1+Real.log m := by
    apply le_trans _ (harmonic_le_one_add_log m)
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    . intro d hd
      exact mem_Icc.mpr (And.intro (Nat.pos_of_mem_divisors hd) (Nat.divisor_le hd))
    . intros; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg m))
  rw [sigma_eq_sum_div, Nat.cast_sum, mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro d hd
  have pos := Nat.pos_of_mem_divisors hd
  rw [pow_one, Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity), div_eq_mul_inv]

theorem order_bound (r : Nat) :
    (sigma 1 (r^2) : Real) <= (r : Real)^2*(1+2*Real.log r) := by
  have h := sigma_bound (r^2)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  exact h

end Young.Eight.SquareFactors

namespace Young.Eight

theorem squareFactors : SquareFactors := by
  intro r hr
  cases SquareFactors.bounded r hr with | intro b h =>
  refine Exists.intro b (And.intro h.1 (And.intro ?_ h.2.2))
  apply (Nat.cast_le.mpr h.2.1).trans
  apply (SquareFactors.order_bound r).trans
  have hl := Real.log_nonneg (show (1 : Real) <= r by exact_mod_cast hr)
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end Young.Eight
