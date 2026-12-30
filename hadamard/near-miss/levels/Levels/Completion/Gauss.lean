module

public import Levels.Completion.Normal
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! A ternary quadratic sum obstruction to complementary pairs. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Ternary
open Matrix Finset

abbrev F := ZMod 3
abbrev W (n : Nat) := Fin n -> F
def phase (x : F) : Int := if x = 0 then 2 else -1
def Q {n : Nat} (x : W n) := dotProduct x x

theorem block : forall t : F, (univ.sum fun x : F => univ.sum fun y : F =>
    phase (x*x + (y*y+t))) = -3 * phase t := by decide +kernel

theorem vanish : forall a b c : F, Ne c 0 ->
    (univ.sum fun t : F => phase (a+2*(b+t*c))) = 0 := by decide +kernel

theorem split_sum (n : Nat) (f : F -> Int) :
    (univ.sum fun x : W (n+1) => f (Q x)) =
    (univ.sum fun u : F => univ.sum fun v : W n => f (u*u+Q v)) := by
  let e : Equiv (Prod F (W n)) (W (n+1)) := Fin.consEquiv (fun _ => F)
  rw [<- e.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [e,Fin.consEquiv_apply,Q,dotProduct]
  rw [Fin.sum_univ_succ]
  simp

def G (n : Nat) : Int := univ.sum fun x : W n => phase (Q x)

theorem step (n : Nat) : G (n+2) = -3 * G n := by
  unfold G
  rw [split_sum (n+1) phase]
  have e (x : F) := split_sum n (fun t => phase (x*x+t))
  simp_rw [e]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun v _ => block (Q v)

theorem gauss (q : Nat) : G (2*q) = (-3)^q * 2 := by
  induction q with
  | zero =>
    change G 0 = _
    simp [G,phase,Q,dotProduct]
  | succ q ih =>
    rw [Nat.mul_succ,step,ih,pow_succ]
    ring

variable {m : Nat}

theorem shift (f : W m -> Int) (v : W m) :
    (univ.sum fun x => f (x+v)) = univ.sum f :=
  (Equiv.mk (fun x => x+v) (fun x => x-v) (by intro x; simp)
    (by intro x; simp)).sum_comp f

theorem nonneg (a : F) (z : W m) (h : z = 0 -> a = 0) :
    0 <= (univ.sum fun y : W m => phase (a+2*dotProduct y z)) := by
  by_cases hz : z = 0
  . have ha := h hz
    subst z a
    exact sum_nonneg fun y _ => by simp [phase]
  have he : Exists fun i => Ne (z i) 0 := by
    by_contra! e
    exact hz (funext e)
  cases he
  rename_i i hi
  let f (y : W m) := phase (a+2*dotProduct y z)
  have e (t : F) : (univ.sum fun y : W m => phase (a+2*(dotProduct y z+t*z i))) =
      univ.sum f := by
    simpa only [f,add_dotProduct,single_dotProduct] using shift f (Pi.single i t)
  have g : (univ.sum fun t : F => univ.sum fun y : W m =>
      phase (a+2*(dotProduct y z+t*z i))) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun y _ => vanish a _ _ hi
  simp only [e,sum_const,nsmul_eq_mul] at g
  have card : (Fintype.card F : Int) = 3 := by decide +kernel
  rw [card_univ,card] at g
  change 0 <= univ.sum f
  omega

theorem sign_sum (A : Matrix (Fin m) (Fin m) F)
    (hker : forall x, A.mulVec x = 0 -> Q x = 0)
    (hiso : forall y, Q (A.transpose.mulVec y) = 0) : 0 <= G m := by
  let f (x y : W m) := phase (Q x+2*dotProduct y (A.mulVec x))
  have h : 0 <= (univ.sum fun x => univ.sum (f x)) :=
    sum_nonneg fun x _ => nonneg (Q x) _ (hker x)
  have row (y : W m) : (univ.sum fun x => f x y) = G m := by
    have e (x : W m) : f x y = phase (Q (x + A.transpose.mulVec y)) := by
      have hy := hiso y
      unfold Q at hy
      unfold f Q
      rw [add_dotProduct,dotProduct_add,dotProduct_add,hy,
        dotProduct_comm (A.transpose.mulVec y) x,dotProduct_transpose_mulVec]
      congr 1
      ring
    simp_rw [e]
    exact shift (fun x => phase (Q x)) _
  rw [sum_comm] at h
  have hh : 0 <= univ.sum (fun _ : W m => G m) :=
    le_trans h (le_of_eq (sum_congr rfl fun y _ => row y))
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hm : 0 < (Fintype.card (W m) : Int) := by exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hh hm

end NearMiss.Levels.Completion.Ternary
