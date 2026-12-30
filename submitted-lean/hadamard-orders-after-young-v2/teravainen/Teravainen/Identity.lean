import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-! The two Heath-Brown identities used in the proof of
Matomaki, Shao, Tao and Teravainen, arXiv:2204.03754v4, Lemma 2.16. -/

open Finset ArithmeticFunction
noncomputable section
namespace Teravainen.Identity

abbrev AF := ArithmeticFunction Real

def mu (Z : Nat) : AF :=
  ZeroHom.mk (fun d => if d <= Z then (moebius d : Real) else 0) (by simp)

def coeff (L j : Nat) : Int := (-1) ^ j * (L.choose (j+1) : Int)

def term (Z j : Nat) (g : AF) : AF :=
  mu Z ^ (j+1) * (zeta : AF) ^ j * g

def eval (n : Nat) : AddMonoidHom AF Real where
  toFun f := f n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem support {f g : AF} {u v : Nat}
    (hf : forall n, n < u -> f n = 0) (hg : forall n, n < v -> g n = 0)
    (n : Nat) (hn : n < u*v) : (f*g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases hu : p.1 < u
  next => rw [hf _ hu, zero_mul]
  next =>
    have hv : p.2 < v := by
      by_contra! hw
      exact hn.not_ge ((Nat.mul_le_mul (not_lt.mp hu) hw).trans_eq h)
    rw [hg _ hv, mul_zero]

private theorem support_pow {f : AF} {u : Nat} (hf : forall n, n < u -> f n = 0)
    (L n : Nat) (hn : n < u ^ L) : (f ^ L) n = 0 := by
  induction L generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [pow_zero, one_apply_ne (by omega)]
  | succ L ih =>
    rw [pow_succ] at hn
    rw [pow_succ]
    exact support ih hf _ hn

private theorem remainder (Z : Nat) (n : Nat) (hn : n < Z+1) :
    (1 - mu Z * (zeta : AF)) n = 0 := by
  have e : (1 : AF) - mu Z * (zeta : AF) = ((moebius : AF) - mu Z) * (zeta : AF) := by
    rw [sub_mul, coe_moebius_mul_coe_zeta]
  rw [e]
  refine support (u := Z+1) (v := 1) ?_ ?_ _ (by omega)
  next =>
    intro d hd
    change eval d ((moebius : AF) - mu Z) = 0
    rw [map_sub]
    change (moebius d : Real) - (if d <= Z then (moebius d : Real) else 0) = 0
    simp [show d <= Z by omega]
  next =>
    intro d hd
    rw [show d = 0 by omega, ArithmeticFunction.map_zero]

private theorem binomial (L : Nat) (x : AF) :
    1 - (1-x)^L = (range L).sum fun j => (coeff L j : AF) * x ^ (j+1) := by
  rw [sub_eq_neg_add 1 x, add_pow, sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  rw [show forall a : AF, 1 - (a+1) = -a by intro a; ring, <- sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show -x = (-1 : AF)*x by ring, mul_pow]
  unfold coeff
  push_cast
  rw [pow_succ (-1 : AF)]
  ring

theorem expansion (f : AF) (L Z n : Nat) (hn : n < (Z+1) ^ L) :
    f n = (range L).sum fun j => (coeff L j : Real) * term Z j (zeta * f) n := by
  let x := mu Z * (zeta : AF)
  have hz : ((1-x)^L * f) n = 0 :=
    support (support_pow (remainder Z) L)
      (v := 1) (fun d hd => by rw [show d = 0 by omega, ArithmeticFunction.map_zero])
      _ (by simpa using hn)
  calc
    f n = eval n ((1 - (1-x)^L) * f) := by
      rw [sub_mul, one_mul, map_sub]
      change f n = f n - ((1-x)^L * f) n
      rw [hz, sub_zero]
    _ = _ := by
      rw [binomial, sum_mul, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, <- zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
      have e : x ^ (j+1) * f = term Z j (zeta * f) := by
        unfold x term
        rw [mul_pow, pow_succ (zeta : AF)]
        ring
      rw [e]
      rfl

theorem mangoldt (L Z n : Nat) (hn : n < (Z+1) ^ L) :
    vonMangoldt n = (range L).sum fun j =>
      (coeff L j : Real) * term Z j ArithmeticFunction.log n := by
  simpa only [zeta_mul_vonMangoldt] using expansion vonMangoldt L Z n hn

theorem mobius (L Z n : Nat) (hn : n < (Z+1) ^ L) :
    (moebius n : Real) = (range L).sum fun j =>
      (coeff L j : Real) * term Z j 1 n := by
  simpa only [coe_zeta_mul_coe_moebius, intCoe_apply] using expansion (moebius : AF) L Z n hn

end Teravainen.Identity
