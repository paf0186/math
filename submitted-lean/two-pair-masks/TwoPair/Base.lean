module

public import TwoPair.Product

/-!
# Aperiodic base sequences and Golay recursion

Correlations are tested against an arbitrary integer function of the signed
difference of positions. Taking the point indicators recovers the usual
definition. This version allows us to fold differences modulo any length.
-/

@[expose] public section

namespace TwoPair.Base

open Finset
abbrev Word (n : ℕ) := Fin n → ℤ

variable {n r : ℕ}

def pm (a : Word n) := ∀ i, IsSign (a i)

/-- Autocorrelation of a finite word tested against a function of the lag. -/
def test (a : Word n) (F : ℤ → ℤ) :=
  ∑ i, ∑ j, a i * a j * F ((j.val : ℤ) - i.val)

structure Golay (a b : Word n) : Prop where
  left : pm a
  right : pm b
  cancel (F : ℤ → ℤ) : test a F + test b F = 2 * (n : ℤ) * F 0

structure BS (a b : Word n) (c d : Word r) : Prop where
  a_sign : pm a
  b_sign : pm b
  c_sign : pm c
  d_sign : pm d
  cancel (F : ℤ → ℤ) :
    test a F + test b F + (test c F + test d F) = 2 * ((n : ℤ)+r) * F 0

theorem Golay.combine {a b : Word n} {c d : Word r} (ha : Golay a b) (hb : Golay c d) :
    BS a b c d := by
  refine ⟨ha.left,ha.right,hb.left,hb.right,fun F => ?_⟩
  rw [ha.cancel,hb.cancel]
  ring

def join (a : Word n) (b : Word r) : Word (n+r) := Fin.append a b

theorem pm.join {a : Word n} {b : Word r} (ha : pm a) (hb : pm b) : pm (Base.join a b) := by
  intro i
  refine Fin.addCases (m:=n) (n:=r) ?_ ?_ i
  · intro j
    simpa [Base.join] using ha j
  · intro j
    simpa [Base.join] using hb j

theorem pm.neg {a : Word n} (ha : pm a) : pm (-a) := fun i => (ha i).neg

/-- Both boundaries of a concatenation are dealt with in one identity. -/
theorem test_join (a : Word n) (b : Word r) (F : ℤ → ℤ) :
    test (join a b) F + test (join a (-b)) F = 2 * (test a F + test b F) := by
  simp only [test,Fin.sum_univ_add (a := n) (b := r),join,Fin.append_left,Fin.append_right,
    Fin.val_castAdd,Fin.val_natAdd,Pi.neg_apply,Nat.cast_add,add_sub_add_left_eq_sub]
  simp only [neg_mul,mul_neg,neg_neg,sum_neg_distrib,sum_add_distrib]
  ring

theorem Golay.double {a b : Word n} (h : Golay a b) :
    Golay (join a b) (join a (-b)) := by
  refine ⟨h.left.join h.right,h.left.join h.right.neg,fun F => ?_⟩
  rw [test_join,h.cancel,Nat.cast_add]
  ring

theorem one : Golay (fun _ : Fin 1 => 1) (fun _ => 1) := by
  refine ⟨fun _ => .inl rfl,fun _ => .inl rfl,fun F => ?_⟩
  simp [test]
  ring

theorem powers (k : ℕ) : ∃ a b : Word (2^k), Golay a b := by
  induction k with
  | zero => exact ⟨_,_,one⟩
  | succ k ih =>
    obtain ⟨a,b,h⟩ := ih
    rw [pow_succ,mul_two]
    exact ⟨_,_,h.double⟩

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def place (p : Fin n → G) (a : Word n) (x : G) :=
  ∑ i, if p i = x then a i else 0

omit [AddCommGroup G] in
theorem place_at {p : Fin n → G} (hp : Function.Injective p) (a : Word n) (i : Fin n) :
    place p a (p i) = a i := by simp [place,hp.eq_iff]

omit [AddCommGroup G] in
theorem place_away {p : Fin n → G} {x : G} (hp : ∀ i, p i ≠ x) (a : Word n) :
    place p a x = 0 := by simp [place,hp]

variable [Fintype G]

theorem place_corr (p : Fin n → G) (a : Word n) (d : G) :
    corr (place p a) (place p a) d =
      ∑ i, ∑ j, a i * a j * (if p j - p i = d then 1 else 0) := by
  rw [corr]
  unfold place
  simp only [sum_mul_sum]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro i
  rw [sum_comm]
  apply Fintype.sum_congr
  intro j
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp [mul_ite,sub_eq_iff_eq_add']

theorem place_test (c g : G) (a : Word n) (d : G) :
    let w := place (fun i => c + i.val • g) a
    corr w w d = test a (fun t => if t • g = d then 1 else 0) := by
  dsimp only
  rw [place_corr]
  simp only [test,sub_smul,natCast_zsmul,add_sub_add_left_eq_sub]

end TwoPair.Base
