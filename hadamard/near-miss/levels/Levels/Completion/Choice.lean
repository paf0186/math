module

public import Levels.Completion.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choice of a transversal and the short odd vector obstruction. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
variable {q : Nat}
abbrev Mask (q : Nat) := Idx q -> Bool

def act (s : Mask q) (x : Vec q) : Vec q := fun i => if s i then -x i else x i

def twist (s : Mask q) (U : Sq q) : Sq q :=
  Matrix.of fun i => if s i then -U i else U i

theorem Gram.twist_rows {U : Sq q} {k : Int} (h : Gram U k) (s : Mask q) :
    Gram (twist s U) k := by
  apply gram_dot.mpr
  intro i j
  have e := gram_dot.mp h i j
  change dotProduct (if s i then -U i else U i) (if s j then -U j else U j) = _
  by_cases he : i=j
  . subst j
    cases hs : s i <;> simp [e]
  cases hs : s i <;> cases ht : s j <;> simp [e,he]

theorem twist_transpose (s : Mask q) (U : Sq q) (x : Vec q) :
    (twist s U).transpose.mulVec x = U.transpose.mulVec (act s x) := by
  funext j
  simp only [Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro i _
  cases hs : s i <;> simp [twist,act,hs]

theorem twist_vec (s : Mask q) (U : Sq q) (x : Vec q) :
    (twist s U).mulVec x = act s (U.mulVec x) := by
  funext i
  change dotProduct (if s i then -U i else U i) x =
    if s i then -dotProduct (U i) x else dotProduct (U i) x
  split <;> simp

theorem swap_signs {c d : Vec q} (h : Signs (join c d)) : Signs (join c (-d)) := by
  rintro (i|i)
  . simpa [join,sub_eq_add_neg] using h (.inr i)
  simpa [join] using h (.inl i)

namespace Pair
variable (p : Pair q)

def pick (s : Mask q) : Pair q where
  order := p.order
  U := twist s p.U
  V := p.V
  signs := by
    intro i
    change Signs (join (p.V i) (if s i then -p.U i else p.U i))
    split
    . exact swap_signs (p.signs i)
    exact p.signs i
  low := p.low.twist_rows s
  high := p.high

def Admits := Exists fun s => (p.pick s).Complete

theorem test (s : Mask q) (w : Vec q) : Iff ((p.pick s).L w)
    (forall j, Dvd.dvd (a q) (univ.sum fun i =>
      p.U i j * (if s i then -dotProduct (p.V i) w else dotProduct (p.V i) w))) := by
  unfold L T
  rw [neg_mulVec,<- mulVec_mulVec]
  change Iff (forall i, Dvd.dvd (a q) (-((twist s p.U).transpose.mulVec (p.V.mulVec w) i))) _
  rw [twist_transpose]
  simp only [dvd_neg]
  rfl

theorem characteristic (eq : q % 2 = 0) (hc : p.Complete) {w : Vec q}
    (hw : p.L w) (ho : forall i, w i % 2 = 1) :
    (2*(q:Int)) * a q <= dotProduct w w := by
  cases (p.basis_iff eq).mp hc
  rename_i C hC
  have step (i : Idx q) : a q * a q <= C.mulVec w i * C.mulVec w i := by
    have hh : dotProduct (C i) (C i) = a q := (gram_dot.mp hC.1 i i).trans (ite_eq_left rfl)
    have hz := odd_dot (c := C i) (by rw [hh]; unfold a; omega) ho
    cases p.integral eq (hC.2 i) hw
    rename_i k hk
    change a q * a q <= dotProduct (C i) w * dotProduct (C i) w
    have hn : Ne k 0 := by
      intro h
      rw [hk,h,mul_zero] at hz
      contradiction
    have hab := p.apos
    rcases (show Or (k <= -1) (1 <= k) by omega) with hk'|hk'
    . have hle : dotProduct (C i) w <= -a q := by nlinarith
      nlinarith
    have hle : a q <= dotProduct (C i) w := by nlinarith
    nlinarith
  have e : univ.sum (fun _ : Idx q => a q * a q) <= dotProduct (C.mulVec w) (C.mulVec w) :=
    sum_le_sum fun i _ => step i
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,hC.1.dot (ne_of_gt p.apos)] at e
  push_cast at e
  apply le_of_mul_le_mul_left _ p.apos
  convert e using 1
  ring

theorem obstruction (eq : q % 2 = 0)
    (table : forall s : Mask q, Exists fun w : Vec q => And (forall i, w i % 2 = 1)
      (And (dotProduct w w < 2*(q:Int)*a q)
        (forall j, Dvd.dvd (a q) (univ.sum fun i =>
          p.U i j * (if s i then -dotProduct (p.V i) w else dotProduct (p.V i) w))))) :
    Not p.Admits := by
  intro h
  cases h
  rename_i s hs
  cases table s
  rename_i w hw
  exact not_lt_of_ge ((p.pick s).characteristic eq hs ((p.test s w).mpr hw.2.2) hw.1) hw.2.1

end Pair
end NearMiss.Levels.Completion
