module

public import Levels.Completion.Pair
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! Checking short odd witnesses on subcubes of the sign choices. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Counterexample
open Matrix Finset

abbrev I := Fin 16
abbrev Vec := I -> Int
abbrev Mat := Matrix I I Int

structure Cube where
  care : Nat
  bits : Nat
  word : Nat
  residues : Nat

def Cube.w (c : Cube) (i : I) : Int :=
  2 * (((c.word >>> (3*i.val)) % 8 : Nat) : Int) - 7

def Cube.z (c : Cube) (i : I) : Int :=
  (((c.residues >>> (3*i.val)) % 8 : Nat) : Int)

def signed (b : Bool) (z : Int) : Int := if b then -z else z

def numerator (U : Mat) (s : I -> Bool) (v : Vec) (j : I) : Int :=
  univ.sum fun i => U i j * signed (s i) (v i)

def Cube.Check (c : Cube) (V U : Mat) : Prop :=
  And (dotProduct c.w c.w = 56)
    (And (forall i, And (dotProduct (V i) c.w % 7 = c.z i)
                         (c.care.testBit i = false -> c.z i = 0))
         (forall j, numerator U (fun i => c.bits.testBit i) c.z j % 7 = 0))

instance (c : Cube) (V U : Mat) : Decidable (c.Check V U) := by
  unfold Cube.Check
  infer_instance

def Cube.Compatible (c : Cube) (s : I -> Bool) : Prop :=
  forall i : I, c.care.testBit i = true -> s i = c.bits.testBit i

abbrev ShortOdd (V U : Mat) (s : I -> Bool) : Prop :=
  Exists fun w : Vec => And (forall i, w i % 2 = 1)
    (And (dotProduct w w = 56)
         (forall j, Dvd.dvd 7 (numerator U s (fun i => dotProduct (V i) w) j)))

theorem Cube.sound {c : Cube} {V U : Mat} (hc : c.Check V U)
    {s : I -> Bool} (hs : c.Compatible s) : ShortOdd V U s := by
  refine Exists.intro c.w (And.intro (fun i => ?_) (And.intro hc.1 fun j => ?_))
  . unfold Cube.w
    omega
  have hz (i : I) : signed (s i) (c.z i) = signed (c.bits.testBit i) (c.z i) := by
    cases e : c.care.testBit i
    . rw [(hc.2.1 i).2 e]
      cases s i <;> cases c.bits.testBit i <;> simp [signed]
    rw [hs i e]
  have hd (i : I) : Dvd.dvd 7
      (signed (s i) (dotProduct (V i) c.w) - signed (s i) (c.z i)) := by
    have ha := Int.dvd_neg.mpr (Int.dvd_sub_self_of_emod_eq (hc.2.1 i).1)
    rw [neg_sub] at ha
    cases s i
    . simpa [signed] using ha
    unfold signed
    simp only [ite_true]
    rw [show -(dotProduct (V i) c.w) - -(c.z i) =
          -(dotProduct (V i) c.w - c.z i) by ring]
    exact Int.dvd_neg.mpr ha
  apply (Int.dvd_iff_dvd_of_dvd_sub (c := numerator U (fun i => c.bits.testBit i) c.z j) ?_).2
  . exact Int.dvd_iff_emod_eq_zero.mpr (hc.2.2 j)
  unfold numerator
  rw [<- Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => by
    rw [<- mul_sub, <- hz i]
    exact dvd_mul_of_dvd_right (hd i) _

theorem shortOdd_not {V U : Mat} {s : I -> Bool}
    (h : ShortOdd V U (fun i => !(s i))) : ShortOdd V U s := by
  cases h
  rename_i w hw
  refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1 fun j => ?_))
  have eq (j : I) : numerator U (fun i => !(s i)) (fun i => dotProduct (V i) w) j =
      -(numerator U s (fun i => dotProduct (V i) w) j) := by
    unfold numerator
    rw [<- Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hsi : s i <;> simp [signed, hsi, mul_neg]
  have hd := hw.2.2 j
  rw [eq j] at hd
  exact Int.dvd_neg.mp hd

end NearMiss.Levels.Completion.Counterexample
