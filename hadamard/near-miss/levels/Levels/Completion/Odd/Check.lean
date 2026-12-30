module

public import Levels.Completion.Residue
public import Levels.Completion.Pattern

/-! The data for each sign pattern consist of a vector e and the
signs on its support modulo eight. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Odd
open Matrix Finset Pattern

abbrev I := Idx 9

def unpack (rows : Array Nat) : Sq 9 := Matrix.of fun i j =>
  ((((rows[i.val]! >>> (2*j.val)) % 4):Nat):Int) - 1

def care (r : Nat) := r % 262144
def bits (r : Nat) := (r >>> 18) % 262144
def vec (r : Nat) : Vec 9 := fun i => ((r >>> (36+4*i.val)) % 16 : Nat)

def support (r : Nat) := cells (care r) (bits r) 18 |||
  cells (care r) (bits r ^^^ care r) 18

def mask (r : Nat) : Mask 9 := fun i => (bits r).testBit i.val
def small (x : Int) := (x+8)%16-8

def word (U V : Sq 9) (r : Nat) : Vec 9 := fun i =>
  small (U.transpose.mulVec (vec r) i - V.transpose.mulVec (act (mask r) (vec r)) i)

def Check (U V : Sq 9) (r : Nat) :=
  let t := U.transpose.mulVec (vec r)
  And (forall i : I, (care r).testBit i.val = false -> vec r i % 8 = 0)
    (And (forall i : I, t i % 8 = 0)
      (And (univ.sum t % 16 = 8) (dotProduct (word U V r) (word U V r) <= 80)))

instance (U V : Sq 9) (r : Nat) : Decidable (Check U V r) := by
  unfold Check
  infer_instance

end NearMiss.Levels.Completion.Odd
