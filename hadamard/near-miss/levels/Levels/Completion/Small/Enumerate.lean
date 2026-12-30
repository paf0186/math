module

public import Levels.Completion.Small.Check
import Mathlib.Tactic

/-! Enumerate every normalized orthogonal signing of a fixed support.
An unsigned row is a bit mask. A signed row has a base four digit
equal to the entry plus one in each column. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small

abbrev Support := Nat -> Nat

def used (s : Support) (i j : Nat) : Bool :=
  (List.range i).any fun k => (s k).testBit j

def pivot (m : Nat) (s : Support) (i : Nat) : Option Nat :=
  (List.range m).find? fun j => used s i j && (s i).testBit j

def digits (m : Nat) (s : Support) (i j : Nat) : List Nat :=
  if (s i).testBit j then
    if used s i j && (pivot m s i != some j) then [0,2] else [2]
  else [1]

def words : Nat -> (Nat -> List Nat) -> List Nat
  | 0, _ => [0]
  | k+1, f => (words k (fun i => f (i+1))).flatMap fun x => (f 0).map fun d => d + 4*x

def entry (x i : Nat) : Int := (((x >>> (2*i)) % 4 : Nat) : Int) - 1

def row (q : Nat) (x : Nat) : Vec q := fun i => entry x i.val

def orthogonal (q x y : Nat) : Bool := decide (dotProduct (row q x) (row q y) = 0)

def enumerated (q : Nat) (s : Support) : Nat -> List (List Nat)
  | 0 => [[]]
  | k+1 => (enumerated q s k).flatMap fun xs =>
    ((words (2*q) (digits (2*q) s k)).filter fun x =>
      xs.all (orthogonal q x)).map (fun x => xs ++ [x])

def support (xs : Array Nat) : Support := fun i => xs[i]?.getD 0
def other (q : Nat) (s : Support) : Support := fun i => (2^(2*q) - 1) ^^^ (s i)

def one := support #[31,47,55,59,61,62,1984,3008,3520,3776,3904,3968]
def two := support #[31,47,55,248,376,440,1984,3008,3520,3587,3589,3590]
def three := support #[31,47,241,242,820,824,1984,3008,3139,3203,3340,3596]
def four := support #[31,227,364,692,1329,1578,1984,2437,2630,2840,3145,3218]

end NearMiss.Levels.Completion.Small
