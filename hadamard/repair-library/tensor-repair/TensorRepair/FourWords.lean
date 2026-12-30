import TensorRepair.Examples

/-! The independent four-word witness in verify_witness.py. -/
open Matrix Finset
open scoped TensorRepair.Ascii

namespace TensorRepair.FourWords

abbrev P := Fin 12
abbrev V := Fin 8
abbrev I := P >< V

def masks : Array (Array Nat) :=
  #[#[194,72,42],#[250,52,152],#[205,14,80],#[151,137,18]]

def codes : Array (Array Int) :=
  #[#[1,2,3,4],#[-2,1,-8,7],#[-3,8,1,-6],#[-4,-7,6,1]]

def position (p q : P) : Int >< Nat >< Nat :=
  let a := p.val / 3
  let b := q.val / 3
  let i := p.val % 3
  let j := q.val % 3
  let c := (codes[a]?.getD #[])[b]?.getD 1
  let k := if a = b then (j+3-i)%3 else if c.natAbs <= 4 then (6-i-j)%3 else (i+j)%3
  (if c < 0 then -1 else 1,(c.natAbs-1)%4,k)

def factor (p q : P) : Int :=
  let (s,a,k) := position p q
  s * (if a <> 0 /\ k = 0 then -1 else 1)

def word (p q : P) (i : V) : Int :=
  let (s,a,k) := position p q
  let mask := (masks[a]?.getD #[])[k]?.getD 0
  if mask.testBit i.val then -s else s

def plus (i j : V) : V := Fin.ofNat 8 (i.val ^^^ j.val)

def matrix : Matrix I I Rat := Matrix.of fun x y => (word x.1 y.1 (plus x.2 y.2) : Rat)

def total (p q : P) : Int := factor p q * univ.sum (word p q)

def correlation (p q : P) (d : V) : Int :=
  univ.sum fun a : P => univ.sum fun j : V => word p a j * word q a (plus d j)

set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

private def outer (p q : P) : Rat := J8_factor p q

theorem same_factor : forall p q, (factor p q : Rat) = J8_factor p q := by
  exact (by decide +kernel : forall p q, (factor p q : Rat) = outer p q)

theorem sums : forall p q, total p q = 4 \/ total p q = 2 := by decide +kernel

theorem counts :
    (univ.filter (fun i : P >< P => total i.1 i.2 = 4)).card = 48 /\
    (univ.filter (fun i : P >< P => total i.1 i.2 = 2)).card = 96 := by decide +kernel

theorem correlations : forall p q d, correlation p q d =
    if p = q /\ d = 0 then 96 else 0 := by decide +kernel

end TensorRepair.FourWords
