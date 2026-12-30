module

public import Levels.Completion.Small.Support.Bits

/-! Certificates for unsigned support prefixes. The checker verifies
both permutations, their action on the rectangle and the coverage
of all next rows of the right weight and even overlaps. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Prefix
open Pattern

abbrev Shape := Array Nat
abbrev Stage := Array Shape

def idx (a i : Nat) := (a >>> (4*i)) % 16

def bij (m a b : Nat) : Bool :=
  (List.range m).all fun i => decide (idx a i < m) && (idx b (idx a i) == i)

structure Edge where
  x : Nat
  dst : Nat
  r : Nat
  ri : Nat
  c : Nat
  ci : Nat

def Edge.ok (m : Nat) (z : Shape) (targets : Stage) (e : Edge) : Bool :=
  let y := targets[e.dst]?.getD #[]
  decide (e.dst < targets.size) && bij m e.r e.ri && bij m e.c e.ci &&
    (List.range y.size).all fun i =>
      decide (idx e.r i < z.size + 1) &&
      (List.range m).all fun j =>
        (support y i).testBit j == (support (z.push e.x) (idx e.r i)).testBit (idx e.c j)

def valid (q : Nat) (z : Shape) (targets : Stage) (es : List Edge) : Bool :=
  let w := weights (2*q) (q-1)
  let covered := table (fun x => odds x (2*q)) z.toList ||| table (fun e => 2^e.x) es
  decide (z.size < 2*q) && (w &&& covered == w) && es.all (Edge.ok (2*q) z targets)

def check (q : Nat) (targets : Stage) (inputs : List (Prod Shape (List Edge))) : Bool :=
  inputs.all fun t => valid q t.1 targets t.2

theorem combine {q : Nat} {ys : Stage} {a b : List (Prod Shape (List Edge))}
    (ha : check q ys a = true) (hb : check q ys b = true) : check q ys (a ++ b) = true := by
  simp only [check] at ha hb
  simp only [check,List.all_append,ha,hb,Bool.and_self]

end NearMiss.Levels.Completion.Small.Prefix
