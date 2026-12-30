module

public import Levels.HallCensus.Seven
import Mathlib.Tactic

/-! Point a set of four rows at one of the four columns on the smaller
side of its product cut. The upper bound on the number of orbits uses
only verified signed symmetries of the given Hadamard matrices. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked
open _root_.Levels.DistanceExamples

def weight (x : Nat) : Nat -> Nat
  | 0 => 0
  | n+1 => weight x n + (if x.testBit n then 1 else 0)

def choices (h : Array Nat) (a b c d : Nat) : List Nat :=
  let get := fun i : Nat => h[i]?.getD 0
  let x := get a ^^^ get b ^^^ get c ^^^ get d
  let w := weight x 20
  if w = 4 \/ w = 16 then
    let mask := 2^a + 2^b + 2^c + 2^d
    ((List.range 20).filter fun j => x.testBit j == decide (w = 4)).map
      fun j => mask + (j <<< 20)
  else []

def marks (h : Array Nat) : List Nat :=
  (List.range 20).flatMap fun d => (List.range d).flatMap fun c =>
    (List.range c).flatMap fun b => (List.range b).flatMap fun a =>
      choices h a b c d

def atRow (v : Nat) (i : I) := v.testBit i.val
def pivot (v : Nat) := v >>> 20
def vertex (x : Nat) := x % 2^25
def parent (x : Nat) := (x >>> 25) % 2048
def edge (x : Nat) := (x >>> 36) % 16
def depth (x : Nat) := x >>> 40

structure Gen where
  r : Nat
  ri : Nat
  c : Nat
  ci : Nat
  s : Nat
  t : Nat

def ix (r i : Nat) := (r >>> (5*i)) % 32

def bij (r ri : Nat) :=
  (List.range 20).all fun i => decide (ix r i < 20) && (ix ri (ix r i) == i)

def Gen.valid (h : Array Nat) (g : Gen) : Bool :=
  bij g.r g.ri && bij g.c g.ci &&
  (List.range 20).all fun i => (List.range 20).all fun j =>
    ((h[i]?.getD 0).testBit j ^^ g.s.testBit i ^^ g.t.testBit j) ==
      (h[ix g.r i]?.getD 0).testBit (ix g.c j)

def Gen.sends (v w : Nat) (g : Gen) : Bool :=
  decide (pivot v < 20) && (ix g.c (pivot v) == pivot w) &&
    (List.range 20).all fun i => v.testBit i == w.testBit (ix g.r i)

def good (gs : Array Gen) (roots forest : Array Nat) (i : Nat) : Bool :=
  let w := forest[i]?.getD 0
  let v := forest[parent w]?.getD 0
  if depth w = 0 then roots[parent w]? == some (vertex w) else
    decide (parent w < forest.size) && decide (depth v < depth w) &&
    (gs[edge w]?.any (Gen.sends (vertex v) (vertex w)))

def verified (gs : Array Gen) (roots forest : Array Nat) : Bool :=
  (List.range forest.size).all (good gs roots forest)

end NearMiss.Levels.HallCensus.Marked
