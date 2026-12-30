module

public import Levels.DistanceExamples
import Mathlib.Tactic

/-! Off-diagonal two by two orientations in the order twelve Hall census.
The table is sorted by pattern. The second coordinate specifies which
rows and columns to swap in the reference form. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Orientations
open _root_.Levels _root_.Levels.DistanceExamples Cutoff

abbrev I := Fin 12
abbrev M := Mat 12

def group (i : I) : Nat := if i.val < 4 then i.val else (i.val-4)/2

def sign (w : Nat) (i j : I) : Int :=
  let a := group i
  let b := group j
  if i.val < 4 || j.val < 4 then (if a = b then -1 else 1)
  else if a = b then 1
  else if w.testBit (3*a + (if b < a then b else b-1)) = (i.val % 2 != j.val % 2)
    then -1 else 1

def form (w : Nat) : M := Matrix.of (sign w)

def test (w : Nat) : Bool :=
  let x := form w
  decide (rowDot x 4 6 = 0) && decide (rowDot x 4 8 = 0) &&
  decide (rowDot x 4 10 = 0) && decide (rowDot x 6 8 = 0) &&
  decide (rowDot x 6 10 = 0) && decide (rowDot x 8 10 = 0)

def swap (u : Nat) (i : I) : I :=
  if 4 <= i.val && u.testBit (group i) then
    if h : i.val % 2 = 0 then Fin.mk (i.val+1) (by omega) else Fin.mk (i.val-1) (by omega)
  else i

def table : List (Prod Nat Nat) := [
  (81,32), (86,33), (105,34), (110,35), (138,88), (141,89), (178,90), (181,91),
  (330,92), (333,93), (370,94), (373,95), (401,36), (406,37), (425,38), (430,39),
  (537,48), (542,49), (545,50), (550,51), (706,72), (709,73), (762,74), (765,75),
  (770,76), (773,77), (826,78), (829,79), (985,52), (990,53), (993,54), (998,55),
  (1035,120), (1036,121), (1075,122), (1076,123), (1232,0), (1239,1), (1256,2), (1263,3),
  (1296,4), (1303,5), (1320,6), (1327,7), (1483,124), (1484,125), (1523,126), (1524,127),
  (1603,104), (1604,105), (1659,106), (1660,107), (1688,16), (1695,17), (1696,18), (1703,19),
  (1880,20), (1887,21), (1888,22), (1895,23), (1923,108), (1924,109), (1979,110), (1980,111),
  (2115,96), (2116,97), (2171,98), (2172,99), (2200,24), (2207,25), (2208,26), (2215,27),
  (2392,28), (2399,29), (2400,30), (2407,31), (2435,100), (2436,101), (2491,102), (2492,103),
  (2571,112), (2572,113), (2611,114), (2612,115), (2768,8), (2775,9), (2792,10), (2799,11),
  (2832,12), (2839,13), (2856,14), (2863,15), (3019,116), (3020,117), (3059,118), (3060,119),
  (3097,56), (3102,57), (3105,58), (3110,59), (3266,64), (3269,65), (3322,66), (3325,67),
  (3330,68), (3333,69), (3386,70), (3389,71), (3545,60), (3550,61), (3553,62), (3558,63),
  (3665,40), (3670,41), (3689,42), (3694,43), (3722,80), (3725,81), (3762,82), (3765,83),
  (3914,84), (3917,85), (3954,86), (3957,87), (3985,44), (3990,45), (4009,46), (4014,47)]

def agrees (w u : Nat) : Bool :=
  decide (forall i j : I, sign w i j = signRef (swap u i) (swap (u >>> 4) j))
where signRef (i j : I) : Int := X12 i j

def codes := table.map Prod.fst

set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem table_ok : table.all (fun p => agrees p.1 p.2) = true := by decide +kernel

theorem count : And (codes.length = 128) codes.Nodup := by decide +kernel

theorem exhaust : (List.range 4096).filter test = codes := by decide +kernel

end NearMiss.Levels.HallCensus.Orientations
