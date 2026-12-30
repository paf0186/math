module

public import Levels.HallCensus.Search
import Mathlib.Tactic

/-! The seven order twenty witnesses in the separate Hall census. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus
open Cutoff _root_.Levels _root_.Levels.DistanceExamples

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

def reps (i : Fin 7) : M := unpack ((#[
  #[0x000f1, 0x00f02, 0x0f004, 0xf0008, 0x33311, 0x3cc21, 0xc3c41, 0xcc381, 0x55162, 0xaa262,
    0x99492, 0x66892, 0x616a4, 0x929a4, 0xa4554, 0x58a54, 0x166c8, 0x299c8, 0x4a538, 0x85a38],
  #[0x000f1, 0x00f02, 0x0f004, 0xf0008, 0x33311, 0x3cc21, 0xc3c41, 0xcc381, 0x96162, 0x69262,
    0x99492, 0x66892, 0x519a4, 0xa26a4, 0x54654, 0xa8954, 0x1aac8, 0x255c8, 0x4a538, 0x85a38],
  #[0x000f1, 0x00f02, 0x0f004, 0xf0008, 0x33311, 0x3cc21, 0xc5541, 0xcaa81, 0x661a2, 0xa9262,
    0x59492, 0x96852, 0x919a4, 0x52664, 0xa4694, 0x68954, 0x1c3c8, 0x23cc8, 0x45a38, 0x8a538],
  #[0x000f1, 0x00f02, 0x0f004, 0xf0008, 0x33311, 0x3cc21, 0xc5941, 0xca681, 0x6a162, 0xa52a2,
    0x99452, 0x56892, 0x515a4, 0x92a64, 0x64654, 0xa8994, 0x1c3c8, 0x23cc8, 0x49a38, 0x86538],
  #[0x000f1, 0x00f02, 0x0f004, 0xf0008, 0x33311, 0x3cc21, 0xc5a41, 0xca581, 0x551a2, 0x9a262,
    0x66452, 0xa9892, 0xa1564, 0x62aa4, 0x94694, 0x58954, 0x13cc8, 0x2c3c8, 0x49638, 0x86938],
  #[0x000f1, 0x00f02, 0x0f004, 0xf0008, 0x33311, 0x56c21, 0xac941, 0xc9681, 0xc5132, 0x662c2,
    0x9a452, 0x398a2, 0x61c54, 0xa25a4, 0x94a94, 0x58364, 0x155c8, 0x2c638, 0x4a998, 0x83a68],
  #[0x000f1, 0x00f02, 0x0f004, 0xf0008, 0x33311, 0x59c21, 0xc6941, 0xac681, 0x691c2, 0x562a2,
    0x9a452, 0xa5832, 0x91ac4, 0x62c94, 0x34564, 0xc8334, 0x1c998, 0x2aa68, 0x45658, 0x835a8]] : Array (Array Nat))[i.val]?.getD #[])

private theorem sign_reps (k : Fin 7) : IsSign (reps k) := by
  intro i j
  simp only [reps,unpack,Matrix.of_apply]
  split <;> simp

private def val (k : Fin 7) (i j : I) : Int := reps k i j

private theorem check_aligned (k : Fin 7)
    (hr : forall i j, rowDot (reps k) i j =
      (if i = j then (20:Int) else 0) + (if Iff (i.val < 4) (j.val < 4) then 0 else 2))
    (hc : forall i j, rowDot (reps k).transpose i j =
      (if i = j then (20:Int) else 0) + (if Iff (i.val < 4) (j.val < 4) then 0 else 2))
    (hs : forall i j : I, Or (i.val < 4) (j.val < 4) ->
      Iff (val k i j = -1) (field i = field j))
    (hb : forall i j : I, 4 <= i.val -> 4 <= j.val -> field i = field j ->
      Iff (val k i j = -1) (i = j)) : Aligned (reps k) := by
  refine Aligned.mk (PositiveHallDefect.mk (sign_reps k) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ?_ ?_) hs hb
  . intro i j
    simp [defect_eq,hr,cut]
  intro i j
  simp [defect_eq,hc,cut]

theorem aligned (k : Fin 7) : Aligned (reps k) := by
  apply check_aligned
  all_goals fin_cases k <;> decide +kernel

/-- If the flag is true, try to map the second matrix to the first. -/
def sample (i j : Fin 7) : Prod Bool (List I) :=
  match i.val, j.val with
  | 0, 1 => (false, [8, 15])
  | 0, 2 => (false, [8, 19])
  | 0, 3 => (true, [15, 9, 11, 6, 5])
  | 0, 4 => (true, [6, 8, 14, 4, 15])
  | 0, 5 => (true, [9, 10, 12, 16])
  | 0, 6 => (false, [9, 18, 4, 19, 15])
  | 1, 2 => (true, [7, 8, 5, 12])
  | 1, 3 => (true, [18, 11])
  | 1, 4 => (true, [18, 10])
  | 1, 5 => (true, [5, 13])
  | 1, 6 => (true, [10, 12])
  | 2, 3 => (true, [14, 6])
  | 2, 4 => (true, [9, 6])
  | 2, 5 => (true, [10, 18])
  | 2, 6 => (true, [5, 8])
  | 3, 4 => (true, [13, 6, 14, 7, 11, 5, 18])
  | 3, 5 => (true, [15, 18, 19, 13])
  | 3, 6 => (true, [12, 11, 19])
  | 4, 5 => (true, [4, 19, 8])
  | 4, 6 => (true, [8, 6, 15, 12, 7, 9])
  | 5, 6 => (true, [14, 19, 10, 7, 5])
  | _, _ => (false, [])

def embeds (i j : Fin 7) :=
  if (sample i j).1 then search (reps j) (reps i) (sample i j).2 []
  else search (reps i) (reps j) (sample i j).2 []

theorem exclusions : forall i j : Fin 7, i < j -> embeds i j = false := by decide +kernel

theorem separate (i j : Fin 7) (lt : i < j) :
    And (Not (Equivalent (reps i) (reps j))) (Not (Equivalent (reps j) (reps i))) := by
  have e := exclusions i j lt
  unfold embeds at e
  split at e
  . exact (distinct (aligned j) (aligned i) e).symm
  exact distinct (aligned i) (aligned j) e

theorem seven_classes :
    And (forall k : Fin 7, And (PositiveHallDefect (reps k) (cut 20) (cut 20))
      (atDistance (reps k) 22))
      (forall i j : Fin 7, Ne i j -> Not (Equivalent (reps i) (reps j))) := by
  constructor
  . intro k
    have h := (aligned k).cutDefect
    exact And.intro h (Twenty.all_twenty h)
  intro i j h
  rcases lt_or_gt_of_ne h with l|l
  . exact (separate i j l).1
  exact (separate j i l).2

end NearMiss.Levels.HallCensus
