module

public import Levels.DistanceExamples
public import Levels.ThreeCut
import Mathlib.Tactic

/-! Individual witnesses from census/far.csv and the order eight boundary. -/
@[expose] public section
namespace NearMiss.Levels.Census
open Cutoff Finset _root_.Levels.DistanceExamples

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem signs {n : Nat} (rows : Array Nat) : IsSign (unpack (n := n) rows) := by
  intro i j
  simp only [unpack, Matrix.of_apply]
  split <;> simp

private def entry {n : Nat} (X : Mat n) (i j : Fin n) : Int := defect X i j

private theorem perfect_of_entries {n : Nat} (X : Mat n)
    (h : forall i, Exists fun j => And (Ne i j) (And (|entry X i j| = 4)
      (forall k, Ne k j -> entry X i k = 0))) : Perfect X := h

private theorem neighbor {n : Nat} {X H : Mat n} (i j : Fin n) (hx : IsSign X)
    (hp : Perfect (Cutoff.flip X i j)) (hh : IsHadamard H)
    (he : d X H = (n:Int) - 1) : atDistance X ((n:Int) - 1) := by
  apply distance_of_witness hh he.le
  intro Y hy
  have b := hp.far (flip_sign hx i j) hy
  have h := triangle (Cutoff.flip X i j) X Y
  rw [d_symm X (Cutoff.flip X i j), dist_flip hx] at h
  omega

def nineX : Mat 12 := unpack #[0x000, 0x03f, 0x1c7, 0x2d9, 0x36a, 0x3b4, 0x4ec, 0x571,
  0x59a, 0x607, 0x6f2, 0x75c]
def nineH : Mat 12 := unpack #[0x000, 0x03f, 0x1c7, 0x2d9, 0x36a, 0x3b4, 0x4ec, 0x571,
  0x59a, 0x656, 0x6a3, 0x70d]

private theorem nineHad : IsHadamard nineH := by
  refine And.intro (signs _) ?_
  ext i j
  rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  revert i j
  decide +kernel

theorem three_at_twelve :
    And (IsSign nineX) (And (E nineX = 216)
      (And (Partition nineX {9,10,11}) (And (Partition nineX.transpose {0,4,6})
        (And (forall i j, E nineX < E (Cutoff.flip nineX i j)) (atDistance nineX 9))))) := by
  have hx : IsSign nineX := signs _
  have he : E nineX = 216 := by decide +kernel
  have hs : forall i j, score nineX i j <= 6 := by decide +kernel
  have h (i j : Fin 12) : E nineX < E (Cutoff.flip nineX i j) := by
    rw [mark_flip _ hx]
    have := hs i j
    omega
  refine And.intro hx (And.intro he (And.intro ?_ (And.intro ?_ (And.intro h ?_))))
  . constructor <;> decide +kernel
  . constructor <;> decide +kernel
  apply distance_of_witness nineHad (by decide +kernel)
  intro K hk
  have hn : Not (Exists fun i => Exists fun j => repairable (Cutoff.flip nineX i j)) := by
    intro hex
    let i := hex.choose
    let j := hex.choose_spec.choose
    have hr : repairable (Cutoff.flip nineX i j) := hex.choose_spec.choose_spec
    have := h i j
    unfold repairable at hr
    omega
  have b := no_repair hx (by decide) (by decide) (by omega) (by omega) hn hk
  rw [he] at b
  exact b

def elevenX : Mat 12 := unpack #[0x000, 0x03f, 0x1c7, 0x2d9, 0x36a, 0x4ec, 0x1b0, 0x473,
  0x55c, 0x58b, 0x696, 0x325]
def elevenH : Mat 12 := unpack #[0x000, 0x03f, 0x1d6, 0x2d9, 0x36a, 0x4ec, 0x9b8, 0x571,
  0x71c, 0x58b, 0x6b2, 0x3a5]

private theorem elevenHad : IsHadamard elevenH := by
  refine And.intro (signs _) ?_
  ext i j
  rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  revert i j
  decide +kernel

theorem eleven : And (IsSign elevenX) (And (E elevenX = 248) (atDistance elevenX 11)) := by
  have hx : IsSign elevenX := signs _
  refine And.intro hx (And.intro (by decide +kernel) ?_)
  exact neighbor 11 10 hx (perfect_of_entries _ (by decide +kernel)) elevenHad (by decide +kernel)

def fifteenAX : Mat 16 := unpack #[0x0000, 0x00ff, 0x0f0f, 0x1771, 0x2bb2, 0x359c, 0x3ac5, 0x4de4,
  0x396a, 0x5356, 0x56aa, 0x5999, 0x632d, 0x65c3, 0x6e58, 0x3c37]
def fifteenAH : Mat 16 := unpack #[0x0000, 0x00ff, 0x0f4e, 0x1771, 0x2bb2, 0x359c, 0x3ac9, 0x59e4,
  0xb16a, 0x7256, 0x56aa, 0x591b, 0x632d, 0x65c3, 0x6c78, 0x3c27]

private theorem fifteenAHad : IsHadamard fifteenAH := by
  refine And.intro (signs _) ?_
  ext i j
  rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  revert i j
  decide +kernel

theorem fifteenA : And (IsSign fifteenAX) (And (E fifteenAX = 344) (atDistance fifteenAX 15)) := by
  have hx : IsSign fifteenAX := signs _
  refine And.intro hx (And.intro (by decide +kernel) ?_)
  exact neighbor 15 14 hx (perfect_of_entries _ (by decide +kernel)) fifteenAHad (by decide +kernel)

def fifteenBX : Mat 16 := unpack #[0x0000, 0x00ff, 0x0f0f, 0x1771, 0x2bb2, 0x359c, 0x3ac5, 0x4de4,
  0x396a, 0x5356, 0x56aa, 0x5999, 0x632d, 0x65c3, 0x6e58, 0x6c37]
def fifteenBH : Mat 16 := unpack #[0x0000, 0x00ff, 0x0f0f, 0x1771, 0x2bb2, 0x359c, 0x3ac5, 0x8de4,
  0x3c6a, 0x5956, 0x56a6, 0x59a9, 0x636c, 0x65c3, 0x4ed8, 0x6c35]

private theorem fifteenBHad : IsHadamard fifteenBH := by
  refine And.intro (signs _) ?_
  ext i j
  rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  revert i j
  decide +kernel

theorem fifteenB : And (IsSign fifteenBX) (And (E fifteenBX = 344) (atDistance fifteenBX 15)) := by
  have hx : IsSign fifteenBX := signs _
  refine And.intro hx (And.intro (by decide +kernel) ?_)
  exact neighbor 15 12 hx (perfect_of_entries _ (by decide +kernel)) fifteenBHad (by decide +kernel)

def twoX : Mat 8 := unpack #[0x00, 0x0f, 0x33, 0x3c, 0x55, 0x5a, 0x16, 0x26]
def twoH : Mat 8 := unpack #[0x00, 0x0f, 0x33, 0x3c, 0x55, 0x5a, 0x96, 0x66]

private theorem twoHad : IsHadamard twoH := by
  refine And.intro (signs _) ?_
  ext i j
  rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  revert i j
  decide +kernel

theorem two : And (IsSign twoX) (And (E twoX = 128) (atDistance twoX 2)) := by
  have hx : IsSign twoX := signs _
  refine And.intro hx (And.intro (by decide +kernel) ?_)
  have hd : d twoX twoH = 2 := by decide +kernel
  exact And.intro (Exists.intro _ (And.intro twoHad hd))
    ((nearest_of_half twoHad (by omega)).trans hd)

def eightX : Mat 8 := unpack #[0x00, 0x0f, 0x33, 0x55, 0x18, 0x2d, 0x36, 0x6a]
def eightH : Mat 8 := unpack #[0x24, 0x0f, 0x33, 0x55, 0x18, 0xbd, 0x96, 0x7e]

private theorem eightHad : IsHadamard eightH := by
  refine And.intro (signs _) ?_
  ext i j
  rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  revert i j
  decide +kernel

theorem eight : And (IsSign eightX) (And (E eightX = 128) (atDistance eightX 8)) := by
  have hx : IsSign eightX := signs _
  refine And.intro hx (And.intro (by decide +kernel) ?_)
  have hp : Perfect eightX := perfect_of_entries _ (by decide +kernel)
  exact distance_of_witness eightHad (by decide +kernel) (fun _ hk => hp.far hx hk)

end NearMiss.Levels.Census
