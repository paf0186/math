module

public import TwoPair.Repair

/-!
# Quadratic interpolation and redundant flips

On an affine space passing modulo sixteen the next residual is recovered
from its value at the base point and at single and double basis changes.
The list of directions may have repetitions and need not be independent.
-/

@[expose] public section

namespace TwoPair.Bin

variable {G : Type} [AddCommGroup G]

def ConstantOn (a s w : G → Bit) : Prop :=
  ∀ x y, a x=a y → s x=s y → w x=w y

variable [Fintype G]

theorem silent_cost {a s w : G → Bit} (hw : ConstantOn a s w) (c p u : G → Bit) (d : G) :
    cost (weights c a s p d) d (u+w) = cost (weights c a s p d) d u := by
  apply Fintype.sum_congr
  intro x
  by_cases h : a x = a (x+d) ∧ s x = s (x+d)
  · have he : toggle w d x = 0 := by rw [toggle, hw _ _ h.1 h.2, twice]
    rw [toggle_add, he, add_zero]
  simp [weights,active,h]

namespace Family
variable (F : Family G)

/-- A common sign change on any entire colour class has no effect on the
integer equations. To preserve normalization the origin must stay fixed. -/
theorem silent {u w : Move G} (hu : Valid u) (hw : Valid w)
    (hl : ConstantOn F.a F.s w.1) (hr : ConstantOn F.b F.t w.2) (d : G) :
    F.value d (u+w) = F.value d u := by
  rw [F.change (hu.add hw), F.change hu, cuts, cuts]
  simp only [left,right, Prod.fst_add,Prod.snd_add,silent_cost hl,silent_cost hr]

def Kernel (d : G) (v : Move G) : Prop := Valid v ∧ (F.cuts d v : Bit) = 0
def bit32 (d : G) (u : Move G) := ((F.value d u / 16 : ℤ) : Bit)
def lin32 (d : G) (v : Move G) := ((-(F.cuts d v) / 2 : ℤ) : Bit)
def bil (d : G) (u v : Move G) := (F.overlap d u v : Bit)

variable {F : Family G} {u v : Move G} {d : G}

theorem Kernel.even (hv : F.Kernel d v) : 2 ∣ F.cuts d v := by
  have h := hv.2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

theorem Kernel.move (hv : F.Kernel d v) (hu : Valid u) :
    F.value d (u+v) = F.value d u - 8 * F.cuts d v + 16 * F.overlap d u v := by
  rw [F.polar hu hv.1, F.change hv.1]
  ring

theorem Kernel.preserves (hv : F.Kernel d v) (hu : Valid u)
    (h : 16 ∣ F.value d u) : 16 ∣ F.value d (u+v) := by
  rw [hv.move hu]
  have := hv.even
  omega

theorem Kernel.step (hv : F.Kernel d v) (hu : Valid u) (h : 16 ∣ F.value d u) :
    F.bit32 d (u+v) = F.bit32 d u + F.lin32 d v + F.bil d u v := by
  rw [bit32,bit32,lin32,bil,hv.move hu, ← Int.cast_add, ← Int.cast_add]
  have := hv.even
  congr 1
  omega

variable (F d)

theorem bil_sum (L : List (Move G)) (v : Move G) :
    F.bil d L.sum v = (L.map (fun w => F.bil d w v)).sum := by
  induction L with
  | nil => simp [bil,overlap,cross,toggle,ival]
  | cons w L ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons,← ih]
    exact F.overlap_linear d w L.sum v

theorem bil_eq (v w : Move G) : F.bil d v w = F.bil d w v := by
  rw [bil,bil,F.overlap_swap]

def interactions : List (Move G) → Bit
  | [] => 0
  | v :: L => (L.map (fun w => F.bil d w v)).sum + interactions L

variable {F d}

theorem sum_valid {L : List (Move G)} (hL : ∀ v ∈ L, F.Kernel d v) : Valid L.sum := by
  induction L with
  | nil => exact valid_zero
  | cons v L ih =>
    rw [List.sum_cons]
    exact (hL v (by simp)).1.add (ih (by simp_all))

theorem sum_pass {L : List (Move G)} (hu : Valid u) (h : 16 ∣ F.value d u)
    (hL : ∀ v ∈ L, F.Kernel d v) : 16 ∣ F.value d (u+L.sum) := by
  induction L with
  | nil => simpa
  | cons v L ih =>
    have hl : ∀ w ∈ L, F.Kernel d w := fun w hw => hL w (by simp [hw])
    rw [List.sum_cons,add_comm v,← add_assoc]
    exact (hL v (by simp)).preserves (hu.add (sum_valid hl)) (ih hl)

/-- Quadratic interpolation on any translate of the linear kernel. -/
theorem interpolate {L : List (Move G)} (hu : Valid u) (h : 16 ∣ F.value d u)
    (hL : ∀ v ∈ L, F.Kernel d v) :
    F.bit32 d (u+L.sum) = F.bit32 d u +
      (L.map (fun v => F.bit32 d (u+v) + F.bit32 d u)).sum + F.interactions d L := by
  induction L with
  | nil => simp [interactions]
  | cons v L ih =>
    have hv := hL v (by simp)
    have hl : ∀ w ∈ L, F.Kernel d w := fun w hw => hL w (by simp [hw])
    have hb : F.bil d (u+L.sum) v = F.bil d u v + F.bil d L.sum v :=
      F.overlap_linear d u L.sum v
    have hs : F.bit32 d (u+v) + F.bit32 d u = F.lin32 d v + F.bil d u v := by
      rw [hv.step hu h, add_assoc (F.bit32 d u) (F.lin32 d v) (F.bil d u v), add_comm (F.bit32 d u) (_ + _), add_assoc (_ + _) (F.bit32 d u), twice,add_zero]
    rw [List.sum_cons, add_comm v, ← add_assoc, hv.step (hu.add (sum_valid hl)) (sum_pass hu h hl),
      hb, F.bil_sum, ih hl, List.map_cons,List.sum_cons,hs,interactions]
    abel

/-- Each mixed coefficient may be read from the four values on a binary square. -/
theorem read_bil {w : Move G} (hu : Valid u) (h : 16 ∣ F.value d u)
    (hv : F.Kernel d v) (hw : F.Kernel d w) :
    F.bil d w v =
      (F.bit32 d (u+(v+w)) + F.bit32 d u) + (F.bit32 d (u+v) + F.bit32 d (u+w)) := by
  have hl : ∀ x ∈ [v,w], F.Kernel d x := by simp [hv,hw]
  have hg := interpolate hu h hl
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,interactions] at hg
  rw [hg]
  generalize F.bit32 d u = a
  generalize F.bit32 d (u+v) = b
  generalize F.bit32 d (u+w) = c
  generalize F.bil d w v = e
  revert a b c e
  decide

end Family
end TwoPair.Bin
