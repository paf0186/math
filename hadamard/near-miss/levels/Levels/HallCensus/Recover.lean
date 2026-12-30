module

public import Levels.HallCensus.Parity
import Mathlib.Tactic

/-! On a marked Hadamard matrix the product cut identifies the corner.
The outside columns are recovered by their small-row sums and the pivot. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked
open Finset _root_.Levels _root_.Levels.Hall

abbrev A := _root_.Levels.Hall.Small
abbrev L := Large 4
abbrev J := Index 4
abbrev Lab := Equiv J I
abbrev pivot0 : J := Sum.inl 0
def pm (a : Bool) : Int := if a then -1 else 1

structure Copy (X Y : M) where
  f : L -> A
  g : L -> A
  D : LargeSquare 4
  fs : FieldSums f g D
  e : Lab
  d : Lab
  s : Bool
  pos : forall i j, X (e i) (d j) = pm s * positive f g D i j
  r : Lab
  c : Lab
  a : J -> Bool
  b : J -> Bool
  eq : forall i j, Y (r i) (c j) = pm (a i) * pm (b j) * repairedBlock f g D i j

variable {X Y Z : M}

def smalls (r : Lab) : Finset I := univ.image (fun i : A => r (.inl i))

theorem left (r : Lab) (i : J) : Iff (Membership.mem (smalls r) (r i)) (i.isLeft = true) := by
  cases i <;> simp [smalls,r.injective.eq_iff]

theorem card (r : Lab) : (smalls r).card = 4 := by
  rw [smalls,card_image_of_injective _ (by intro i j h; simpa using r.injective h)]
  simp [A,_root_.Levels.Hall.Small]

private theorem pm_sq (a : Bool) : pm a * pm a = 1 := by cases a <;> decide

theorem Copy.cut (z : Copy X Y) :
    part Y (smalls z.r) (z.c pivot0) = smalls z.c := by
  let E := repairedBlock z.f z.g z.D
  let u := univ.prod (fun i : A => pm (z.a (.inl i)))
  have hu : u * u = 1 := by simp [u,<- prod_mul_distrib,pm_sq]
  have h (j : J) :
      (smalls z.r).prod (fun i => Y i (z.c j)) = u * (if j.isLeft then 1 else -1) := by
    rw [smalls,prod_image (by intro i hi k hk e; simpa using z.r.injective e)]
    simp only [z.eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    have four : pm (z.b j)^4 = 1 := by cases z.b j <;> decide
    rw [four,mul_one]
    change u * univ.prod (fun i : A => E (.inl i) j) = _
    congr 1
    cases j with
    | inl j =>
      exact (by decide +kernel : forall k : A, univ.prod (fun i : A => repairCorner i k) = 1) j
    | inr j =>
      exact (by decide +kernel : forall k : A,
        univ.prod (fun i : A => _root_.Levels.Hall.P i k) = -1) (z.g j)
  ext k
  have e := z.c.surjective k
  cases e with | intro j hj =>
    subst k
    rw [left,part,mem_filter, h j,h pivot0]
    have nz : Ne u 0 := by intro hz; rw [hz] at hu; simp at hu
    cases j <;> simp [pivot0] <;> omega

def score (Y : M) (R : Finset I) (k i j : I) : Int :=
  Y i k * Y i j * R.sum (fun l => Y l k * Y l j)

theorem Copy.outside (z : Copy X Y) (i : J) (j : L) :
    score Y (smalls z.r) (z.c pivot0) (z.r i) (z.c (.inr j)) =
      (if i.isLeft then 2 else -2) * positive z.f z.g z.D i (.inr j) := by
  let e := pm (z.b pivot0) * pm (z.b (.inr j))
  have he : e * e = 1 := by unfold e; rw [mul_mul_mul_comm,pm_sq,pm_sq,one_mul]
  have aux (t : J) :
      Y (z.r t) (z.c pivot0) * Y (z.r t) (z.c (.inr j)) =
        e * ((if t.isLeft then -1 else 1) * positive z.f z.g z.D t (.inr j)) := by
    rw [z.eq,z.eq,mul_mul_mul_comm,mul_mul_mul_comm (pm (z.a t)),pm_sq,one_mul]
    have corner : repairedBlock z.f z.g z.D t pivot0 = if t.isLeft then -1 else 1 := by
      cases t with
      | inl t => exact (by decide : forall k : A, repairCorner k 0 = -1) t
      | inr t => exact (by decide : forall k : A, repairWing k 0 = 1) (z.f t)
    rw [corner]
    cases t <;> rfl
  have hs : (smalls z.r).sum (fun l => Y l (z.c pivot0) * Y l (z.c (.inr j))) = e * (-2) := by
    rw [smalls,sum_image (by intro i hi k hk a; simpa using z.r.injective a)]
    simp only [aux,<- mul_sum]
    change e * univ.sum (fun i : A => (-1) * _root_.Levels.Hall.P i (z.g j)) = _
    rw [<- mul_sum,show univ.sum (fun i : A => _root_.Levels.Hall.P i (z.g j)) = 2 from
      (by decide : forall k : A, univ.sum (fun i : A => _root_.Levels.Hall.P i k) = 2) _]
    ring
  rw [score,aux,hs,mul_mul_mul_comm,he]
  split <;> ring

end NearMiss.Levels.HallCensus.Marked
