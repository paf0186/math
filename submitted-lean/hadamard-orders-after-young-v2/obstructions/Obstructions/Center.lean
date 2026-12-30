import Obstructions.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
Farrell, 2612.09452v1, Section 7.2, centers for the length maps.
We choose an image Y on which the space of vanishing quadratics is
maximal. This also controls the affine maps on Y, since each coordinate
of an affine map is a quadratic with zero bilinear part.
-/

namespace Obstructions
namespace Center

noncomputable section

private abbrev Aff (d : Nat) := AffineMap Real (Vec d) (Vec d)
private abbrev Dual (d : Nat) := LinearMap (RingHom.id Real) (Vec d) Real
private abbrev Coeff (d : Nat) :=
  Prod Real (Prod (Dual d) (LinearMap (RingHom.id Real) (Vec d) (Dual d)))

variable {d : Nat} {X Y Z : Set (Vec d)} {h : Vec d -> Real}

private def eval (x : Vec d) : LinearMap (RingHom.id Real) (Coeff d) Real where
  toFun p := p.1 + p.2.1 x + p.2.2 x x
  map_add' p r := by simp; ring
  map_smul' a p := by simp; ring

private theorem represents (hh : Quadratic h) :
    exists p : Coeff d, forall x, h x = eval x p := by
  refine Exists.elim hh ?_
  intro c hc
  refine Exists.elim hc ?_
  intro L hL
  exact hL.elim fun B hB => Exists.intro (c, L, B) hB

private def pull (g : Aff d) (p : Coeff d) : Coeff d :=
  let u := g 0
  let B := p.2.2
  (eval u p, (p.2.1 + B u + B.flip u).comp g.linear,
    (B.comp g.linear).flip.comp g.linear)

private theorem eval_pull (g : Aff d) (p : Coeff d) (x : Vec d) :
    eval x (pull g p) = eval (g x) p := by
  have hg : g x = g.linear x + g 0 := congrFun g.decomp x
  rw [hg]
  simp [pull, eval, map_add]
  ring

private def vanishing (Y : Set (Vec d)) : Submodule Real (Coeff d) where
  carrier := {p | forall x, Membership.mem Y x -> eval x p = 0}
  zero_mem' := fun x _ => map_zero (eval x)
  add_mem' := by
    intro p r hp hr x hx
    rw [map_add, hp x hx, hr x hx, add_zero]
  smul_mem' := by
    intro a p hp x hx
    rw [map_smul, hp x hx, smul_zero]

/-- The common zero set of the quadratics vanishing on Y. -/
private def hull (Y : Set (Vec d)) : Set (Vec d) :=
  {x | forall p, Membership.mem (vanishing Y) p -> eval x p = 0}

private theorem mem_hull {x : Vec d} (hx : Membership.mem Y x) :
    Membership.mem (hull Y) x :=
  fun _ hp => hp x hx

private theorem map_hull {g : Aff d} (hg : Set.MapsTo g Y Z) :
    Set.MapsTo g (hull Y) (hull Z) := by
  intro x hx p hp
  rw [<- eval_pull]
  apply hx
  intro y hy
  rw [eval_pull]
  exact hp _ (hg hy)

private theorem affine_zero (A : Aff d) (hA : forall y, Membership.mem Y y -> A y = 0)
    {x : Vec d} (hx : Membership.mem (hull Y) x) : A x = 0 := by
  funext i
  let p : Coeff d := (A 0 i, (LinearMap.proj i).comp A.linear, 0)
  have he (y : Vec d) : eval y p = A y i := by
    have ha : A y = A.linear y + A 0 := congrFun A.decomp y
    rw [ha]
    simp [eval, p, add_comm]
  change A x i = 0
  rw [<- he]
  apply hx
  intro y hy
  rw [he, hA y hy]
  rfl

/-- Restrict an affine map after precomposition by g. -/
private def restrict (Y : Set (Vec d)) (g : Aff d) :
    LinearMap (RingHom.id Real) (Aff d) (Y -> Vec d) where
  toFun A y := A (g y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If the quadratics on g(Y) determine those on Y, the same holds
for affine maps. The two restriction maps then have equal ranges. -/
private theorem inverse_on (g : Aff d) (hd : hull Y <= hull (Set.image g Y)) :
    exists R : Aff d, forall y, Membership.mem Y y -> R (g y) = y := by
  let I := AffineMap.id Real (Vec d)
  have hk : (restrict Y g).ker <= (restrict Y I).ker := by
    intro A hA
    rw [LinearMap.mem_ker] at hA
    rw [LinearMap.mem_ker]
    funext y
    refine affine_zero A ?_ (hd (mem_hull y.property))
    exact Set.forall_mem_image.mpr fun x hx => congrFun hA (Subtype.mk x hx)
  have hr : (restrict Y g).range <= (restrict Y I).range := by
    intro f hf
    refine Exists.elim (LinearMap.mem_range.mp hf) ?_
    intro A hA
    exact LinearMap.mem_range.mpr (Exists.intro (A.comp g) hA)
  have he : (restrict Y g).range = (restrict Y I).range := by
    apply Submodule.eq_of_le_of_finrank_le hr
    have := Submodule.finrank_mono hk
    have h1 := (restrict Y g).finrank_range_add_finrank_ker
    have h2 := (restrict Y I).finrank_range_add_finrank_ker
    omega
  have hi : Membership.mem (restrict Y g).range (restrict Y I I) := by
    rw [he]
    exact LinearMap.mem_range_self _ _
  refine Exists.elim (LinearMap.mem_range.mp hi) ?_
  intro R hR
  exact Exists.intro R fun y hy => congrFun hR (Subtype.mk y hy)

/-- The inverse on Y maps g(Y) back to Y. On g(Y) it is a right
inverse, and that affine identity extends to the hull. -/
private theorem image_hull (g : Aff d) (hg : Set.MapsTo g Y Y)
    (hd : hull Y <= hull (Set.image g Y)) :
    Set.image g (hull Y) = hull Y := by
  refine Exists.elim (inverse_on g hd) ?_
  intro R hR
  have hr : Set.MapsTo R (Set.image g Y) Y := by
    intro z hz
    refine Exists.elim hz ?_
    intro y hy
    rw [<- hy.2, hR y hy.1]
    exact hy.1
  have hid : forall z, Membership.mem (Set.image g Y) z ->
      (g.comp R - AffineMap.id Real (Vec d)) z = 0 := by
    refine Set.forall_mem_image.mpr ?_
    intro y hy
    change g (R (g y)) - g y = 0
    rw [hR y hy, sub_self]
  apply Set.Subset.antisymm (map_hull hg).image_subset
  intro x hx
  refine Exists.intro (R x) (And.intro (map_hull hr (hd hx)) ?_)
  exact sub_eq_zero.mp (affine_zero _ hid (hd hx))

private theorem law_on_hull (hh : Quadratic h) (g : Aff d) (q c : Real)
    (law : forall x, Membership.mem Y x -> h (g x) = q * h x + c) :
    forall x, Membership.mem (hull Y) x -> h (g x) = q * h x + c := by
  refine Exists.elim (represents hh) ?_
  intro p hp
  let r : Coeff d := pull g p - (HSMul.hSMul q p + (c, 0, 0))
  have hr (x : Vec d) : eval x r = h (g x) - (q * h x + c) := by
    rw [hp, hp]
    unfold r
    rw [map_sub (eval x), eval_pull, map_add (eval x), map_smul (eval x), smul_eq_mul]
    simp [eval]
  have hz : Membership.mem (vanishing Y) r := by
    intro x hx
    rw [hr, law x hx, sub_self]
  intro x hx
  rw [<- sub_eq_zero, <- hr]
  exact hx r hz

private theorem fixed_infimum (hh : Quadratic h) (g : Aff d) (q c m : Real)
    (hq : 0 < q) (hg : Set.MapsTo g Y Y) (hd : hull Y <= hull (Set.image g Y))
    (law : forall x, Membership.mem Y x -> h (g x) = q * h x + c)
    (hm : IsGLB (Set.image h (hull Y)) m) : q * m + c = m := by
  have ht := (OrderIso.addRight c).isGLB_image'.mpr (hm.mul_left hq.le)
  rw [Set.image_image, Set.image_image] at ht
  have he : Set.image (fun x => q * h x + c) (hull Y) = Set.image h (hull Y) := by
    calc
      _ = Set.image (fun x => h (g x)) (hull Y) :=
        Set.image_congr fun x hx => (law_on_hull hh g q c law x hx).symm
      _ = _ := by rw [<- Set.image_image, image_hull g hg hd]
  change IsGLB (Set.image (fun x => q * h x + c) (hull Y)) (q * m + c) at ht
  rw [he] at ht
  exact ht.unique hm

/-- A vector map together with its action on the quadratic values. -/
private structure Loop (X : Set (Vec d)) (h : Vec d -> Real) where
  f : Aff d
  q : Real
  c : Real
  pos : 0 < q
  maps : Set.MapsTo f X X
  law : forall x, Membership.mem X x -> h (f x) = q * h x + c

private def Loop.comp (P Q : Loop X h) : Loop X h where
  f := P.f.comp Q.f
  q := P.q * Q.q
  c := P.q * Q.c + P.c
  pos := mul_pos P.pos Q.pos
  maps := P.maps.comp Q.maps
  law x hx := by
    rw [AffineMap.comp_apply, P.law _ (Q.maps hx), Q.law _ hx]
    ring

private def Loop.identity (X : Set (Vec d)) (h : Vec d -> Real) : Loop X h where
  f := AffineMap.id Real (Vec d)
  q := 1
  c := 0
  pos := one_pos
  maps := Set.mapsTo_id X
  law x _ := by simp

/-- Maximality makes every quadratic vanishing on G(Y) vanish on Y,
since G(Y) is itself the image of X under a compatible map. -/
private theorem maximal_image (X : Set (Vec d)) (h : Vec d -> Real) :
    exists P : Loop X h, forall G : Loop X h,
      Set.MapsTo G.f (Set.image P.f X) (Set.image P.f X) ->
      hull (Set.image P.f X) <= hull (Set.image G.f (Set.image P.f X)) := by
  have := isNoetherian_of_isNoetherianRing_of_finite Real (Coeff d)
  refine Exists.elim (exists_maximalFor_of_wellFoundedGT (fun _ : Loop X h => True)
    (fun P => vanishing (Set.image P.f X)) (Exists.intro (Loop.identity X h) trivial)) ?_
  intro P hP
  refine Exists.intro P ?_
  intro G hg
  rw [Set.image_image]
  have hi : vanishing (Set.image P.f X) <= vanishing (Set.image (G.comp P).f X) := by
    intro p hp
    change forall z, Membership.mem (Set.image (G.comp P).f X) z -> eval z p = 0
    refine Set.forall_mem_image.mpr ?_
    intro x hx
    exact hp _ (hg (Set.mem_image_of_mem P.f hx))
  have he := hP.2 (j := G.comp P) trivial hi
  exact fun _ hx p hp => hx p (he hp)

end
end Center

open Center in
/-- Farrell, 2612.09452v1, Section 7.2. All compatible positive-slope
length maps at a state fix the same lower bound on its values. -/
theorem common_center : CenterClaim := by
  intro d X h hX hh hb
  refine Exists.elim (maximal_image X h) ?_
  intro P hP
  let Y := Set.image P.f X
  have hY : Y <= X := P.maps.image_subset
  have hne : (hull Y).Nonempty := (hX.image P.f).mono fun _ hy => mem_hull hy
  have hbd : BddBelow (Set.image h (hull Y)) := by
    refine Exists.elim hb ?_
    intro a ha
    exact Exists.intro a (Set.forall_mem_image.mpr fun x _ => ha x)
  let m := sInf (Set.image h (hull Y))
  have hm : IsGLB (Set.image h (hull Y)) m := isGLB_csInf (hne.image h) hbd
  have fix (G : Loop X h) (hg : Set.MapsTo G.f Y Y) : G.q * m + G.c = m :=
    fixed_infimum hh G.f G.q G.c m G.pos hg (hP G hg) (fun x hx => G.law x (hY hx)) hm
  have fp := fix P (fun _ hx => Set.mem_image_of_mem P.f (hY hx))
  refine Exists.intro m (And.intro ?_ ?_)
  . intro x hx
    have hl := hm.1 (Set.mem_image_of_mem h (mem_hull (Set.mem_image_of_mem P.f hx)))
    rw [P.law x hx] at hl
    exact le_of_mul_le_mul_left (by linarith only [fp, hl]) P.pos
  . intro f q c hq hf law
    let Q := Loop.mk f q c hq hf law
    have fg := fix (P.comp Q) (fun _ hx => Set.mem_image_of_mem P.f (hf (hY hx)))
    change P.q * q * m + (P.q * c + P.c) = m at fg
    apply (mul_left_cancel_iff_of_pos P.pos).mp
    linarith only [fp, fg]

end Obstructions
