import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.Group.Submonoid.Basic

/-! Farrell, 2612.09452v1, Section 7.2. -/

namespace Obstructions

def Sparse (D : Set Real) : Prop :=
  forall e : Real, 0 < e -> exists C : Real, 1 <= C /\
    forall X : Real, 1 <= X -> exists F : Finset Real,
      (F.card : Real) <= C * X ^ e /\ forall x, Membership.mem D x -> x <= X -> Membership.mem F x

abbrev Vec (d : Nat) := Fin d -> Real

def Quadratic {d : Nat} (h : Vec d -> Real) : Prop :=
  exists (c : Real) (L : LinearMap (RingHom.id Real) (Vec d) Real)
    (B : LinearMap (RingHom.id Real) (Vec d) (LinearMap (RingHom.id Real) (Vec d) Real)),
    forall x, h x = c + L x + B x x

def CenterClaim : Prop :=
  forall {d : Nat} (X : Set (Vec d)) (h : Vec d -> Real),
    X.Nonempty -> Quadratic h -> (exists a, forall x, a <= h x) ->
    exists m : Real, (forall x, Membership.mem X x -> m <= h x) /\
      forall (f : AffineMap Real (Vec d) (Vec d)) (q c : Real),
        0 < q -> Set.MapsTo f X X -> (forall x, Membership.mem X x -> h (f x) = q * h x + c) ->
        q * m + c = m

def ProductsClaim : Prop :=
  forall D : Set Real, (forall x, Membership.mem D x -> 1 <= x) -> Sparse D ->
    Sparse (Submonoid.closure D : Set Real)

end Obstructions
