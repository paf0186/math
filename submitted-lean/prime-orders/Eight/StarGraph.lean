import Eight.RowGroups

/- Young 2612.10047, Sections 6.2 and 6.3. -/
namespace Young.Eight.Rows
open Finset

structure StarGraph (L k : Nat) (I : Type) where
  N : I -> Finset I
  off : I -> Fin L
  card : forall i, (N i).card = k
  symm : forall i j, Membership.mem (N i) j <-> Membership.mem (N j) i
  inj : forall i, Set.InjOn off (N i)
  near : forall i a b, Membership.mem (N i) a -> Membership.mem (N i) b ->
    (off a).val <= (off b).val + k \/ (off b).val + L <= (off a).val + k
  a : I
  b : I
  c : I
  p : I
  q : I
  ab : Ne a b
  ac : Ne a c
  bc : Ne b c
  common : forall i, (Membership.mem (N i) a /\ Membership.mem (N i) b) <-> i = p \/ i = q
  middle : Membership.mem (N p) c
  miss : Not (Membership.mem (N q) c)
  same : (N p).image off = (N q).image off
  diff : Ne (off p) (off q)
  start : (off p).val < k
  second : (off q).val < k
  low : forall j, Membership.mem (N p) j -> (off j).val < k

namespace StarGraph
variable {L k : Nat} {I : Type} (G : StarGraph L k I)

def orig (i : I) (z : Fin L) : Fin L := G.off i + z

def Good (f : I -> Fin L -> Fin L) : Prop :=
  (forall i, Function.Bijective (f i)) /\
  (forall i z, Set.InjOn (fun j => f j z) (G.N i))

variable [Fintype I]

def counts (f : Bool -> I -> Fin L -> Fin L) : Arrays (Fin L) := fun s =>
  univ.sum fun i => univ.sum fun z =>
    mark (f (!s) i z) (basis ((G.N i).image fun j => f s j z))

def Copy (d : Arrays (Fin L)) : Prop :=
  Exists fun e : Bool -> Equiv.Perm (Fin L) =>
  Exists fun f : Bool -> I -> Fin L -> Fin L =>
    (forall s, G.Good (f s)) /\
    d = G.counts (fun s i z => e s (G.orig i z)) - G.counts f

end StarGraph

def StarPacket : Prop :=
  forall {x k n e u Q w : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k 10 n e u Q -> First Q (D k*e/2) u ->
    2*w = n-u -> Odd w ->
    forall {A B' : Second.Mat (Fin w)}, ConferenceBlocks ((n-u-1 : Nat) : Real) A B' ->
    Exists fun b : Nat => b <= 2*B k*(D k*e)^2 /\
      Exists fun I : Type => Exists fun _ : Fintype I =>
        Exists fun G : StarGraph (D k*e) (u+1) I =>
          forall f : Fin (Q-1) -> Arrays (Fin (D k*e)),
            (forall i, G.Copy (f i)) -> Supply n (16*n*b) (16*b*(D k*e)) f (D k*e-u)

end Young.Eight.Rows
