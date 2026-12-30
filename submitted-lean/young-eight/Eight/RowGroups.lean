import Eight.RowSets

/- Young 2612.10047, Sections 4.4 to 4.5 and 6.1 to 6.4. -/
namespace Young.Eight.Rows
open Finset
open scoped Classical

abbrev Table (X : Type) := X -> Vec X
abbrev Arrays (X : Type) := Bool -> Table X
abbrev Label (q L v : Nat) := Sum (Prod Bool (Prod (Fin q) (Fin L))) (Fin (2*v))

variable {X : Type} [DecidableEq X] {q L v n u d : Nat}

def mark (b : X) (f : Vec X) : Table X := fun j => if b = j then f else 0

def side (s : Bool) (f : Table X) : Arrays X := fun t => if s = t then f else 0

def joint (U : Finset X) (a x b y : X) : Table X :=
  let f := basis (insert a U) - basis (insert x U)
  mark b f - mark y f

variable [Fintype X]

def size (f : Table X) : Nat := univ.sum fun b => mass (f b)

structure Good (k N : Nat) (f : Arrays X) : Prop where
  bound : forall s, size (f s) <= N
  pure : forall s b, Pure k (f s b)
  total : forall s b, univ.sum (f s b) = 0
  points : forall s, ZeroDeg (univ.sum (f s))
  pairs : forall s, EvenPairs (univ.sum (f s))
  mixed : forall a b, deg (f false b) a = deg (f true a) b

structure Moves (k : Nat) (P : Nat -> Arrays X -> Prop) : Prop extends Budget P where
  edge : forall (U V : Finset X) a x b y, U.card + 1 = k -> V.card + 1 = k ->
    Fresh U [a,x] -> Fresh V [b,y] ->
    Both P 3 (fun s => if s then joint V b y a x else joint U a x b y)
  shift : forall s (U : Finset X) a x b y j l, U.card + 2 = k ->
    Fresh U [a,x,b,y] -> Ne j l ->
    Both P 13 (side s (mark j (rect U a x b y) - mark l (rect U a x b y)))
  twice : forall s (U : Finset X) a x b y j, U.card + 2 = k ->
    Fresh U [a,x,b,y] ->
    Both P 16 (side s (mark j (rect U a x b y + rect U a x b y)))
  triple : forall s (V : Finset X) a x b y c z j, V.card + 3 = k ->
    Fresh V [a,x,b,y,c,z] ->
    Both P 13 (side s (mark j (third V a x b y c z)))

noncomputable def atom (p : X -> Prop) : Counts X := fun t =>
  (if p = t then 1 else 0) - (if (fun i => Not (p i)) = t then 1 else 0)

def ordinary (i : Fin q) (s : Bool) (b : Fin L) (S : Finset (Fin L)) :
    Label q L v -> Prop
  | .inl (t,j,a) => if t = s then j = i -> Not (Membership.mem S a)
                     else j = i /\ a = b
  | .inr a => if s then 2*v-L <= a.val else a.val < L

def special (S : Finset (Fin (2*v))) : Label q L v -> Prop
  | .inl (t,_,_) => t = false
  | .inr a => Membership.mem S a

noncomputable def groups (f : Fin q -> Arrays (Fin L)) : Counts (Label q L v) :=
  univ.sum fun i => univ.sum fun s => univ.sum fun b => univ.sum fun S =>
    SMul.smul (f i s b S) (atom (ordinary i s b S))

noncomputable def extra (h : Vec (Fin (2*v))) : Counts (Label q L v) :=
  univ.sum fun S => SMul.smul (h S) (atom (special S))

def Fair (n r : Nat) (F : Counts X) : Prop :=
  Exists fun f : Fin r -> X -> Prop => Pattern n f /\ defect f = F /\
    forall x, 2*(univ.filter fun i => f i x).card = r

def Supply (n r bound : Nat) (f : Fin q -> Arrays (Fin L)) (v : Nat) : Prop :=
  Exists fun h : Vec (Fin (2*v)) => Pure v h /\ mass h <= bound /\
    Fair n r (groups f + extra h : Counts (Label q L v))

def Initial : Prop :=
  forall {x k n e u Q w : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k 10 n e u Q -> First Q (D k*e/2) u ->
    Squares u (D k*e) -> 2*w = n-u -> Odd w ->
    forall {A B' : Second.Mat (Fin w)}, ConferenceBlocks ((n-u-1 : Nat) : Real) A B' ->
    Exists fun d : Nat => Odd d /\ d <= (D k*e)^4 /\
      Exists fun f : Fin (Q-1) -> Arrays (Fin (D k*e)) =>
        (forall i, Good (u+1) (8*d*(D k*e)) (f i)) /\
        Supply n (8*n*d) (8*d*(D k*e)) f (D k*e-u)

def Stars : Prop :=
  forall {x k n e u Q w : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k 10 n e u Q -> First Q (D k*e/2) u ->
    2*w = n-u -> Odd w ->
    forall {A B' : Second.Mat (Fin w)}, ConferenceBlocks ((n-u-1 : Nat) : Real) A B' ->
    Exists fun b : Nat => b <= 2*B k*(D k*e)^2 /\
      Exists fun P : Nat -> Arrays (Fin (D k*e)) -> Prop =>
        Moves (u+1) P /\ forall (s : Nat) (f : Fin (Q-1) -> Arrays (Fin (D k*e))),
          (forall i, P s (f i)) -> Supply n (16*n*b*s) (16*b*s*(D k*e)) f (D k*e-u)

end Young.Eight.Rows
