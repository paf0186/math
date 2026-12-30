import Eight.SecondEntries

/- Young 2612.10047, Section 4.3. Keep each of the four coordinates
visible for the channel shifts in Section 4.4. -/
noncomputable section
namespace Young.Eight.Second
open Matrix OddPart

variable {I J K R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
  {A A' : Mat I} {B B' : Mat J} {C : Mat K} {D : Mat R} {a b c d : Real}

structure Factor (A : Mat I) (a : Real) : Prop where
  entries : Entries A
  tr : A^T = A
  square : A*A = a .* (1 : Mat I)

def left (J : Type) [DecidableEq J] (A : Mat I) := A *K (1 : Mat J)
def right (I : Type) [DecidableEq I] (B : Mat J) := (1 : Mat I) *K B

theorem Factor.leftLift (J : Type) [Fintype J] [DecidableEq J] (h : Factor A a) :
    Factor (left J A) a := by
  refine Factor.mk (fun i j => (h.entries i.1 j.1).mul (identityEntries i.2 j.2)) ?_ ?_
  . simp only [left, <- kroneckerMap_transpose, h.tr, transpose_one]
  . unfold left
    rw [<- mul_kronecker_mul, h.square, one_mul, smul_kronecker, one_kronecker_one]

theorem Factor.rightLift (I : Type) [Fintype I] [DecidableEq I] (h : Factor B b) :
    Factor (right I B) b := by
  refine Factor.mk (fun i j => (identityEntries i.1 j.1).mul (h.entries i.2 j.2)) ?_ ?_
  . simp only [right, <- kroneckerMap_transpose, h.tr, transpose_one]
  . unfold right
    rw [<- mul_kronecker_mul, h.square, one_mul, kronecker_smul, one_kronecker_one]

omit [DecidableEq I] in
theorem leftCommute (J : Type) [Fintype J] [DecidableEq J] (h : A*A' = A'*A) :
    left J A * left J A' = left J A' * left J A := by
  unfold left
  rw [<- mul_kronecker_mul, <- mul_kronecker_mul, h]

omit [DecidableEq J] in
theorem rightCommute (I : Type) [Fintype I] [DecidableEq I] (h : B*B' = B'*B) :
    right I B * right I B' = right I B' * right I B := by
  unfold right
  rw [<- mul_kronecker_mul, <- mul_kronecker_mul, h]

theorem commute (A : Mat I) (B : Mat J) :
    left J A * right I B = right I B * left J A := by
  unfold left right
  rw [<- mul_kronecker_mul, <- mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

def channelX (J R : Type) [DecidableEq J] [DecidableEq R] (A : Mat I) (C : Mat K) :=
  realPart (left (Prod K R) (left J A)) (right (Prod I J) (left R C))

def channelY (I K : Type) [DecidableEq I] [DecidableEq K] (B : Mat J) (D : Mat R) :=
  imagPart (left (Prod K R) (right I B)) (right (Prod I J) (right K D))

structure Channels (X Y : Mat I) (k : Real) : Prop extends Joint X Y k where
  x : Entries X
  y : Entries Y

theorem channels (ha : Factor A a) (hb : Factor B b) (hc : Factor C c) (hd : Factor D d) :
    Channels (channelX J R A C) (channelY I K B D) (a+b+c+d) := by
  have f := (ha.leftLift J).leftLift (Prod K R)
  have g := (hb.rightLift I).leftLift (Prod K R)
  have h := (hc.leftLift R).rightLift (Prod I J)
  have i := (hd.rightLift K).rightLift (Prod I J)
  have signs := parts f.entries g.entries h.entries i.entries
  refine Channels.mk (four f.tr g.tr h.tr i.tr (leftCommute _ (commute A B))
    (commute _ _) (commute _ _) (commute _ _) (commute _ _)
    (rightCommute _ (commute C D)) ?_) signs.1 signs.2
  rw [f.square, g.square, h.square, i.square, add_smul, add_smul, add_smul]

end Young.Eight.Second

namespace Young.Eight
open Matrix OddPart Second

/-- The four odd orders and their matrices after applying Lemma 4.1.
A zero square may use the one by one zero matrix. -/
structure Squares (u L : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  r : Nat
  s : Nat
  t : Nat
  v : Nat
  A : Mat (Fin a)
  B : Mat (Fin b)
  C : Mat (Fin c)
  D : Mat (Fin d)
  total : r^2+s^2+t^2+v^2 = u+1
  fa : Factor A ((r^2 : Nat) : Real)
  fb : Factor B ((s^2 : Nat) : Real)
  fc : Factor C ((t^2 : Nat) : Real)
  fd : Factor D ((v^2 : Nat) : Real)
  odd : Odd (a*b*c*d)
  fits : 2*max (max a b) (max c d) <= L/2-u

variable {u L x k start n e Q w : Nat}

def Squares.X (z : Squares u L) := channelX (Fin z.b) (Fin z.d) z.A z.C
def Squares.Y (z : Squares u L) := channelY (Fin z.a) (Fin z.c) z.B z.D

theorem Squares.channels (z : Squares u L) : Channels z.X z.Y ((u+1 : Nat) : Real) := by
  rw [<- z.total, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  exact Second.channels z.fa z.fb z.fc z.fd

abbrev Squares.Grid (z : Squares u L) :=
  Prod (Prod (Fin z.a) (Fin z.b)) (Prod (Fin z.c) (Fin z.d))

abbrev Squares.Side (z : Squares u L) (w : Nat) :=
  Prod (Sum (Fin w) (Fin w)) (Sum z.Grid z.Grid)

abbrev Squares.Index (z : Squares u L) (w : Nat) := Sum (z.Side w) (z.Side w)

theorem Squares.order (z : Squares u L) (w : Nat) :
    Fintype.card (z.Index w) = 4*(2*w)*(z.a*z.b*z.c*z.d) := by
  simp [Index, Side, Grid]
  ring

theorem Squares.size (z : Squares u L) : z.a*z.b*z.c*z.d <= L^4 := by
  have room := z.fits
  calc
    _ <= L*L*L*L := by gcongr <;> omega
    _ = _ := by ring

def Squares.W (z : Squares u L) (P R : Mat (Fin w)) : Mat (z.Index w) :=
  matrix (imagPart P R) (swap (Fin w)) z.X z.Y

theorem Dimensions.second (h : Dimensions x k start n e u Q)
    (z : Squares u (D k*e)) {P R : Mat (Fin w)}
    (conf : ConferenceBlocks ((n-u-1 : Nat) : Real) P R) :
    Entries (z.W P R) /\ z.W P R * (z.W P R)^T = (n : Real) .* (1 : Mat (z.Index w)) := by
  have ch := z.channels
  have g := gram (paleyPair conf) ch.toJoint
  rw [<- Nat.cast_add, show n-u-1+(u+1) = n by have := h.prime.two_le; omega] at g
  exact And.intro (matrixEntries conf ch.x ch.y) g

end Young.Eight
