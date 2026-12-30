import Eight.Labels
import Eight.Squares

/- Young 2612.10047, Theorem 2.1 and the last step of Section 8. -/
namespace Young.Eight

/-- For one choice of parameters, the matrix data still to construct.
L is the group size, and b is one quarter of the order in Section 6.1. -/
structure Assembly (n B L C : Nat) where
  d : Nat
  b : Nat
  s : Nat
  t : Nat
  odd : Odd d
  small : d <= L^4
  period : b <= 2*B*L^2
  ordinary : s <= C*d*L^4
  exceptional : t <= C*d*B*L^10
  matrices : Corrections n B d b s t (Fin (2*n))

def OtherWidth (n B L C : Nat) : Prop :=
  Exists fun d : Nat => Odd d /\ d <= (1+5*C)*B^2*L^14 /\ R (2*n) (4*d)

theorem Assembly.width {n B L C : Nat} (a : Assembly n B L C)
    (hn : 0 < n) (hB : Even B) (pos : 1 <= B) (hL : 1 <= L) :
    OtherWidth n B L C := by
  have o := a.odd.add_even ((even_two_mul (a.b*a.s)).add (hB.mul_right a.t))
  rw [<- mul_assoc 2, <- add_assoc] at o
  exact Exists.intro _ (And.intro o (And.intro
    (correction_cost pos hL a.small a.period a.ordinary a.exceptional)
    (a.matrices.width hn (Fintype.card_fin _))))

/-- Young 2612.10047, Sections 4.3 to 7, given the first matrix. -/
def BuildMatrices (start C : Nat) : Prop :=
  forall {x k n e u Q : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k start n e u Q -> First Q (D k*e/2) u ->
    Nonempty (Assembly n (B k) (D k*e) C)

/-- Young 2612.10047, the labels of Section 4.4 and Sections 4.5 to 7. -/
def FinishRows (start C : Nat) : Prop :=
  forall {x k n e u Q w : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k start n e u Q -> First Q (D k*e/2) u ->
    Squares u (D k*e) -> 2*w = n-u -> Odd w ->
    forall {A B' : Second.Mat (Fin w)}, ConferenceBlocks ((n-u-1 : Nat) : Real) A B' ->
    Nonempty (Assembly n (B k) (D k*e) C)

theorem build_of_rows {start C : Nat} (factors : SquareFactors)
    (large : forall u : Nat, start <= u -> 2 <= u /\ 10 <= Real.log u)
    (finish : FinishRows start C) : BuildMatrices start C := by
  intro x k n e u Q hk packets h first
  have hu := large u h.enough
  cases squares factors hu.1 hu.2 h.logRoom h.room with | intro z =>
  cases h.paley with | intro w hw =>
  cases hw.2.2 with | intro A m =>
  cases m with | intro B' conf =>
  exact finish hk packets h first z hw.1 hw.2.1 conf

theorem Dimensions.otherWidth {x k start C n e u Q : Nat}
    (h : Dimensions x k start n e u Q) (hk : 2 <= k) (P : Packets x k)
    (build : BuildMatrices start C) : OtherWidth n (B k) (D k*e) C := by
  have pos := h.prime.two_le
  have room := h.room
  have even : Even (B k) := by rw [B, pow_succ, mul_comm]; exact even_two_mul _
  cases h.first P with | intro f =>
  cases build hk P h f with | intro a =>
  exact a.width (by omega) even (Nat.one_le_two_pow) (by omega)

theorem Test.hadamard_of_width {x k start C m r n e p h : Nat}
    (T : Test x k start C m r n e p h) (P : Packets x k)
    (W : OtherWidth n (B k) (D k*e) C) : H (8*m) := by
  have lo := T.far
  have hi := T.limit
  rw [T.factor]
  cases W with
  | intro d prop =>
    exact order8 (P.width (by omega) (by omega)) prop.2.2 prop.1
      ((Nat.mul_le_mul_right _ prop.2.1).trans T.fits)
      (P.predecessor T.primeR T.limitR ((B_dvd_M k).trans T.residue))

theorem Test.hadamard {x k start C m r n e p h : Nat}
    (T : Test x k start C m r n e p h) (hk : 2 <= k) (P : Packets x k)
    (build : BuildMatrices start C) : H (8*m) := by
  exact T.hadamard_of_width P (T.dimensions.choose_spec.otherWidth hk P build)

end Young.Eight
