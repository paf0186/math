import Eight.Channels

/- Young 2612.10047, Lemma 4.1 and its application in Section 4.3. -/
namespace Young.Eight
open Second Filter

def SquareFactors : Prop :=
  forall r : Nat, 0 < r -> Exists fun b : Nat => Odd b /\
    (b : Real) <= 4*(r : Real)^2*(1+Real.log r) /\
    Exists fun A : Mat (Fin b) => Factor A ((r^2 : Nat) : Real)

variable {u L r : Nat}

theorem squareRoom (hu : 2 <= u) (log : 10 <= Real.log u)
    (size : (u : Real)*Real.log u^3 <= L) (hr : 0 < r) (le : r^2 <= u+1)
    {b : Nat} (hb : (b : Real) <= 4*(r : Real)^2*(1+Real.log r)) :
    2*b <= L/2-u := by
  have rl : r <= u := by nlinarith
  have lg := Real.log_le_log (by positivity : (0 : Real) < r)
    (Nat.cast_le.mpr rl)
  have rr : (r : Real)^2 <= 2*u := by exact_mod_cast (show r^2 <= 2*u by omega)
  have first : (b : Real) <= 4*(2*u)*(1+Real.log u) := by
    apply hb.trans
    have := Real.log_nonneg (show (1 : Real) <= r by exact_mod_cast hr)
    gcongr
  have poly : 34+32*Real.log u <= Real.log u^3 := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show 100 <= Real.log u ^ 2 by nlinarith) (show 0 <= Real.log u by linarith)]
  have bound : 4*(b : Real)+2*u <= L := by
    linarith [mul_le_mul_of_nonneg_left poly (Nat.cast_nonneg u)]
  have : 4*b+2*u <= L := by exact_mod_cast bound
  omega

theorem SquareFactors.small (f : SquareFactors) (hu : 2 <= u)
    (log : 10 <= Real.log u) (size : (u : Real)*Real.log u^3 <= L)
    (room : 100*(u+1) <= L) (le : r^2 <= u+1) :
    Exists fun b : Nat => Odd b /\ 2*b <= L/2-u /\
      Exists fun A : Mat (Fin b) => Factor A ((r^2 : Nat) : Real) := by
  by_cases e : r = 0
  . subst r
    refine Exists.intro 1 (And.intro odd_one (And.intro (by omega)
      (Exists.intro 0 (Factor.mk ?_ (by simp) (by simp)))))
    exact fun _ _ => Or.inl rfl
  have pos : 0 < r := by omega
  cases f r pos with | intro b h =>
  exact Exists.intro b (And.intro h.1 (And.intro (squareRoom hu log size pos le h.2.1) h.2.2))

theorem squares (f : SquareFactors) (hu : 2 <= u)
    (log : 10 <= Real.log u) (size : (u : Real)*Real.log u^3 <= L)
    (room : 100*(u+1) <= L) : Nonempty (Squares u L) := by
  cases fourSquares u with | intro r h =>
  cases h with | intro s h =>
  cases h with | intro t h =>
  cases h with | intro v eq =>
  cases f.small hu log size room (r:=r) (by omega) with | intro a ha =>
  cases f.small hu log size room (r:=s) (by omega) with | intro b hb =>
  cases f.small hu log size room (r:=t) (by omega) with | intro c hc =>
  cases f.small hu log size room (r:=v) (by omega) with | intro d hd =>
  cases ha.2.2 with | intro A fa =>
  cases hb.2.2 with | intro B fb =>
  cases hc.2.2 with | intro C fc =>
  cases hd.2.2 with | intro D fd =>
  exact Nonempty.intro (Squares.mk a b c d r s t v A B C D eq fa fb fc fd
    (((ha.1.mul hb.1).mul hc.1).mul hd.1)
    (by have := ha.2.1; have := hb.2.1; have := hc.2.1; have := hd.2.1; omega))

theorem enoughForSquares : Filter.Eventually
    (fun u : Nat => 2 <= u /\ 10 <= Real.log u) atTop :=
  (eventually_ge_atTop 2).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 10)

end Young.Eight
