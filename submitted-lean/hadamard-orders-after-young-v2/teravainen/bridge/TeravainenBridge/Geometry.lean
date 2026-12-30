import Teravainen.Factor
import TeraPrimes.Freeze

/-! A concrete choice of the nilsequence classes in TeraPrimes. -/

open Filter Real Teravainen TeraPrimes
noncomputable section
namespace Teravainen.Malcev

def data : NilData := {
  seq := Sequence
  vert := Vertical
  fact := Factored
}

variable {k s : Nat} {B : Real} {f : Weight}

theorem test_iff : Test data k s B f <-> exists R, R <= B /\ Sequence k s R f := by
  constructor
  next =>
    intro ht
    cases ht.seq with | intro R h =>
    cases h.2 with | intro a ha =>
    have h' : Sequence k s R (TeraPrimes.shift a f) := ha
    refine Exists.intro R (And.intro h.1 ?_)
    simpa [TeraPrimes.shift] using h'.translate (-a)
  next =>
    intro h
    cases h with | intro R h =>
    refine Test.mk h.2.bound ?_ (Exists.intro R (And.intro h.1 (Exists.intro 0 ?_)))
    next =>
      intro hs
      subst s
      exact h.2.constant
    next => exact h.2.translate 0

theorem vertical_iff :
    TeraPrimes.Vertical data k s B f <-> exists R, R <= B /\ Vertical k s R f := by
  refine Iff.intro (fun h => h.vert) ?_
  intro h
  cases h with | intro R h =>
  exact TeraPrimes.Vertical.mk h.2.sequence.bound (Exists.intro R h)

/-- Rational conjugation and left translation on a lower-step subgroup.
Teravainen, arXiv:2610.03707v2, pp. 48 to 49, (7.13), using Leng,
arXiv:2312.10772v5, Lemmas B.3, B.4, B.6, B.9, B.12, B.13(iii), B.15. -/
def RationalTranslate (k : Nat) : Prop :=
  Efficient fun _ R B => forall (G : Type) [Group G] (s m : Nat) (U : Real)
    (M : Space G m k s U) (H : Subgroup G) (F : G -> Complex) (h : Int -> G) (x y : G),
    1 <= s -> s < k -> U <= R -> RationalSubgroup M H ->
    H.lowerCentralSeries (s-1) = Bot.bot -> Observable M F ->
    Polynomial M h -> (forall n, h n IN H) -> distance M x 1 <= U -> RationalElement M y ->
    exists j, j < s /\ exists V, V <= B /\ Sequence k j V (fun n => F (x * h n * y))

theorem frozen (h : RationalTranslate k) : FrozenTests data k := by
  cases h with | intro C h =>
  cases h.2 with | intro t0 ht =>
  refine Exists.intro C (And.intro h.1 (Exists.intro (max t0 1) ?_))
  filter_upwards [ht] with X hx
  intro t ht ht1 ht2 s I F hs hsk hi hF
  have ht0 := (le_max_left _ _).trans ht
  have h1 := (le_max_right _ _).trans ht
  have htC : exp t <= exp (t ^ C) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = t ^ 1 := by simp
      _ <= _ := by have := h.1; gcongr; omega
  cases hF with | intro U hu =>
  change _ /\ Factored k s I U F at hu
  cases hu.2 with | intro G hw =>
  cases hw with | intro i hw =>
  cases hw with | intro m hw =>
  cases hw with | intro M hw =>
  cases hw with | intro g hw =>
  cases hw with | intro W hw =>
  cases hw.2.2.2.2 with | intro p =>
  have hub := hu.1.trans htC
  refine Exists.intro p.period (And.intro p.period_pos
    (And.intro (p.period_le.trans hub) ?_))
  intro a ha
  have t' := hx t ht0 ht1 ht2 G s m U M p.H W p.h (p.u a) (p.v a)
    hs hsk hu.1 p.rational p.drop hw.2.1 p.h_poly p.image (p.smooth.size a ha)
    (p.denominators a)
  cases t' with | intro j hj =>
  refine Exists.intro j (And.intro hj.1 (Exists.intro (p.atPoint W a)
    (And.intro (test_iff.mpr hj.2) ?_)))
  intro n hn he
  have nn (b : Int) (hb : b IN I) : 0 <= b := by
    cases hi with | intro y hi =>
    cases hi with | intro z hi =>
    rw [hi, interval, Finset.mem_Ioc] at hb
    omega
  have hm := Int.natCast_modEq_iff.mpr (show Nat.ModEq p.period n.toNat a.toNat from he)
  rw [Int.toNat_of_nonneg (nn _ hn), Int.toNat_of_nonneg (nn _ ha)] at hm
  rw [hw.2.2.2.1]
  have shape : exists y z : Int, I = Finset.Ioc y z := by
    cases hi with | intro y h =>
    cases h with | intro z h =>
    exact Exists.intro y (Exists.intro z h)
  refine (p.approx hw.2.1 shape hn ha hm).trans ?_
  have u0 : 0 <= U := by linarith [M.complexity]
  gcongr

end Teravainen.Malcev
