import Completions.Completion

namespace Completions
open Filter PartialHad

/-- The small power of two branch of Kline 2612.07897v1, Sections 3 to 5.
The last two inequalities are the squared bounds on t = 4 P, using
the first-prime exponent eps / 2. -/
structure Parameters (n : Nat) (eps : Real) where
  h : Nat
  t : Nat
  s : Nat
  u : Nat
  w : Nat
  D : Nat
  r : Nat
  e : Nat
  B : Blocks h t s u
  width : n = D*w
  sizes : Sizes B w r e
  large : 3 <= t
  maximal : IsMaximal B.A
  factor : Young.H D
  modes : Young.H h
  tails : Young.H (s+u+e)
  N : Real
  np : 0 <= N
  hl : 61*N <= 64*h
  hu : (h:Real) <= N
  sl : 32*(s:Real) <= 35*N
  ul : 32*(u:Real) <= 35*N
  ml : 13*N <= 32*B.mu
  nl : 13*N <= 32*B.nu
  pl : 16*(n:Real)^((2:Real)/3) <= (t:Real)^2 * Real.log n ^ eps
  pu : (t:Real)^2 * Real.log n ^ eps <= 64*(n:Real)^((2:Real)/3)

/-- Kline's parameter supply, with Kolpakov's auxiliary Hadamard orders.
For the other branch only the full Hadamard matrix is needed. -/
def Kline : Prop := forall eps : Real, 0 < eps ->
  Filter.Eventually (fun n : Nat => Dvd.dvd 4 n ->
    Young.H n \/ Nonempty (Parameters n eps)) atTop

variable {n : Nat} {eps : Real}

theorem Parameters.gap (p : Parameters n eps) : Gap p.B := by
  constructor
  next => exact_mod_cast window_gap p.np (Nat.cast_nonneg p.s) p.hl p.hu p.sl p.ml
  next => exact_mod_cast window_gap p.np (Nat.cast_nonneg p.u) p.hl p.hu p.ul p.nl

noncomputable def scale (n : Nat) (eps : Real) := (n:Real)^((7:Real)/3) * Real.log n ^ eps

lemma scale_eq (hn : 1 < n) (eps : Real) :
    (n:Real)^((2:Real)/3) * scale n eps = (n:Real)^3 * Real.log n ^ eps := by
  have h : 0 < (n:Real) := by exact_mod_cast (show 0 < n by omega)
  rw [scale, <- mul_assoc, <- Real.rpow_add h,
    show (2:Real)/3 + 7/3 = ((3:Nat):Real) by norm_num, Real.rpow_natCast]

theorem any_tails (p : Parameters n eps) (hn : 1 < n)
    (H : Matrix (Fin p.D) (Fin p.D) Int) (hs : IsSignMat H) (ho : orth H)
    (Z : Extra p.h p.t p.s p.u) (hz : separated p.B Z)
    : scale n eps <= 7680*(energy (H.kronecker (stack p.B.A Z)) : Real) := by
  let E := energy (H.kronecker (stack p.B.A Z))
  have he : 0 <= (E:Real) := by exact_mod_cast energy_nonneg _
  have hw : (n:Int) = (p.D:Int)*p.w := by exact_mod_cast p.width
  have low : (n:Int)^3 <= 120*(p.t:Int)^2*E := by
    unfold E
    rw [tensor_energy hs ho, hw, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (lower p.B p.sizes p.large p.gap Z hz)
      (show 0 <= (p.D:Int)^3 by positivity)]
  have l : (n:Real)^3 <= 120*(p.t:Real)^2*E := by exact_mod_cast low
  have hl : 0 <= Real.log n ^ eps := Real.rpow_nonneg
    (Real.log_nonneg (by exact_mod_cast hn.le)) _
  have hnp : 0 < (n:Real)^((2:Real)/3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  change scale n eps <= 7680*(E:Real)
  apply le_of_mul_le_mul_left _ hnp
  rw [scale_eq hn]
  linarith only [mul_le_mul_of_nonneg_right l hl, mul_le_mul_of_nonneg_right p.pu he]

theorem Parameters.bounds (p : Parameters n eps) (hn : 1 < n)
    (H : Matrix (Fin p.D) (Fin p.D) Int) (hs : IsSignMat H) (ho : orth H)
    (Z : Extra p.h p.t p.s p.u) (hz : separated p.B Z)
    (hb : (p.t:Int)^2 * energy (stack p.B.A Z) <= 44*(p.w:Int)^3) :
    scale n eps <= 7680*(energy (H.kronecker (stack p.B.A Z)) : Real) /\
    4*(energy (H.kronecker (stack p.B.A Z)) : Real) <= 11*scale n eps := by
  let E := energy (H.kronecker (stack p.B.A Z))
  have he : 0 <= (E:Real) := by exact_mod_cast energy_nonneg _
  have hw : (n:Int) = (p.D:Int)*p.w := by exact_mod_cast p.width
  have high : (p.t:Int)^2*E <= 44*(n:Int)^3 := by
    unfold E
    rw [tensor_energy hs ho, hw, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 <= (p.D:Int)^3 by positivity)]
  have u : (p.t:Real)^2*E <= 44*(n:Real)^3 := by exact_mod_cast high
  have hl : 0 <= Real.log n ^ eps := Real.rpow_nonneg
    (Real.log_nonneg (by exact_mod_cast hn.le)) _
  have hnp : 0 < (n:Real)^((2:Real)/3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  refine And.intro (any_tails p hn H hs ho Z hz) ?_
  change 4*(E:Real) <= 11*scale n eps
  apply le_of_mul_le_mul_left _ hnp
  rw [mul_left_comm _ 11, scale_eq hn]
  linarith only [mul_le_mul_of_nonneg_right u hl, mul_le_mul_of_nonneg_right p.pl he]

theorem kline_completion (p : Parameters n eps) (hn : 1 < n)
    (H : Matrix (Fin p.D) (Fin p.D) Int) (hs : IsSignMat H) (ho : orth H) :
    Exists fun Z : Extra p.h p.t p.s p.u =>
      IsSignMat (H.kronecker (stack p.B.A Z)) /\ separated p.B Z /\
      scale n eps <= 7680*(energy (H.kronecker (stack p.B.A Z)) : Real) /\
      4*(energy (H.kronecker (stack p.B.A Z)) : Real) <= 11*scale n eps := by
  cases complete p.B p.sizes p.modes p.tails with
  | intro Z hz =>
    exact Exists.intro Z (And.intro (tensor_sign hs hz.1) (And.intro hz.2.1
      (p.bounds hn H hs ho Z hz.2.1 hz.2.2)))

theorem square_reindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (X : Matrix I J Int) (hx : IsSignMat X) (hi : Fintype.card I = n)
    (hj : Fintype.card J = n) :
    Exists fun M : Matrix (Fin n) (Fin n) Int => IsSignMat M /\ energy M = energy X := by
  let a := (Fintype.equivFinOfCardEq hi).symm
  let b := (Fintype.equivFinOfCardEq hj).symm
  let M := X.submatrix a b
  refine Exists.intro M (And.intro (fun i j => hx _ _) ?_)
  have hd (i j : Fin n) : dotProduct (M i) (M j) = dotProduct (X (a i)) (X (a j)) :=
    Equiv.sum_comp b (fun k => X (a i) k * X (a j) k)
  let f (i j : I) := if i = j then 0 else dotProduct (X i) (X j)^2
  have he (i j : Fin n) :
      (if i = j then 0 else dotProduct (M i) (M j)^2) = f (a i) (a j) := by
    simp [hd, f]
  unfold energy
  simp_rw [he, fun i => Equiv.sum_comp a (f (a i))]
  exact Equiv.sum_comp a (fun i => Finset.univ.sum (f i))

theorem all_orders (hk : Kline) (eps : Real) (he : 0 < eps) :
    Filter.Eventually (fun n : Nat => Dvd.dvd 4 n ->
      Exists fun X : Matrix (Fin n) (Fin n) Int =>
        IsSignMat X /\ 4*(energy X : Real) <= 11*scale n eps) atTop := by
  filter_upwards [hk eps he, eventually_gt_atTop 1] with n hh hn
  intro h4
  rcases hh h4 with h | h
  next =>
    cases int_hadamard h with
    | intro X hX =>
      refine Exists.intro X (And.intro hX.1 ?_)
      rw [energy_orth hX.2.1, Int.cast_zero, mul_zero, scale]
      have hl : 0 <= Real.log n := Real.log_nonneg (by exact_mod_cast hn.le)
      positivity
  next =>
    cases h with
    | intro p =>
      cases int_hadamard p.factor with
      | intro H hH =>
        cases kline_completion p hn H hH.1 hH.2.1 with
        | intro Z hZ =>
          have hi : Fintype.card (Prod (Fin p.D) (Sum (Core p.h p.t) (Fin (p.s+p.u)))) = n := by
            simp only [Core, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
            rw [mul_comm p.h, <- p.sizes.width, <- p.width]
          have hj : Fintype.card (Prod (Fin p.D) (Col p.h p.t p.s p.u)) = n := by
            simp only [Col, Core, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
            rw [mul_comm p.h, <- p.sizes.width, <- p.width]
          cases square_reindex _ hZ.1 hi hj with
          | intro M hm =>
            refine Exists.intro M (And.intro hm.1 ?_)
            rw [hm.2]
            exact hZ.2.2.2

end Completions
