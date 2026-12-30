import TeraPrimes.Window

/-! A dependence exp(t^C) at input exp(t) costs only a constant
factor in the exponent of log X. -/

open Finset Review.Lemma1 Teravainen Filter Real
noncomputable section
namespace TeraPrimes

def Efficient (P : Real -> Real -> Real -> Prop) : Prop :=
  exists C : Nat, 2 <= C /\ exists t0 : Real, large X, forall t : Real,
    t0 <= t -> log X <= exp t -> exp (t ^ C) <= cutoff X ->
    P X (exp t) (exp (t ^ C))

def Small (a : Real) : Prop := 0 < a /\ a < 1/10

theorem Efficient.use {P : Real -> Real -> Real -> Prop} (h : Efficient P)
    {b : Real} (hb : Small b) :
    exists a : Real, Small a /\ a < b /\ large X, P X (scale X a) (scale X b) := by
  cases h with | intro C hh =>
  cases hh.2 with | intro t0 h =>
  have hc : (2 : Real) <= C := by exact_mod_cast hh.1
  have hc0 : (0 : Real) < C := by linarith
  let a := b / (C : Real)
  have ha : 0 < a := div_pos hb.1 hc0
  have hab : a < b := by unfold a; field_simp; nlinarith [hb.1]
  refine Exists.intro a (And.intro (And.intro ha (hab.trans hb.2)) (And.intro hab ?_))
  filter_upwards [h, log_large 1, log_pow_scale ha 1,
    ((tendsto_rpow_atTop ha).comp tendsto_log_atTop).eventually (eventually_ge_atTop t0)]
    with X hX hx hl ht
  rw [pow_one] at hl
  have he : (log X ^ a) ^ C = log X ^ b := by
    rw [<- rpow_mul_natCast (by linarith : 0 <= log X), show a * C = b by unfold a; field_simp]
  have hs := hX (log X ^ a) ht hl
  rw [he] at hs
  exact hs (scale_mono hx hb.2.le)

theorem Small.half {a : Real} (ha : Small a) : Small (a / 2) :=
  And.intro (by linarith [ha.1]) (by linarith [ha.2])

theorem Small.min {a b : Real} (ha : Small a) (hb : Small b) : Small (min a b) :=
  And.intro (lt_min ha.1 hb.1) ((min_le_left _ _).trans_lt ha.2)

theorem Small.below {a : Real} (ha : Small a) (n : Nat) :
    large X, scale X a ^ n <= cutoff X := scale_pow ha.2 n

theorem Small.big {a : Real} (ha : Small a) (M : Real) :
    large X, M <= scale X a := scale_large ha.1 M

theorem Window.long {e X : Real} {I : Finset Int} (h : Window e X I)
    (he : 0 < e) (hx : 1 <= X) : X ^ (7/12 : Real) <= (I.card : Real) :=
  (rpow_le_rpow_of_exponent_le hx (show 7/12 <= 5/8 + e by linarith)).trans h.lower

theorem Window.pos {e X : Real} {I : Finset Int} (h : Window e X I) (hx : 0 < X) :
    0 < (I.card : Real) := (rpow_pos_of_pos hx _).trans_le h.lower

theorem rounding {e : Real} (he : 0 < e) (he' : e < 3/16) :
    large X, forall H : Real, X ^ (5/8 + e) <= H -> H <= X ^ (1-e) ->
      0 < H /\ Window (e/2) X (seg X H) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show 0 < e/2 by linarith)).eventually (eventually_ge_atTop 2)]
    with X hx h
  intro H hmin hmax
  have xp : 0 < X := by linarith
  have low := one_le_rpow hx (show 0 <= 5/8 + e/2 by linarith)
  have high := one_le_rpow hx (show 0 <= 1-e by linarith)
  have comp : 2 * X ^ (5/8 + e/2) <= H := by
    refine le_trans ?_ hmin
    convert mul_le_mul_of_nonneg_right h (show 0 <= X ^ (5/8 + e/2) by positivity) using 1
    rw [<- rpow_add xp]
    ring_nf
  have hH : 0 < H := by linarith
  have sz := seg_size (X := X) hH.le
  refine And.intro hH (Window.mk ?_ ?_ (by linarith [sz.1]) ?_)
  next =>
    use (Int.floor X).toNat, (Int.floor (X+H)).toNat
    simp [interval, seg, Int.toNat_of_nonneg (Int.floor_nonneg.mpr xp.le),
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (add_pos xp hH).le)]
  next =>
    intro n hn
    have h' := mem_seg.mp hn
    have mx := rpow_le_self_of_one_le hx (show 1 - e <= 1 by linarith)
    exact And.intro h'.1.le (by linarith [h'.2])
  next =>
    have b := mul_le_mul_of_nonneg_right h (show 0 <= X ^ (1-e) by positivity)
    rw [<- rpow_add xp, show e/2 + (1-e) = 1-e/2 by ring] at b
    linarith [sz.2]

def errorWeight (X : Real) : Weight := complexify (delta (cutoff X))

theorem pointwise {a : Real} (ha : 0 < a) :
    large X, forall I : Finset Int, Inside X I -> bounded I (errorWeight X) (scale X a) := by
  filter_upwards [eventually_ge_atTop 6, log_large 30, log_pow_scale ha 4,
    scale_large (show (0 : Real) < 1/10 by norm_num) 3] with X hx hl hs hw
  intro I hi n hn
  have hb := hi n hn
  have hp : 0 < n := by exact_mod_cast (show 0 < (n : Real) by linarith [hb.1])
  have he : (n.toNat : Real) = n := by exact_mod_cast Int.toNat_of_nonneg hp.le
  have hn0 : 0 < (n.toNat : Real) := by rw [he]; positivity
  have hlog : log n.toNat <= 2 * log X := by
    rw [show 2 * log X = log (X ^ 2) by rw [log_pow]; norm_num]
    apply log_le_log hn0
    rw [he]
    nlinarith [hb.2]
  have hcw : 3 <= cutoff X := hw
  have hf : (1 : Real) <= Nat.floor (cutoff X) := by
    exact_mod_cast Nat.le_floor (show ((1 : Nat) : Real) <= cutoff X by norm_num; linarith)
  have hf' : log (Nat.floor (cutoff X)) <= log X := by
    refine (log_le_log (by linarith : (0 : Real) < Nat.floor (cutoff X))
      (Nat.floor_le (by linarith : 0 <= cutoff X))).trans ?_
    rw [cutoff, log_exp]
    exact rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hc := cramer_le (cutoff X) hcw n.toNat
  have hl0 := log_nonneg hf
  have hc' : cramer (cutoff X) n.toNat <= 3 * (2 * log X) ^ 3 := by
    refine hc.trans ?_
    have h1 : exp 1 <= 3 := by linarith [exp_one_lt_d9]
    have h2 : 1 + log (Nat.floor (cutoff X)) <= 2 * log X := by linarith
    gcongr
  rw [errorWeight, complexify, Complex.norm_real, Real.norm_eq_abs, delta, model]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg (cramer_nonneg _ _)]
  have h1 := ArithmeticFunction.vonMangoldt_le_log.trans hlog
  refine le_trans ?_ hs
  have h3 : log X <= log X ^ 3 := by
    calc
      _ = log X ^ 1 := by simp
      _ <= _ := by have : 1 <= log X := by linarith
                   gcongr; norm_num
  nlinarith [mul_nonneg (show 0 <= log X - 30 by linarith) (show 0 <= log X ^ 3 by linarith)]

end TeraPrimes
