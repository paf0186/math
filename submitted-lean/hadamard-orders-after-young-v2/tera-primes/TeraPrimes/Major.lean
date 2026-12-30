import TeraPrimes.Window
import TeraPrimes.PrimeSum

/-! T Proposition 6.8 for the maximal cutoff under GRH. -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

theorem endpoints {X : Real} (hx : 6 <= X) {y z a r : Nat}
    (hi : Inside X (interval y z)) (hp : (slice y z r a).Nonempty) :
    2 <= y /\ y <= z /\ (z : Real) <= 3 * X := by
  cases hp with | intro n hn =>
  have hb := mem_Ioc.mp (mem_filter.mp hn).1
  have hy : X <= ((y : Int) + 1 : Int) := (hi _ (mem_Ioc.mpr (by omega))).1
  push_cast at hy
  have hy' : (2 : Real) <= y := by linarith
  exact And.intro (by exact_mod_cast hy') (And.intro (by omega)
    (by simpa using (hi (z : Int) (mem_Ioc.mpr (by omega))).2))

theorem Room.absorb {X w N : Real} (h : Room X w N) {D : Real} (hd : D <= w ^ 3) :
    D * sqrt X <= N / w ^ 2 := by
  have hw : 1 <= w := by linarith [h.hw]
  have hw' : 0 < w := by linarith
  field_simp
  calc
    _ <= w ^ 3 * sqrt X * w ^ 2 := by
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sqrt_nonneg X))
        (sq_nonneg w) using 1
    _ = w ^ 5 * sqrt X := by ring
    _ <= w ^ 20 * sqrt X := by gcongr; norm_num
    _ <= N := h.sqrt_le

theorem major : large X, Major X := by
  cases prime_sum with | intro C h =>
  cases h with | intro hc h =>
  filter_upwards [room_large, scale_large (show (0 : Real) < 1/10 by norm_num) C,
    log_pow_scale (show (0 : Real) < 1/10 by norm_num) 2] with X hroom hcX hlog
  intro I hi hl P r hp hr
  let w := cutoff X
  let N : Real := I.card
  have hrm : Room X w N := hroom N hl
  have hX := hrm.hx
  have hx : 0 < X := by linarith
  have hw := hrm.hw
  have hwp : 0 < w := by linarith
  have hN := hrm.pos
  have hC : C <= w := hcX
  have hL : log X ^ 2 <= w := hlog
  cases hp with | intro hr0 hP =>
  cases hP with | intro hn hP =>
  cases hP with | intro y hP =>
  cases hP with | intro z hP =>
  cases hP with | intro a hP =>
  cases hP with | intro sub he =>
  subst P
  have hyz := endpoints hX (y := y) (z := z) (fun n hn => hi n (sub n hn)) hn
  have hz := hyz.2.2
  change _ <= N / w
  have absorb : N / w ^ 2 + N / w ^ 2 <= N / w := by
    field_simp
    nlinarith
  refine le_trans ?_ absorb
  by_cases ha : a.Coprime r
  next =>
    have hsize : ((interval y z).card : Real) <= N := by
      unfold N
      exact_mod_cast card_le_card (show interval y z SUB I from fun {n} hn => sub n hn)
    have hb := hrm.model hr0 hr ha y z hsize
    have hp' := h X hX y z r a hyz.1 hyz.2.1 hz hr0 (hr.trans hrm.htop) ha
    have ht : C * sqrt X * log X ^ 2 <= N / w ^ 2 := by
      rw [mul_right_comm]
      apply hrm.absorb
      calc
        C * log X ^ 2 <= w * w := by gcongr
        _ <= w ^ 3 := by nlinarith [mul_nonneg (sq_nonneg w) (show 0 <= w - 1 by linarith)]
    change |(slice y z r a).sum (delta w)| <= _
    unfold delta
    rw [sum_sub_distrib, abs_le]
    have := abs_le.mp (hp'.trans ht)
    have := abs_le.mp hb
    constructor <;> linarith
  next =>
    have hz' : 0 < z := by omega
    refine (nonunit_bound hz' hr0 hr ha).trans ?_
    have hz1 : (0 : Real) < z := by exact_mod_cast hz'
    have hlog' : log z <= 2 * log X := by
      rw [show 2 * log X = log (X ^ 2) by rw [log_pow]; norm_num]
      exact log_le_log hz1 (by nlinarith)
    have hh : log X <= w := by nlinarith [hrm.hlog]
    have hs : 1 <= sqrt X := by rw [sqrt_eq_rpow]; exact hrm.base
    have hb : 2 * log X <= w ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg w) (show 0 <= w - 1 by linarith)]
    refine le_trans hlog' ?_
    have h1 := (le_mul_of_one_le_right (by linarith [hrm.hlog] : 0 <= 2 * log X) hs).trans
      (hrm.absorb hb)
    exact h1.trans (le_add_of_nonneg_right (by positivity))

end TeraPrimes
