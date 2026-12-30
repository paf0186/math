import TeraPrimes.Components

/-! The Type II cancellation used in T (7.9) to (7.11). -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def twist (T : Real) : Weight :=
  fun n => Complex.exp ((T * log n.toNat : Real) * Complex.I)

theorem unit_twist (T : Real) : UnitWeight (twist T) := by
  intro n
  unfold twist
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  simp

/-- T, proof of Lemma 6.6, the estimate (6.26) for the balanced
products (6.27) only. The frequency separation B absorbs the fixed
power required by (6.25). -/
def HighFrequency (k : Nat) (e : Real) :=
  Efficient fun X R B => forall I, Window e X I -> forall f, Balanced X I f ->
    forall (T : Real), B * X <= |T| * I.card -> |T| <= X ^ (k+1) ->
    forall (y z r a : Nat), interval y z SUB I ->
      (I.card : Real) <= ((interval y z).card : Real) * R ^ 4 ->
      0 < r -> (r : Real) <= R ^ 4 ->
      Norm.norm (corr (slice y z r a) f (twist T)) * R ^ 4 <= ((interval y z).card : Real)

def NoHigh (k : Nat) (e X R B : Real) : Prop :=
  forall I, Window e X I -> forall f, Balanced X I f ->
    I.sum (fun n => Norm.norm (f n) ^ 2) <= I.card * R ->
    forall T : Real, B * X <= |T| * I.card -> |T| <= X ^ (k+1) ->
    forall P r, Progression I P r -> Not (Big I P f (twist T) R)

theorem large_progression {I P : Finset Int} {f F : Weight} {r : Nat} {R : Real}
    (hp : Progression I P r) (hu : UnitWeight F) (hb : Big I P f F R)
    (hr : 2 <= R) (hn : 2 * R ^ 3 <= (I.card : Real))
    (hs : I.sum (fun n => Norm.norm (f n) ^ 2) <= I.card * R) :
    (I.card : Real) <= P.card * R ^ 4 /\ (r : Real) <= R ^ 4 := by
  have rp : 0 < R := by linarith
  have np : 0 < (I.card : Real) := lt_of_lt_of_le (by positivity) hn
  have hsub : P SUB I := fun {_} h => hp.subset _ h
  have cs := sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : Real)) (fun n => Norm.norm (f n))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have he := (sum_le_sum_of_subset_of_nonneg hsub (f := fun n => Norm.norm (f n) ^ 2)
    (fun _ _ _ => sq_nonneg _)).trans hs
  have hc := cs.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hv := le_trans hb (mul_le_mul_of_nonneg_left (corr_bound _ _ hu) rp.le)
  have h2 : (I.card : Real) ^ 2 <= (R * P.sum (fun n => Norm.norm (f n))) ^ 2 := by gcongr
  rw [mul_pow] at h2
  have h3 : (I.card : Real) <= P.card * R ^ 3 := by
    apply le_of_mul_le_mul_left _ np
    convert h2.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg R)) using 1 <;> ring
  have h4 := mul_le_mul_of_nonneg_right hr (pow_nonneg rp.le 3)
  refine And.intro (h3.trans (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg rp.le 3]) (by positivity))) ?_
  have h5 := h3.trans (mul_le_mul_of_nonneg_right hp.card_le (pow_nonneg rp.le 3))
  have h6 : (I.card : Real) / 2 <= (I.card : Real) / r * R ^ 3 := by linarith
  have hr' : 0 < (r : Real) := by exact_mod_cast hp.1
  field_simp at h6
  linarith

theorem exclude_high {k : Nat} {e b : Real} (he : 0 < e) (hb : Small b)
    (h : HighFrequency k e) :
    exists a, Small a /\ a < b /\ large X, NoHigh k e X (scale X a) (scale X b) := by
  cases Efficient.use h hb with | intro a ha =>
  refine Exists.intro a (And.intro ha.1 (And.intro ha.2.1 ?_))
  filter_upwards [ha.2.2, room_large, ha.1.big 2, ha.1.below 4, eventually_ge_atTop 6]
    with X hf hroom hr hw hx
  intro I hi f hbal hs T ht ht' P r hp hc
  let R := scale X a
  have rp : 0 < R := scale_pos _ _
  have rm := hroom _ (hi.long he (by linarith))
  have hn := hi.pos (by linarith)
  have htop : cutoff X <= (I.card : Real) := by
    have h1 : 1 <= cutoff X := by linarith [rm.hw]
    refine le_trans ?_ rm.sieve
    calc
      _ = cutoff X ^ 1 := by simp
      _ <= _ := by gcongr; omega
  have hR : 2 <= R := hr
  have h2 : 2 * R ^ 3 <= R ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hR (pow_nonneg rp.le 3)]
  have hg := large_progression hp (unit_twist T) hc hr (h2.trans (hw.trans htop)) hs
  cases hp.2.2 with | intro y hy =>
  cases hy with | intro z hz =>
  cases hz with | intro u hu =>
  have hsub : interval y z SUB I := fun {_} hm => hu.1 _ hm
  have hsub' : P SUB interval y z := by rw [hu.2]; exact filter_subset _ _
  have hlen : (I.card : Real) <= ((interval y z).card : Real) * R ^ 4 :=
    hg.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub') (by positivity))
  have hlo := hf I hi f hbal T ht ht' y z r u hsub hlen hp.1 hg.2
  rw [<- hu.2] at hlo
  have hhi := hlo.trans (show ((interval y z).card : Real) <= I.card by
    exact_mod_cast card_le_card hsub)
  have hc' : (I.card : Real) <= R * Norm.norm (corr P f (twist T)) := hc
  change Norm.norm (corr P f (twist T)) * R ^ 4 <= (I.card : Real) at hhi
  have hlt : 1 < R ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg R)]
  nlinarith [mul_le_mul_of_nonneg_right hc' (pow_nonneg rp.le 3)]

/-- T Lemma 6.6 at the maximal cutoff, in the range used for step
descent. The cancellation conclusion holds on all progressions.
The two estimates can also be used at different scales, as in (7.9). -/
theorem arithmetic_decomposition {k : Nat} {e b : Real} (he : 0 < e) (hb : Small b)
    (h : HeathBrown e) (hh : HighFrequency k e) :
    exists a, Small a /\ a < b /\ large X, forall I, Window e X I ->
      let R := scale X a
      Decomposed X I R /\ forall f, Component X I R f ->
        TypeI I X R f \/ TypeI2 I X R f \/
          (TypeII I X R f /\ I.sum (fun n => Norm.norm (f n) ^ 2) <= I.card * R /\
          forall T : Real, scale X b * X <= |T| * I.card -> |T| <= X ^ (k+1) ->
          forall P r, Progression I P r -> Not (Big I P f (twist T) R)) := by
  cases exclude_high he hb hh with | intro a ha =>
  refine Exists.intro a (And.intro ha.1 (And.intro ha.2.1 ?_))
  filter_upwards [ha.2.2, decompose he ha.1.1 h] with X hf hd
  intro I hi
  refine And.intro (hd I hi) ?_
  intro f hc
  exact hc.imp_right fun ht => ht.imp_right fun hv =>
    And.intro hv.1 (And.intro hv.2.2 (hf I hi f hv.2.1 hv.2.2))

end TeraPrimes
