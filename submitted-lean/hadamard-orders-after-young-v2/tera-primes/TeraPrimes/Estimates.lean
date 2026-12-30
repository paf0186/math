import TeraPrimes.Dyadic
import TeraPrimes.Freeze
import TeraPrimes.Plain
import TeraPrimes.Variation

/-! Four inverse estimates. T (4.18), (4.33), (5.13) and M Theorem
4.2(iii) have the same length alternative at the support bounds
of T Definition 4.1 used in Components. -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def Short (I : Finset Int) (X B : Real) := (I.card : Real) <= B * X ^ (5/8 : Real)

def FactorAlternative (S : NilData) (k : Nat) (e : Real)
    (D : Finset Int -> Real -> Real -> Weight -> Prop) (lo : Nat) (X R B : Real) : Prop :=
  forall I, Window e X I -> forall s, lo <= s -> s < k ->
    forall F, Vertical S k s R F ->
    forall U, 1 <= U -> U <= R -> forall f, D I X U f ->
    forall P r, Progression I P r -> Big I P f F R ->
      Short I X B \/ Factored S k s I B F

/-- T Proposition 4.3, (4.16) to (4.19). -/
def TypeIInverse (S : NilData) (k : Nat) (e : Real) :=
  Efficient (FactorAlternative S k e TypeI 1)

/-- T Proposition 4.5, (4.31) to (4.34). -/
def TypeI2Inverse (S : NilData) (k : Nat) (e : Real) :=
  Efficient (FactorAlternative S k e TypeI2 1)

/-- T Proposition 5.2, (5.12) and (5.13). -/
def Nonabelian (S : NilData) (k : Nat) (e : Real) :=
  Efficient (FactorAlternative S k e Dyadic 2)

/-- Matomaki, Shao, Tao and Teravainen, arXiv:2204.03754v4,
Theorem 4.2(iii), on the one-dimensional torus as on T p. 46.
The variation bound is T (6.37). -/
def Abelian (S : NilData) (k : Nat) (e : Real) :=
  Efficient fun X R B => forall I, Window e X I -> forall F, Vertical S k 1 R F ->
    forall U, 1 <= U -> U <= R -> forall f, TypeII I X U f ->
    forall P r, Progression I P r -> Big I P f F R ->
      Short I X B \/ exists T : Real, |T| <= X ^ (k+1) /\ VariationOn I F (twist T) B

theorem not_short {b e : Real} (he : 0 < e) (hb : Small b) :
    large X, forall I, Window e X I -> Not (Short I X (scale X b)) := by
  filter_upwards [eventually_gt_atTop 1, scale_rpow (by linarith [hb.2] : b < 1)
    (by linarith : 0 < e/2)] with X hx hs
  intro I hi h
  have he' := hs.trans_lt (rpow_lt_rpow_of_exponent_lt hx (by linarith : e/2 < e))
  have xp : 0 < X := by linarith
  have h' := mul_lt_mul_of_pos_right he' (rpow_pos_of_pos xp (5/8))
  rw [<- rpow_add xp, add_comm e] at h'
  exact (not_lt_of_ge (le_trans hi.lower h)) h'

def NoAbelian (S : NilData) (k : Nat) (e X R : Real) :=
  forall I, Window e X I -> forall F, Vertical S k 1 R F ->
    forall U, 1 <= U -> U <= R -> forall f, TypeII I X U f ->
    Balanced X I f -> I.sum (fun n => Norm.norm (f n) ^ 2) <= I.card * U ->
    forall P r, Progression I P r -> Big I P f F R ->
    Big I P (errorWeight X) F R -> False

theorem small_twist {I P : Finset Int} {r : Nat} {X e R B D T : Real}
    (hx : 0 < X) (hi : Window e X I) (hp : Progression I P r) (hr : 0 < R)
    (hd : |T| * I.card < D * X) (hbd : 2 * R * (1 + D) <= B)
    (hb : Big I P (errorWeight X) (twist T) R) : Plain I X B := by
  have hu : |T| * I.card / X < D := by field_simp; linarith
  cases partial_summation (twist_variation hi hx T) hp (by positivity) hr hb with
  | intro Q hq =>
  cases hq with | intro t ht =>
  refine Exists.intro Q (Exists.intro t (And.intro ht.1 (ht.2.mono (le_trans ?_ hbd))))
  gcongr

theorem abelian_reduction {S : NilData} {k : Nat} {e b : Real} (he : 0 < e) (hb : Small b)
    (ha : Abelian S k e) (hh : HighFrequency k e) :
    exists a, Small a /\ a < b /\ large X, Major X -> NoAbelian S k e X (scale X a) := by
  cases exclude_high he hb.half hh with | intro t ht =>
  cases Efficient.use ha ht.1.half with | intro a h =>
  have htt : t/2 < t := by linarith [ht.1.1]
  have hbb : b/2 < b := by linarith [hb.1]
  have hat := h.2.1.trans htt
  refine Exists.intro a (And.intro h.1 (And.intro (hat.trans (ht.2.1.trans hbb)) ?_))
  filter_upwards [h.2.2, ht.2.2, no_plain he hb, not_short he ht.1.half, log_large 1,
    scale_pow htt 3, scale_pow hbb 4, ht.1.half.big 2, hb.half.big 3,
    eventually_gt_atTop 1] with X hA hT hplain hlen hl hc hc' hu hd hx
  intro hm I hi F hv U hu1 hu2 f hf hbal hs P r hp hf' hw
  cases hA I hi F hv U hu1 hu2 f hf P r hp hf' with
  | inl hs => exact hlen I hi hs
  | inr htv =>
  cases htv with | intro T hT' =>
  let R := scale X a
  let V := scale X (t/2)
  let W := scale X t
  let D := scale X (b/2)
  have xp : 0 < X := by linarith
  have rp : 0 < R := scale_pos _ _
  have vp : 0 < V := scale_pos _ _
  have wp : 0 < W := scale_pos _ _
  have hrv : R <= V := scale_mono hl h.2.1.le
  have hrw : R <= W := scale_mono hl hat.le
  have hv' : 2 <= V := hu
  have hcost : 2 * R * V <= W := by
    refine le_trans ?_ hc
    change 2 * R * V <= V ^ 3
    calc
      _ <= V * V * V := by gcongr
      _ = _ := by ring
  have low : |T| * I.card < D * X := by
    by_contra! hhigh
    cases partial_summation hT'.2 hp vp rp hf' with | intro Q hq =>
    cases hq with | intro q hq =>
    exact hT I hi f hbal (hs.trans (mul_le_mul_of_nonneg_left (hu2.trans hrw)
      (by positivity))) T hhigh hT'.1 Q q hq.1 (hq.2.mono hcost)
  cases partial_summation hT'.2 hp vp rp hw with | intro Q hq =>
  cases hq with | intro q hq =>
  refine hplain hm I hi (small_twist xp hi hq.1 wp low ?_ (hq.2.mono hcost))
  have hwd : W <= D := scale_mono hl ht.2.1.le
  have hD : 3 <= D := hd
  refine le_trans ?_ hc'
  change 2 * W * (1 + D) <= D ^ 4
  calc
    _ <= D * D * D ^ 2 := by gcongr <;> nlinarith
    _ = _ := by ring

end TeraPrimes
