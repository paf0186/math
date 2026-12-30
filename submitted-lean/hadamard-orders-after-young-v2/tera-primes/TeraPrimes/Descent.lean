import TeraPrimes.Estimates
import TeraPrimes.Inverse

/-! Step descent for the Cramer weight, T Proposition 7.1
and the iteration in the proof of Proposition 7.2. -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

structure InputsAt (S : NilData) (k : Nat) (e : Real) : Prop where
  inverse : LSS S k
  vertical : VerticalReduction S k
  freeze : FrozenTests S k
  expansion : HeathBrown e
  frequency : HighFrequency k e
  first : TypeIInverse S k e
  second : TypeI2Inverse S k e
  nonabelian : Nonabelian S k e
  abelian : Abelian S k e

def Inputs (S : NilData) : Prop :=
  forall k, 2 <= k -> forall e, 0 < e -> e < 3/16 -> InputsAt S k e

def Descent (S : NilData) (k : Nat) (e X R B : Real) :=
  forall I, Window e X I -> forall s, 1 <= s -> s < k ->
    forall F, Vertical S k s R F -> forall P r, Progression I P r ->
      Big I P (errorWeight X) F R -> Factored S k s I B F

theorem vertical_factor {S : NilData} {k : Nat} {e b : Real}
    (he : 0 < e) (hb : Small b) (h : InputsAt S k e) :
    exists a, Small a /\ a < b /\
      large X, Major X -> Descent S k e X (scale X a) (scale X b) := by
  cases Efficient.use h.first hb with | intro u hu =>
  cases Efficient.use h.second hb with | intro v hv =>
  cases Efficient.use h.nonabelian hb with | intro w hw =>
  cases abelian_reduction he hb h.abelian h.frequency with
  | intro z hz =>
  let d := min (min u v) (min w z)
  have hd : Small d := (hu.1.min hv.1).min (hw.1.min hz.1)
  have hdu : d <= u := (min_le_left _ _).trans (min_le_left _ _)
  have hdv : d <= v := (min_le_left _ _).trans (min_le_right _ _)
  have hdw : d <= w := (min_le_right _ _).trans (min_le_left _ _)
  have hdz : d <= z := (min_le_right _ _).trans (min_le_right _ _)
  have hlt : d/2 < d := by linarith [hd.1]
  refine Exists.intro _ (And.intro hd.half (And.intro
    (hlt.trans (hdu.trans_lt hu.2.1)) ?_))
  filter_upwards [hu.2.2, hv.2.2, hw.2.2, hz.2.2, log_large 1,
    not_short he hb, hd.half.big 4, hd.half.below 3,
    decompose he hd.half.1 h.expansion, scale_pow hlt 4,
    dyadic_split hd.half, eventually_gt_atTop 1] with
    X hI hII hN hA hl hlen hr hcut hc hpow hdy hx
  intro hm I hi s hs hsk F hF P r hp hbig
  let R := scale X (d/2)
  have hR : 4 <= R := hr
  have hr1 : 1 <= R := by linarith
  have rg (a : Real) (ha : d <= a) : R <= scale X a :=
    scale_mono hl (hlt.le.trans ha)
  have rg' (a : Real) (ha : d <= a) : R ^ 3 <= scale X a :=
    le_trans (by gcongr; norm_num : R ^ 3 <= R ^ 4) (hpow.trans (scale_mono hl ha))
  cases select_component (hc I hi) hr hcut (hi.pos (by linarith)) hp hF.unit hbig with
  | intro f hf =>
  cases hf.1 with
  | inl ht =>
    exact (hI I hi s hs hsk F (hF.mono (rg _ hdu)) R hr1 (rg _ hdu) f ht P r hp
      (hf.2.mono (rg' _ hdu))).resolve_left (hlen I hi)
  | inr ht =>
    cases ht with
    | inl ht =>
      exact (hII I hi s hs hsk F (hF.mono (rg _ hdv)) R hr1 (rg _ hdv) f ht P r hp
        (hf.2.mono (rg' _ hdv))).resolve_left (hlen I hi)
    | inr ht =>
      by_cases hs' : s = 1
      next =>
        subst s
        exact False.elim (hA hm I hi F (hF.mono (rg _ hdz)) R hr1 (rg _ hdz)
          f ht.1 ht.2.1 ht.2.2 P r hp (hf.2.mono (rg' _ hdz)) (hbig.mono (rg _ hdz)))
      next =>
        cases hdy I P r f F hp ht.1 hf.2 with | intro g hg =>
        exact (hN I hi s (by omega) hsk F (hF.mono (rg _ hdw)) R hr1
          (rg _ hdw) g hg.1 P r hp (hg.2.mono (hpow.trans (scale_mono hl hdw)))).resolve_left
            (hlen I hi)

/-- T Proposition 7.1 at the maximal cutoff, with the upper budget
chosen first. The positive exponent a may depend on b, k and e. -/
def StepEstimate (S : NilData) (k : Nat) (e : Real) : Prop :=
  forall b, Small b ->
    exists a, Small a /\ a < b /\ large X, forall I, Window e X I ->
      forall s, 1 <= s -> s < k -> Detect S k s I X (scale X a) ->
      exists j, j < s /\ Detect S k j I X (scale X b)

theorem step {S : NilData} {k : Nat} {e : Real}
    (he : 0 < e) (h : InputsAt S k e) (hm : large X, Major X) : StepEstimate S k e := by
  intro b hb
  cases Efficient.use h.freeze hb.half with | intro c hc =>
  cases vertical_factor he hc.1 h with | intro d hd =>
  cases Efficient.use h.vertical hd.1 with | intro a ha =>
  have hlt : b/2 < b := by linarith [hb.1]
  have hdb := hd.2.1.trans hc.2.1
  refine Exists.intro a (And.intro ha.1 (And.intro (ha.2.1.trans (hdb.trans hlt)) ?_))
  filter_upwards [hc.2.2, hd.2.2, ha.2.2, pointwise ha.1.1, pointwise hb.half.1,
    hb.half.big 3, scale_pow hlt 10, log_large 1, hm] with X hf hg hv hp hp' hr hc' hl hmX
  intro I hi s hs hsk hh
  cases hh with | intro P hP =>
  cases hP with | intro r hP =>
  cases hP.2 with | intro F hF =>
  cases hv s I P r (errorWeight X) F hs hsk hi.shape hP.1 (hp I hi.inside) hF.1 hF.2 with
  | inl hlow =>
    cases hlow with | intro j hj =>
    cases hj.2 with | intro G hG =>
    refine Exists.intro j (And.intro hj.1 ?_)
    have ht : Detect S k j I X (scale X d) :=
      Exists.intro P (Exists.intro r (And.intro hP.1 (Exists.intro G hG)))
    exact ht.mono (scale_mono hl (hdb.trans hlt).le)
  | inr hver =>
    cases hver with | intro G hG =>
    have ht := hg hmX I hi s hs hsk G hG.1 P r hP.1 hG.2
    have loc := hf s I G hs hsk hi.shape ht
    cases freeze hi.shape hP.1 hr (hp' I hi.inside) (hG.2.mono (scale_mono hl hdb.le)) loc with
    | intro j hj =>
    exact Exists.intro j (And.intro hj.1 (hj.2.mono hc'))

theorem uniform {S : NilData} {k : Nat} {e : Real}
    (he : 0 < e) (h : StepEstimate S k e) (hm : large X, Major X) :
    forall s, s < k -> Uniform S k s e := by
  intro s
  induction s with
  | zero => exact fun _ => base S k he hm
  | succ s ih =>
    intro hs
    cases ih (by omega) with | intro b hb =>
    cases h b hb.1 with | intro a ha =>
    refine Exists.intro a (And.intro ha.1 ?_)
    filter_upwards [hb.2, ha.2.2, log_large 1] with X hq ht hl
    intro I hi j hj hd
    by_cases hjs : j <= s
    next => exact hq I hi j hjs (hd.mono (scale_mono hl ha.2.1.le))
    next =>
      cases ht I hi j (by omega) (by omega) hd with | intro i hi' =>
      exact hq I hi i (by omega) hi'.2

theorem from_major_at {S : NilData} {k : Nat} {e : Real} (hk : 2 <= k)
    (he : 0 < e) (he' : e < 3/16) (h : InputsAt S k (e/2))
    (hm : large X, Major X) : Teravainen.CutoffAt k e :=
  cutoff_of_quiet hk he he' h.inverse
    (uniform (by linarith : 0 < e/2) (step (by linarith) h hm) hm (k-1) (by omega))

theorem from_major (S : NilData) (h : Inputs S) (hm : large X, Major X) :
    Teravainen.MaximalCutoff := by
  intro k hk e he he'
  exact from_major_at hk he he' (h k hk _ (by linarith) (by linarith)) hm

end TeraPrimes
