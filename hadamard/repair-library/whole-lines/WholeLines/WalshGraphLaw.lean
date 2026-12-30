import WholeLines.WalshGraphLimits
import WholeLines.WalshMarks
import WholeLines.WalshRemoval
import WholeLines.SignLines

/-! The ordered incidence law for the graph of lost closed Walsh lines. -/

open Classical Finset Filter Topology Identification
noncomputable section
namespace WholeLines

section Finite

variable {k l a b : ℕ}

private abbrev V := Labels k l
private abbrev Families (k l a : ℕ) := Fin a → Finset (Labels k l)
private abbrev Triples (k l a : ℕ) := Fin a → PlaneData (Labels k l)

private def incidence (F : Fin a → Fin b → Bool) (Q : Families k l a) (P : Families k l b) :
    Prop :=
  ∀ i j, GraphEdge (walsh k l) (Q i) (P j) ↔ F i j = true

private def orderSum (r : ℕ) (w : Finset (@V k l) → Families k l a → ℝ) : ℝ :=
  ∑ R ∈ univ.powersetCard r, ∑ Q, if removalFamily R Q then w R Q else 0

/-- The count of ordered disjoint complete families with the given incidences. -/
def walshOrderedIncidenceCount (k l r c : ℕ) (F : Fin a → Fin b → Bool) : ℝ :=
  ∑ R ∈ (univ : Finset (Labels k l)).powersetCard r,
    ∑ Q : Fin a → Finset (Labels k l), if removalFamily R Q then
      ∑ C ∈ (univ : Finset (Labels k l)).powersetCard c,
        ∑ P : Fin b → Finset (Labels k l), if removalFamily C P then
          Draw.ind (∀ i j, GraphEdge (walsh k l) (Q i) (P j) ↔ F i j = true)
        else 0
    else 0

/-- The mass for the specified ordered incidence matrix, counting only disjoint complete
families on each axis. Each order has weight one over the two permutation counts. -/
def walshOrderedIncidenceMass (k l r c : ℕ) (F : Fin a → Fin b → Bool) : ℝ :=
  walshOrderedIncidenceCount k l r c F /
    ((Fintype.card (Labels k l)).choose r * ((Fintype.card (Labels k l)).choose c : ℝ) *
      a.factorial * b.factorial)

private def insertionGood (S : Finset (@V k l)) (D : Triples k l a) : Prop :=
  ¬ removalBad S D ∧ lostWalsh S = ∅

private def insertionSum (r : ℕ) (w : Finset (@V k l) → Families k l a → ℝ) : ℝ :=
  ∑ S ∈ univ.powersetCard (r-4*a), ∑ D,
    if ¬ removalBad S D ∧ lostWalsh S = ∅ then
      w (removalUnion S D) (fun i => planeSupport (D i)) else 0

private theorem insertionSum_eq {r : ℕ} (hr : 4*a ≤ r)
    (w : Finset (@V k l) → Families k l a → ℝ) :
    insertionSum r w = 24^a * orderSum r w :=
  removal_weighted_count hr w

private theorem orderSum_const_mul (r : ℕ) (z : ℝ)
    (w : Finset (@V k l) → Families k l a → ℝ) :
    orderSum r (fun R Q => z * w R Q) = z * orderSum r w := by
  unfold orderSum
  simp only [mul_sum]
  refine sum_congr rfl fun R _ => sum_congr rfl fun Q _ => ?_
  by_cases h : removalFamily R Q <;> simp [h]

private theorem orderSum_eq_zero {r : ℕ} (h : r < 4*a)
    (w : Finset (@V k l) → Families k l a → ℝ) :
    orderSum r w = 0 := by
  unfold orderSum
  refine sum_eq_zero fun R hR => sum_eq_zero fun Q _ => ite_eq_right ?_
  intro hQ
  have hc := removalFamily_card_ge hQ
  rw [(mem_powersetCard.mp hR).2] at hc
  omega

private abbrev Sets (k l s : ℕ) :=
  {S : Finset (Labels k l) // S ∈ (univ : Finset (Labels k l)).powersetCard s}

private abbrev Experiment (k l r c a b : ℕ) :=
  (Sets k l (r-4*a) × Sets k l (c-4*b)) × (Triples k l a × Triples k l b)

private def avoidance (r c : ℕ) (x : Sets k l (r-4*a) × Sets k l (c-4*b)) : Prop :=
  lostWalsh x.1.val = ∅ ∧ lostWalsh x.2.val = ∅

private def insertionMass (r c : ℕ) (F : Fin a → Fin b → Bool) : ℝ :=
  Draw.prob (fun X : Experiment k l r c a b =>
    insertionGood X.1.1.val X.2.1 ∧ insertionGood X.1.2.val X.2.2 ∧
      walshMarkEvent F X.2.1 X.2.2)

private theorem insertion_mass_eq {r c : ℕ} (hr : r ≤ Fintype.card (@V k l))
    (hc : c ≤ Fintype.card (@V k l)) (F : Fin a → Fin b → Bool) :
    walshOrderedIncidenceMass k l r c F =
      walshInsertionFactor (Fintype.card (@V k l)) r a *
      walshInsertionFactor (Fintype.card (@V k l)) c b * insertionMass (k := k) (l := l) r c F := by
  by_cases hra : 4*a ≤ r
  · by_cases hcb : 4*b ≤ c
    · have hcount :
          insertionSum r (fun _ Q => insertionSum c (fun _ P =>
            Draw.ind (incidence (k := k) (l := l) F Q P))) =
            24^a * (24^b * walshOrderedIncidenceCount k l r c F) := by
        rw [insertionSum_eq hra]
        simp_rw [insertionSum_eq hcb]
        rw [orderSum_const_mul]
        rfl
      have hmark (S T : Finset (@V k l)) (D : Triples k l a) (E : Triples k l b) :
          Draw.ind (insertionGood S D ∧ insertionGood T E ∧ walshMarkEvent F D E) =
            if insertionGood S D then if insertionGood T E then
              Draw.ind (incidence F (fun i => planeSupport (D i))
                (fun i => planeSupport (E i))) else 0 else 0 := by
        by_cases hS : insertionGood S D <;> by_cases hT : insertionGood T E
        · simp only [hS, hT, ite_true, true_and]
          congr 1
          exact propext (walshMarkEvent_iff_graphEdge F D E
            (fun i => removalBad_free_genuine hS.1 i)
            (fun j => removalBad_free_genuine hT.1 j))
        all_goals simp [Draw.ind, hS, hT]
      let n := Fintype.card (@V k l)
      have hplane : Fintype.card (PlaneData (@V k l)) = n^3 := by
        rw [show Fintype.card (PlaneData (@V k l)) =
          n * Fintype.card (Fin 2 → @V k l) from Fintype.card_prod _ _]
        rw [Fintype.card_fun, Fintype.card_fin]
        change n * n^2 = n^3
        ring
      have hcard (m : ℕ) : Fintype.card (Triples k l m) = n^(3*m) := by
        change Fintype.card (Fin m → PlaneData (@V k l)) = _
        rw [Fintype.card_fun, Fintype.card_fin, hplane, pow_mul]
      have hsums :
          (∑ X : Experiment k l r c a b, Draw.ind
            (insertionGood X.1.1.val X.2.1 ∧ insertionGood X.1.2.val X.2.2 ∧
              walshMarkEvent F X.2.1 X.2.2)) =
          insertionSum r (fun _ Q => insertionSum c (fun _ P =>
            Draw.ind (incidence (k := k) (l := l) F Q P))) := by
        simp only [Experiment, Fintype.sum_prod_type, hmark]
        unfold insertionSum
        apply Eq.trans _ (sum_coe_sort _ _)
        apply sum_congr rfl
        intro S _
        rw [sum_comm]
        apply sum_congr rfl
        intro D _
        simp only [insertionGood]
        by_cases hS : ¬ removalBad S.val D ∧ lostWalsh S.val = ∅
        · simp only [hS, not_false_eq_true, and_self, ite_true]
          let w (T : Finset (@V k l)) : ℝ :=
            ∑ E : Triples k l b, if ¬ removalBad T E ∧ lostWalsh T = ∅ then
              Draw.ind (incidence F (fun i => planeSupport (D i))
                (fun j => planeSupport (E j))) else 0
          refine Eq.trans ?_ (sum_coe_sort ((univ : Finset (@V k l)).powersetCard (c-4*b)) w)
          refine sum_congr rfl fun T _ => sum_congr rfl fun E _ => ?_
          by_cases hT : ¬ removalBad T.val E ∧ lostWalsh T.val = ∅
          · exact (ite_eq_left hT).trans (ite_eq_left hT).symm
          · exact (ite_eq_right hT).trans (ite_eq_right hT).symm
        · simp [hS]
      have hdenom : Fintype.card (Experiment k l r c a b) =
          n.choose (r-4*a) * n.choose (c-4*b) * (n^(3*a) * n^(3*b)) := by
        simp only [Experiment, Fintype.card_prod, hcard]
        have hs (s : ℕ) : Fintype.card (Sets k l s) = n.choose s := by
          simp only [Sets, Fintype.card_coe, card_powersetCard, card_univ, n]
        rw [hs, hs]
      have hpos : 0 < (n : ℝ) := by positivity
      have hrc : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
      have hcc : 0 < (n.choose c : ℝ) := by exact_mod_cast Nat.choose_pos hc
      have hr' : 0 < (n.choose (r-4*a) : ℝ) := by
        exact_mod_cast Nat.choose_pos ((Nat.sub_le r _).trans hr)
      have hc' : 0 < (n.choose (c-4*b) : ℝ) := by
        exact_mod_cast Nat.choose_pos ((Nat.sub_le c _).trans hc)
      rw [walshOrderedIncidenceMass, insertionMass, Draw.prob, hsums, hcount, hdenom,
        walsh_insertion_factor_eq_choose hr hra, walsh_insertion_factor_eq_choose hc hcb]
      push_cast
      dsimp only [n] at *
      field_simp
      <;> ring
    · rw [walshOrderedIncidenceMass, walsh_insertion_factor_eq_zero (not_le.mp hcb), mul_zero, zero_mul]
      change orderSum r (fun _ Q => orderSum c (fun _ P => Draw.ind
        (incidence (k := k) (l := l) F Q P))) / _ = _
      simp only [orderSum_eq_zero (not_le.mp hcb)]
      simp [orderSum]
  · rw [walshOrderedIncidenceMass, walsh_insertion_factor_eq_zero (not_le.mp hra), zero_mul, zero_mul]
    change orderSum r (fun _ Q => orderSum c (fun _ P => Draw.ind
      (incidence (k := k) (l := l) F Q P))) / _ = _
    simp [orderSum_eq_zero (not_le.mp hra)]

private theorem prob_prod_average {A B : Type*} [Fintype A] [Fintype B] (P : A × B → Prop) :
    Draw.prob P = (∑ x, Draw.prob (fun y => P (x,y))) / Fintype.card A := by
  simp only [Draw.prob, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div]
  rw [mul_comm]

private theorem prob_prod_and {A B : Type*} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    Draw.prob (fun x : A × B => P x.1 ∧ Q x.2) = Draw.prob P * Draw.prob Q := by
  rw [prob_prod_average]
  have h (x : A) : Draw.prob (fun y : B => P x ∧ Q y) = Draw.ind (P x) * Draw.prob Q := by
    by_cases hx : P x <;> simp [Draw.prob, Draw.ind, hx]
  simp_rw [h, ← sum_mul]
  rw [show Draw.prob P = (∑ x, Draw.ind (P x)) / Fintype.card A from rfl, div_mul_eq_mul_div]

private theorem prob_prod_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (P : A → Prop) :
    Draw.prob (fun x : A × B => P x.1) = Draw.prob P := by
  simpa only [and_true, Draw.prob_true, mul_one] using prob_prod_and P (fun _ : B => True)

private theorem prob_prod_snd {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (P : B → Prop) :
    Draw.prob (fun x : A × B => P x.2) = Draw.prob P := by
  simpa only [true_and, Draw.prob_true, one_mul] using prob_prod_and (fun _ : A => True) P

private theorem free_iff_lostWalsh_eq_empty (S : Finset (@V k l)) :
    Draw.free (closedSets (walsh k l)) S ↔ lostWalsh S = ∅ := by
  simp [lostWalsh, Draw.free, Finset.filter_eq_empty_iff]

private theorem prob_avoidance (r c : ℕ) :
    Draw.prob (avoidance (k := k) (l := l) (a := a) (b := b) r c) =
      Draw.uniform (r-4*a) (Draw.free (closedSets (walsh k l))) *
        Draw.uniform (c-4*b) (Draw.free (closedSets (walsh k l))) := by
  unfold avoidance
  rw [prob_prod_and (fun S : Sets k l (r-4*a) => lostWalsh S.val = ∅)
    (fun S : Sets k l (c-4*b) => lostWalsh S.val = ∅)]
  have h (s : ℕ) :
      Draw.prob (fun S : Sets k l s => lostWalsh S.val = ∅) =
      Draw.uniform s (Draw.free (closedSets (walsh k l))) := by
    simp only [Draw.prob, Sets, Fintype.card_coe, card_powersetCard, card_univ, Draw.uniform]
    congr 1
    refine (sum_coe_sort ((univ : Finset (@V k l)).powersetCard s)
      (fun S => Draw.ind (lostWalsh S = ∅))).trans ?_
    simp only [Draw.ind, ← free_iff_lostWalsh_eq_empty, sum_boole]
  rw [h, h]

private def markProbability (k l : ℕ) (F : Fin a → Fin b → Bool) : ℝ :=
  Draw.prob (fun p : Triples k l a × Triples k l b => walshMarkEvent F p.1 p.2)

private def remainderMass (k l r c : ℕ) (F : Fin a → Fin b → Bool) : ℝ :=
  Draw.uniform (r-4*a) (Draw.free (closedSets (walsh k l))) *
    Draw.uniform (c-4*b) (Draw.free (closedSets (walsh k l))) * markProbability k l F

private def removalConstant (a : ℕ) : ℝ :=
  (4*(a : ℝ)) * ((4*(a : ℝ)+1)^3 + (4*(a : ℝ)+1))

private def removalError (n r a : ℕ) : ℝ :=
  removalConstant a * (((r-4*a : ℕ) : ℝ)+1)^3 / n

private theorem insertion_mass_error (r c : ℕ) (F : Fin a → Fin b → Bool) :
    |insertionMass (k := k) (l := l) r c F - remainderMass k l r c F| ≤
      removalError (Fintype.card (@V k l)) r a + removalError (Fintype.card (@V k l)) c b := by
  let E := Experiment k l r c a b
  let Base : E → Prop := fun X => avoidance r c X.1 ∧ walshMarkEvent F X.2.1 X.2.2
  let Good : E → Prop := fun X => ¬ removalBad X.1.1.val X.2.1 ∧ ¬ removalBad X.1.2.val X.2.2
  have hb : Draw.prob Base = remainderMass k l r c F := by
    unfold Base remainderMass markProbability
    rw [prob_prod_and (avoidance r c) (fun Y : Triples k l a × Triples k l b =>
      walshMarkEvent F Y.1 Y.2), prob_avoidance]
  have hg : Draw.prob (fun X => Base X ∧ Good X) = insertionMass (k := k) (l := l) r c F := by
    unfold insertionMass
    congr 1
    funext X
    unfold Base Good avoidance insertionGood
    apply propext
    tauto
  rw [← hb, Draw.split Base Good, hg, sub_add_eq_sub_sub, sub_self, zero_sub,
    abs_neg, abs_of_nonneg (Draw.nonneg _)]
  refine (Draw.mono (Q := fun X : E => ¬ Good X) (fun _ h => h.2)).trans ?_
  rw [prob_prod_average]
  let err := removalError (Fintype.card (@V k l)) r a + removalError (Fintype.card (@V k l)) c b
  calc
    _ ≤ (∑ _X : Sets k l (r-4*a) × Sets k l (c-4*b), err) /
        Fintype.card (Sets k l (r-4*a) × Sets k l (c-4*b)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro X _
      have hu := Draw.union_le
        (fun Y : Triples k l a × Triples k l b => ¬ Good (X,Y))
        (univ : Finset Bool)
        (fun q Y => if q then removalBad X.1.val Y.1 else removalBad X.2.val Y.2) (by
          intro Y hY
          rcases not_and_or.mp hY with h | h
          · exact ⟨true, mem_univ _, by simpa using h⟩
          · exact ⟨false, mem_univ _, by simpa using h⟩)
      have h₁ := removal_bad_le (a := a) (S := X.1.val)
      have h₂ := removal_bad_le (a := b) (S := X.2.val)
      have hr' := (mem_powersetCard.mp X.1.property).2
      have hc' := (mem_powersetCard.mp X.2.property).2
      rw [hr'] at h₁
      rw [hc'] at h₂
      have hu' : Draw.prob (fun Y => ¬ Good (X,Y)) ≤
          Draw.prob (removalBad (a := a) X.1.val) + Draw.prob (removalBad (a := b) X.2.val) := by
        simpa [Fintype.sum_bool, prob_prod_fst, prob_prod_snd, add_comm] using hu
      exact hu'.trans (by simpa [err, removalError, removalConstant] using add_le_add h₁ h₂)
    _ ≤ err := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      by_cases hz : Fintype.card (Sets k l (r-4*a) × Sets k l (c-4*b)) = 0
      · simpa [hz] using (by unfold err removalError removalConstant; positivity : 0 ≤ err)
      · have hnz : (Fintype.card (Sets k l (r-4*a) × Sets k l (c-4*b)) : ℝ) ≠ 0 :=
          by exact_mod_cast hz
        rw [mul_comm, mul_div_cancel_right₀ _ hnz]

end Finite

/-- Fixed ordered incidence masses converge to the two independent Poisson masses
times the independent edge mass. -/
theorem walsh_ordered_incidence_limit {a b : ℕ} (F : Fin a → Fin b → Bool)
    (d e r c : ℕ → ℕ) {x : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop atTop) (hn : ∀ k, (2:ℝ)^(d k + e k) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u))
    (hc : Tendsto (fun k => (c k : ℝ) / x k) atTop (𝓝 v)) :
    Tendsto (fun k => walshOrderedIncidenceMass (d k) (e k) (r k) (c k) F) atTop
      (𝓝 (Real.exp (-(u^4/24) - v^4/24) *
        ((u^4/24)^a / a.factorial) * ((v^4/24)^b / b.factorial) * walshMarkMass F)) := by
  let n k := Fintype.card (Labels (d k) (e k))
  have hn' (k : ℕ) : (n k : ℝ) = (x k)^4 := by
    simp only [n, card_labels, Nat.cast_pow, Nat.cast_ofNat, hn]
  have horder : Tendsto (fun k => (n k : ℝ)) atTop atTop := by
    simpa only [hn', Function.comp_def] using
      (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0) (α := ℝ)).comp hx
  have hmarks : Tendsto (fun k => markProbability (d k) (e k) F) atTop (𝓝 (walshMarkMass F)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (horder.const_div_atTop ((2 : ℝ)^(2*a)))
    exact Eventually.of_forall fun k => by
      simpa only [Real.dist_eq, markProbability, Triples, n] using
        walsh_mark_probability (k := d k) (l := e k) F
  have hremain : Tendsto (fun k => remainderMass (d k) (e k) (r k) (c k) F) atTop
      (𝓝 (Real.exp (-(u^4/24)) * Real.exp (-(v^4/24)) * walshMarkMass F)) :=
    ((walsh_remainder_avoidance_limit d e r (4*a) hx hn hr).mul
      (walsh_remainder_avoidance_limit d e c (4*b) hx hn hc)).mul hmarks
  have herror := (walsh_remainder_error_limit (removalConstant a) (4*a) hx hn' hr).add
    (walsh_remainder_error_limit (removalConstant b) (4*b) hx hn' hc)
  rw [zero_add] at herror
  have hd : Tendsto (fun k => insertionMass (k := d k) (l := e k) (r k) (c k) F -
      remainderMass (d k) (e k) (r k) (c k) F) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ herror
    exact Eventually.of_forall fun k => insertion_mass_error (r k) (c k) F
  have hg : Tendsto (fun k => insertionMass (k := d k) (l := e k) (r k) (c k) F)
      atTop (𝓝 (Real.exp (-(u^4/24)) * Real.exp (-(v^4/24)) * walshMarkMass F)) := by
    simpa only [sub_add_cancel, zero_add] using hd.add hremain
  have hf := ((walsh_insertion_factor_limit a hx hn' hr).mul
    (walsh_insertion_factor_limit b hx hn' hc)).mul hg
  have htarget : Real.exp (-(u^4/24) - v^4/24) = Real.exp (-(u^4/24)) *
      Real.exp (-(v^4/24)) := by rw [sub_eq_add_neg, Real.exp_add]
  have heq : ∀ᶠ k in atTop, walshInsertionFactor (n k) (r k) a *
      walshInsertionFactor (n k) (c k) b * insertionMass (k := d k) (l := e k) (r k) (c k) F =
      walshOrderedIncidenceMass (d k) (e k) (r k) (c k) F := by
    filter_upwards [walsh_eventually_sample_size hx hn' hr,
      walsh_eventually_sample_size hx hn' hc] with k hk hk'
    exact (insertion_mass_eq hk.2 hk'.2 F).symm
  rw [htarget]
  convert hf.congr' heq using 2
  ring

/-- The event discarded by requiring the ordered families to be disjoint has vanishing mass. -/
theorem walsh_graph_overlap_limit (d e r c : ℕ → ℕ)
    {x : ℕ → ℝ} {u v : ℝ} (hx : Tendsto x atTop atTop)
    (hn : ∀ k, (2:ℝ)^(d k + e k) = (x k)^4)
    (hr : Tendsto (fun k => (r k : ℝ) / x k) atTop (𝓝 u))
    (hc : Tendsto (fun k => (c k : ℝ) / x k) atTop (𝓝 v)) :
    Tendsto (fun k => both (r k) (c k) (fun R C =>
      ¬ (LostClosedDisjoint (walsh (d k) (e k)) R ∧
        LostClosedDisjoint (walsh (d k) (e k)).transpose C))) atTop (𝓝 0) := by
  let K := |u| + |v| + 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hu : u < K := by unfold K; linarith [le_abs_self u, abs_nonneg v]
  have hv : v < K := by unfold K; linarith [le_abs_self v, abs_nonneg u]
  have hlim : Tendsto (fun k => (2 * spanConstant K) / Real.sqrt (x k)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hx).const_div_atTop _
  refine squeeze_zero' (Eventually.of_forall fun _ => both_nonneg _ _ _) ?_ hlim
  filter_upwards [hx.eventually (eventually_ge_atTop 12), hx.eventually (eventually_ge_atTop (K+1)),
    hr.eventually (gt_mem_nhds hu), hc.eventually (gt_mem_nhds hv)] with k hk hKk hrk hck
  let H := walsh (d k) (e k)
  have hn' : (Fintype.card (Labels (d k) (e k)) : ℝ) = (x k)^4 := by
    simp only [card_labels, Nat.cast_pow, Nat.cast_ofNat, hn]
  have hxk : 0 < x k := by linarith
  have hr' := ((div_lt_iff₀ hxk).mp hrk).le
  have hc' := ((div_lt_iff₀ hxk).mp hck).le
  have hrow := sign_line_classification_rate (walsh_hadamard (d k) (e k)) hk hKk hK hn' hr' hc'
  have hcol := sign_line_classification_rate (had_transpose (walsh_hadamard (d k) (e k)))
    hk hKk hK hn' hc' hr'
  have he := both_union (r := r k) (c := c k)
    (fun R C => ¬ (LostClosedDisjoint H R ∧ LostClosedDisjoint H.transpose C))
    (fun R C => ¬ (SignLineClassification H R C ∧ LostClosedDisjoint H R))
    (fun R C => ¬ (SignLineClassification H.transpose C R ∧ LostClosedDisjoint H.transpose C))
    (by intro R C _ _; tauto)
  rw [both_transpose (r k) (c k) (fun C R =>
    ¬ (SignLineClassification H.transpose C R ∧ LostClosedDisjoint H.transpose C))] at he
  exact he.trans ((add_le_add hrow hcol).trans_eq (by ring))

end WholeLines
