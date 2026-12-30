import RowProducts.Scores
import RowProducts.Estimates
import RowProducts.Blocks
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

namespace RowProducts

noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]

local instance pairOrder : LinearOrder (I × I) :=
  LinearOrder.lift' (fun e : I × I => (toLex e : Lex (I × I))) toLex.injective

abbrev Estimates (I : Type*) := I → I → I → ℝ

def candidates (i : I) : Finset (I × I) :=
  univ.filter fun e => i ≠ e.1 ∧ i ≠ e.2 ∧ e.1 < e.2

private def orderedCandidates (i : I) : List (I × I) :=
  List.ofFn ((candidates i).orderEmbOfFin rfl)

private theorem orderedCandidates_toFinset (i : I) :
    (orderedCandidates i).toFinset = candidates i := by
  ext e
  rw [List.mem_toFinset, orderedCandidates, List.mem_ofFn', range_orderEmbOfFin]
  rfl

def selectedPairs (i : I) (s : ℕ) (E : Estimates I) : Finset (I × I) :=
  greedyPack (fun e : I × I => group E s e.1 e.2) (orderedCandidates i)

def accurate (H : Matrix I I ℚ) (i : I) (s : ℕ) (E : Estimates I) : Prop :=
  ∀ a b, i ≠ a → i ≠ b → a ≠ b →
    ∀ k, |E a b k - realCoeff H i a b k| ≤ 1 / (16 * (s : ℝ))

def sparse (H : Matrix I I ℚ) (s : ℕ) : Prop :=
  ∀ i a b, i ≠ a → i ≠ b → a ≠ b → SmallTail (realCoeff H i a b) s

theorem candidate_card (i : I) :
    (candidates i).card = (Fintype.card I - 1).choose 2 := by
  let S := univ.erase i
  have h : candidates i = (S ×ˢ S).filter (fun p => p.1 < p.2) := by
    ext e
    simp [candidates, S, ne_comm, and_assoc]
  rw [h, card_product_filter_lt]
  simp [S, card_erase_of_mem]

theorem selected_subset (i : I) (s : ℕ) (E : Estimates I) :
    selectedPairs i s E ⊆ candidates i := by
  have h := (greedy_pack_properties (fun e : I × I => group E s e.1 e.2)
    (orderedCandidates i) (fun e _ => ⟨e.1, mem_insert_self _ _⟩)).1
  simpa only [selectedPairs, orderedCandidates_toFinset] using h

theorem selected_groups {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (hn : 4 ≤ Fintype.card I) (i : I) (s : ℕ) (hs : 0 < s) (E : Estimates I)
    (ht : sparse H s) (he : accurate H i s E) :
    (↑(selectedPairs i s E) : Set (I × I)).Pairwise
      (fun e f => Disjoint (group E s e.1 e.2) (group E s f.1 f.2)) ∧
      (Fintype.card I : ℝ) / (64 * (s : ℝ)^2) ≤ (selectedPairs i s E).card := by
  have hg := greedy_row_groups hH i s hs E (ht i) he
    (orderedCandidates i) (orderedCandidates_toFinset i)
  refine ⟨hg.1, ?_⟩
  let n : ℝ := Fintype.card I
  let r : ℝ := (selectedPairs i s E).card
  have hnum : (candidates i).card ≤ (selectedPairs i s E).card * (4*s) *
      (3 * Fintype.card I * s) := hg.2
  have hc : ((candidates i).card : ℝ) ≤ r * (4 * (s : ℝ)) * (3 * n * (s : ℝ)) := by
    dsimp [r, n]
    exact_mod_cast hnum
  have hc2 : 2 * ((candidates i).card : ℝ) = (n - 1) * (n - 2) := by
    have h : 2 * (candidates i).card =
        (Fintype.card I - 1) * (Fintype.card I - 1 - 1) := by
      rw [candidate_card, Nat.two_mul_choose_two]
    have h1 : 1 ≤ Fintype.card I := by omega
    have h2 : 1 ≤ Fintype.card I - 1 := by omega
    have hh := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hh
    dsimp [n]
    linarith
  have h4 : 4 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hpoly : 3 * n^2 ≤ 8 * ((n - 1) * (n - 2)) := by
    nlinarith [sq_nonneg (n - 4)]
  have hnpos : 0 < n := by linarith
  have hsreal : 0 < (s : ℝ) := by exact_mod_cast hs
  change n / (64 * (s : ℝ)^2) ≤ r
  apply (div_le_iff₀ (by positivity)).2
  apply (le_of_mul_le_mul_right _ hnpos)
  nlinarith

def selectAt (i : I) (s : ℕ) (E : Estimates I) (q : Fin (selectedPairs i s E).card) : I × I :=
  (selectedPairs i s E).orderEmbOfFin rfl q

theorem selectAt_mem (i : I) (s : ℕ) (E : Estimates I) (q : Fin (selectedPairs i s E).card) :
    selectAt i s E q ∈ selectedPairs i s E := orderEmbOfFin_mem _ _ _

theorem selectAt_injective (i : I) (s : ℕ) (E : Estimates I) :
    Function.Injective (selectAt i s E) := (orderEmbOfFin _ _).injective

def blockIndex (N m : ℕ) (b : Fin (N / m)) (k : Fin m) : Fin N :=
  Fin.castLE (Nat.div_mul_le_self N m) (finProdFinEquiv (b,k))

theorem blockIndex_injective (N m : ℕ) :
    Function.Injective (fun q : Fin (N / m) × Fin m => blockIndex N m q.1 q.2) :=
  Fin.castLE_injective _ |>.comp finProdFinEquiv.injective

def selectedScore (c : Channel) (i : I) (s : ℕ) (E : Estimates I) (z : I → ℝ)
    (q : Fin (selectedPairs i s E).card) : ℝ :=
  let e := selectAt i s E q
  z e.1 * z e.2 * (∑ k ∈ retained (E e.1 e.2) s, truncate (E e.1 e.2) s k * z k) /
    (c.p * c.ρ)^3

def decodeColumnEntry (c : Channel) (i : I) (s : ℕ) (E : Estimates I) (z : I → ℝ) : ℝ :=
  blockVote (fun b : Fin ((selectedPairs i s E).card / blockSize c) =>
    ∑ k : Fin (blockSize c), selectedScore c i s E z (blockIndex _ _ b k))

def decode (c : Channel) (s : ℕ) (Z : Observations I) (i j : I) : ℝ :=
  decodeColumnEntry c i s (fun a b k => estimate c Z i a b k j) (fun k => Z k j)

private theorem truncate_zero_of_not_mem (E : I → ℝ) (s : ℕ) {k : I}
    (h : k ∉ retained E s) : truncate E s k = 0 := by simp [truncate, h]

private theorem sum_retain_truncate (E : I → ℝ) (s : ℕ) (f : I → ℝ → ℝ)
    (hf : ∀ k, f k 0 = 0) :
    ∑ k ∈ retained E s, f k (truncate E s k) = ∑ k, f k (truncate E s k) := by
  apply sum_subset (subset_univ _)
  intro k _ hk
  rw [truncate_zero_of_not_mem E s hk, hf]

private theorem coeff_norm_bounds {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (i a b j : I) (w : I → ℝ)
    (hw : ∑ k, |w k - realCoeff H i a b k| ≤ 5 / 16) :
    (∑ k, w k^2) ≤ (21 / 16)^2 ∧
      (∑ k, w k * realEntry H k j)^2 ≤ (21 / 16)^2 := by
  let t := realCoeff H i a b
  let d (k : I) := w k - t k
  have ht : ∑ k, (t k)^2 = 1 := by
    dsimp [t, realCoeff]
    exact_mod_cast coeff_square_sum hH i a b
  have htab (k : I) : |t k| ≤ 1 := by
    have hl : (t k)^2 ≤ ∑ l, (t l)^2 :=
      single_le_sum (fun l _ => sq_nonneg (t l)) (mem_univ k)
    rw [ht] at hl
    nlinarith [sq_abs (t k), abs_nonneg (t k)]
  have hdn : ∑ k, |d k| ≤ (5 : ℝ) / 16 := hw
  have hd2 := sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset I))
    (f := fun k => |d k|) (fun k _ => abs_nonneg _)
  have hd2' : (∑ k, (d k)^2) ≤ (5 / 16)^2 := by
    simp only [sq_abs] at hd2
    exact hd2.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hdn 2)
  have htd : ∑ k, t k * d k ≤ 5 / 16 := calc
    _ ≤ ∑ k, |d k| := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ |t k * d k| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (htab k)
    _ ≤ _ := hdn
  constructor
  · have heq : ∑ k, w k ^ 2 = (∑ k, (t k)^2) + 2 * (∑ k, t k * d k) + ∑ k, (d k)^2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by dsimp [d]; ring
    rw [heq, ht]
    linarith
  · let x := ∑ k, w k * realEntry H k j
    let y := realEntry H i j * realEntry H a j * realEntry H b j
    have hy : |y| = 1 := by simp [y, abs_mul, abs_realEntry hH]
    have hd : |x - y| ≤ 5 / 16 := calc
      _ = |∑ k, d k * realEntry H k j| := by
        simp [x, y, d, t, sub_mul, sum_sub_distrib, real_triple_expansion hH]
      _ ≤ ∑ k, |d k * realEntry H k j| := abs_sum_le_sum_abs ..
      _ ≤ _ := by simpa [abs_mul, abs_realEntry hH] using hdn
    have habs : |x| ≤ (21 : ℝ) / 16 := by
      calc
        _ = |(x - y) + y| := by rw [sub_add_cancel]
        _ ≤ |x - y| + |y| := abs_add_le _ _
        _ ≤ _ := by linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private theorem realEntry_sign {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (i j : I) : realEntry H i j = 1 ∨ realEntry H i j = -1 := by
  rcases hH.2.1 i j with h | h
  · left
    simp [realEntry, h]
  · right
    simp [realEntry, h]

theorem selected_score_bounds (c : Channel) {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (i j : I) (s : ℕ) (hs : 0 < s)
    (E : Estimates I) (ht : sparse H s) (he : accurate H i s E)
    (q : Fin (selectedPairs i s E).card) :
    let Y (v : Column I) := realEntry H i j *
      selectedScore c i s E (fun k => cellValue (realEntry H k j) (v k)) q
    ((11 : ℝ) / 16 ≤ ∫ v, Y v ∂columnLaw c) ∧
      (∫ v, Y v ^ 2 ∂columnLaw c) < 2 / (c.p ^ 3 * c.ρ ^ 6) := by
  let e := selectAt i s E q
  let a := e.1
  let b := e.2
  let R := retained (E a b) s
  let w := truncate (E a b) s
  let x (k : I) := realEntry H k j
  have hmem := selected_subset i s E (selectAt_mem i s E q)
  have hpairs : i ≠ a ∧ i ≠ b ∧ a < b := (mem_filter.mp hmem).2
  obtain ⟨hia, hib, hab⟩ := hpairs
  have herr := he a b hia hib hab.ne
  have hl1 : ∑ k, |w k - realCoeff H i a b k| ≤ 5 / 16 :=
    (threshold_bounds hs (ht i a b hia hib hab.ne) herr).2
  have hnoret (k : I) (hk : k = i ∨ k = a ∨ k = b) : k ∉ R := by
    intro hr
    have hlow := (mem_filter.mp hr).2
    have hup := herr k
    rw [realCoeff_zero_of_repeat hH hia hib hab.ne hk, sub_zero] at hup
    have hso : 0 < (s : ℝ) := by exact_mod_cast hs
    have hpos : 0 < (1 : ℝ) / (16 * (s : ℝ)) := by positivity
    have hh : (1 : ℝ) / (8 * (s : ℝ)) = 2 * (1 / (16 * (s : ℝ))) := by ring
    linarith
  have hscore := score_moments c x w a b R hab.ne (hnoret a (Or.inr (Or.inl rfl)))
    (hnoret b (Or.inr (Or.inr rfl))) (fun k => sq_realEntry hH k j)
  have hsum : ∑ k ∈ R, w k * x k = ∑ k, w k * x k :=
    sum_retain_truncate (E a b) s (fun k t => t * x k) (fun _ => zero_mul _)
  have hsq : ∑ k ∈ R, w k^2 = ∑ k, w k^2 :=
    sum_retain_truncate (E a b) s (fun _ t => t^2) (fun _ => by norm_num)
  have hnorm := coeff_norm_bounds hH i a b j w hl1
  rw [hsum, hsq] at hscore
  constructor
  · change _ ≤ ∫ v, x i * columnScore c x w a b R v ∂columnLaw c
    rw [integral_const_mul, hscore.1]
    exact sign_margin hH i a b j w hl1
  · change (∫ v, (x i * columnScore c x w a b R v)^2 ∂columnLaw c) < _
    simp only [mul_pow, show x i ^ 2 = 1 from sq_realEntry hH i j, one_mul]
    rw [hscore.2]
    exact decoder_second_moment_bound c.p_pos c.p_le_one c.rho_pos c.rho_le_one
      hnorm.1 hnorm.2

/-- The probability bound for the actual vote once the estimates are fixed and accurate. -/
theorem fixed_column_failure (c : Channel) {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (hn : 4 ≤ Fintype.card I)
    (i j : I) (s : ℕ) (hs : 0 < s) (E : Estimates I)
    (ht : sparse H s) (he : accurate H i s E) :
    (columnLaw c) {v : Column I | decodeColumnEntry c i s E
      (fun k => cellValue (realEntry H k j) (v k)) ≠ realEntry H i j}
      ≤ (1 / 2 : ℝ≥0∞)^((selectedPairs i s E).card / blockSize c) := by
  let N := (selectedPairs i s E).card
  let m := blockSize c
  let B := N / m
  let x (k : I) := realEntry H k j
  let e (q : Fin N) := selectAt i s E q
  let a (q : Fin N) := (e q).1
  let b (q : Fin N) := (e q).2
  let R (q : Fin N) := retained (E (a q) (b q)) s
  let w (q : Fin N) := truncate (E (a q) (b q)) s
  let Y (q : Fin N) (v : Column I) := x i * columnScore c x (w q) (a q) (b q) (R q) v
  have hd : Pairwise fun q r => Disjoint (insert (a q) (insert (b q) (R q)))
      (insert (a r) (insert (b r) (R r))) := fun q r hqr =>
    (selected_groups hH hn i s hs E ht he).1 (selectAt_mem i s E q)
      (selectAt_mem i s E r) (fun h => hqr (selectAt_injective i s E h))
  have hYind : iIndepFun Y (columnLaw c) :=
    (independent_scores c x w a b R hd).comp (fun _ y => x i * y)
      (fun _ => measurable_const.mul measurable_id)
  have hp := c.p_pos
  have hr := c.rho_pos
  have hbound := bad_majority_probability (μ := columnLaw c) (Y := Y)
    (u := c.p ^ 3 * c.ρ ^ 6) (by positivity) (Nat.le_ceil _) hYind
    (blockIndex N m) (blockIndex_injective N m)
    (fun b k => (selected_score_bounds c hH i j s hs E ht he (blockIndex N m b k)).1)
    (fun b k => (selected_score_bounds c hH i j s hs E ht he (blockIndex N m b k)).2.le)
  refine (measure_mono ?_).trans hbound
  intro v hv
  let V (b : Fin B) := ∑ k : Fin m,
    selectedScore c i s E (fun k => cellValue (x k) (v k)) (blockIndex N m b k)
  have hx := realEntry_sign hH i j
  have hvote : blockVote V ≠ x i := hv
  have hbad := vote_failure_implies_bad_majority V hx hvote
  have heq (b : Fin B) : x i * V b = ∑ k, Y (blockIndex N m b k) v := by
    rw [mul_sum]
    rfl
  change B ≤ 2 * (univ.filter fun b => x i * V b ≤ 0).card at hbad
  change B ≤ 2 * (univ.filter fun b => (∑ k, Y (blockIndex N m b k) v) ≤ 0).card
  simpa only [heq] using hbad

end

end RowProducts
