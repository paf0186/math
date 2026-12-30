import ButsonTowers.ScalarFrame
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace RowProducts

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev order (I : Type*) [Fintype I] : ℚ := Fintype.card I

def coeff (H : Matrix I I ℚ) (i a b k : I) : ℚ :=
  (∑ j, H i j * H a j * H b j * H k j) / order I

theorem coeff_swap_middle (H : Matrix I I ℚ) (i a b k : I) :
    coeff H i a b k = coeff H i a k b := by
  simp only [coeff]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem coeff_swap_first (H : Matrix I I ℚ) (i a b k : I) :
    coeff H i a b k = coeff H a i b k := by
  simp only [coeff]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem coeff_swap_second (H : Matrix I I ℚ) (i a b k : I) :
    coeff H i a b k = coeff H i b a k := by
  simp only [coeff]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

variable {H : Matrix I I ℚ}

theorem sign_sq (h : ButsonTowers.IsHadamard H) (i j : I) :
    H i j * H i j = 1 := by
  rcases h.2.1 i j with h | h <;> rw [h] <;> norm_num

theorem row_dot (h : ButsonTowers.IsHadamard H) (i k : I) :
    (∑ j, H i j * H k j) = if i = k then order I else 0 := by
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, mul_ite] using
    congrArg (fun R : Matrix I I ℚ => R i k) h.2.2

theorem col_gram (h : ButsonTowers.IsHadamard H) :
    H.transpose * H = order I • (1 : Matrix I I ℚ) := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  have hr : H * ((order I)⁻¹ • H.transpose) = 1 := by
    rw [Matrix.mul_smul, h.2.2, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hc := mul_eq_one_comm.mp hr
  rw [Matrix.smul_mul] at hc
  calc
    H.transpose * H = order I • ((order I)⁻¹ • (H.transpose * H)) := by
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    _ = _ := by rw [hc]

theorem col_dot (h : ButsonTowers.IsHadamard H) (j l : I) :
    (∑ k, H k j * H k l) = if j = l then order I else 0 := by
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, mul_ite] using
    congrArg (fun R : Matrix I I ℚ => R j l) (col_gram h)

theorem coeff_repeated (h : ButsonTowers.IsHadamard H) (i b k : I) :
    coeff H i i b k = if b = k then 1 else 0 := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  simp only [coeff, sign_sq h, one_mul, row_dot h]
  split_ifs <;> simp [hn]

theorem expansion (h : ButsonTowers.IsHadamard H) (x : I → ℚ) (j : I) :
    ∑ k, ((∑ l, x l * H k l) / order I) * H k j = x j := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, col_dot h, mul_ite, mul_zero]
  simp [hn]

theorem triple_expansion (h : ButsonTowers.IsHadamard H) (i a b j : I) :
    ∑ k, coeff H i a b k * H k j = H i j * H a j * H b j :=
  expansion h (fun l => H i l * H a l * H b l) j

theorem coeff_square_sum (h : ButsonTowers.IsHadamard H) (i a b : I) :
    ∑ k, (coeff H i a b k)^2 = 1 := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  calc
    ∑ k, (coeff H i a b k)^2 =
        (∑ k, ∑ j, (H i j * H a j * H b j) * (coeff H i a b k * H k j)) /
          order I := by
      rw [sum_div]
      apply sum_congr rfl
      intro k _
      rw [pow_two]
      conv_lhs => arg 1; unfold coeff
      rw [div_mul_eq_mul_div, sum_mul]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    _ = 1 := by
      rw [sum_comm]
      simp_rw [← mul_sum, triple_expansion h]
      have hs (j : I) : (H i j * H a j * H b j) * (H i j * H a j * H b j) = 1 := by
        calc
          _ = (H i j * H i j) * (H a j * H a j) * (H b j * H b j) := by ring
          _ = 1 := by simp [sign_sq h]
      simp [hs, hn]

noncomputable section

def retained (e : I → ℝ) (s : ℕ) : Finset I :=
  univ.filter (fun k => 1 / (8 * (s : ℝ)) ≤ |e k|)

def truncate (e : I → ℝ) (s : ℕ) (k : I) : ℝ :=
  if k ∈ retained e s then e k else 0

def SmallTail (t : I → ℝ) (s : ℕ) : Prop :=
  ∃ S : Finset I, S.card ≤ s ∧ ∑ k ∈ univ \ S, |t k| ≤ 1 / 16

private theorem abs_le_abs_add_error (x y : ℝ) :
    |x| ≤ |y| + |x - y| := by
  calc
    |x| = |y + (x - y)| := by ring_nf
    _ ≤ _ := abs_add_le ..

theorem threshold_bounds {t e : I → ℝ} {s : ℕ} (hs : 0 < s)
    (ht : SmallTail t s) (he : ∀ k, |e k - t k| ≤ 1 / (16 * (s : ℝ))) :
    (retained e s).card ≤ 2 * s ∧ ∑ k, |truncate e s k - t k| ≤ 5 / 16 := by
  obtain ⟨S, hS, htail⟩ := ht
  let U := retained e s
  have hsReal : (0 : ℝ) < s := by exact_mod_cast hs
  let δ : ℝ := 1 / (16 * (s : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hn : (s : ℝ) ≠ 0 := ne_of_gt hsReal
  have hmul : (s : ℝ) * δ = 1 / 16 := by dsimp [δ]; field_simp
  have hth : 1 / (8 * (s : ℝ)) = 2 * δ := by dsimp [δ]; ring
  have hlarge : ∀ k ∈ U, δ ≤ |t k| := by
    intro k hk
    have hk' : 2 * δ ≤ |e k| := by simpa [U, retained, hth] using hk
    linarith [abs_le_abs_add_error (e k) (t k), he k]
  have htailcard : (U \ S).card ≤ s := by
    have hb : ((U \ S).card : ℝ) * δ ≤ 1 / 16 := by
      calc
        _ = ∑ _k ∈ U \ S, δ := by simp
        _ ≤ ∑ k ∈ U \ S, |t k| :=
          sum_le_sum fun k hk => hlarge k (mem_sdiff.mp hk).1
        _ ≤ ∑ k ∈ univ \ S, |t k| :=
          sum_le_sum_of_subset_of_nonneg (by
            intro k hk
            simp only [mem_sdiff, mem_univ, true_and]
            exact (mem_sdiff.mp hk).2) (fun k _ _ => abs_nonneg (t k))
        _ ≤ _ := htail
    rw [← hmul] at hb
    exact_mod_cast (le_of_mul_le_mul_right hb hδ)
  have hScard : (S.card : ℝ) ≤ s := by exact_mod_cast hS
  have hUScard : ((U \ S).card : ℝ) ≤ s := by exact_mod_cast htailcard
  constructor
  · change U.card ≤ _
    have hinter := card_le_card (inter_subset_right (s₁ := U) (s₂ := S))
    have hsplit := card_sdiff_add_card_inter U S
    omega
  · have hinside : ∀ k ∈ S, |truncate e s k - t k| ≤ 3 * δ := by
      intro k _
      by_cases hk : k ∈ U
      · rw [truncate, ite_eq_left (show k ∈ retained e s from hk)]
        linarith [he k]
      · have hk' : |e k| < 2 * δ := by
          simpa [U, retained, hth, not_le] using hk
        rw [truncate, ite_eq_right (show k ∉ retained e s from hk), zero_sub, abs_neg]
        have herr := he k
        rw [abs_sub_comm] at herr
        linarith [abs_le_abs_add_error (t k) (e k)]
    have houtside : ∀ k ∈ univ \ S,
        |truncate e s k - t k| ≤ |t k| + (if k ∈ U \ S then δ else 0) := by
      intro k hk
      by_cases hku : k ∈ U
      · rw [truncate, ite_eq_left (show k ∈ retained e s from hku), ite_eq_left (mem_sdiff.mpr ⟨hku, (mem_sdiff.mp hk).2⟩)]
        linarith [he k, abs_nonneg (t k)]
      · rw [truncate, ite_eq_right (show k ∉ retained e s from hku), ite_eq_right (fun h => hku (mem_sdiff.mp h).1)]
        simp
    have hi : ∑ k ∈ S, |truncate e s k - t k| ≤ 3 / 16 := by
      calc
        _ ≤ ∑ _k ∈ S, 3 * δ := sum_le_sum hinside
        _ = (S.card : ℝ) * (3 * δ) := by simp
        _ ≤ (s : ℝ) * (3 * δ) := by gcongr
        _ = _ := by linear_combination 3 * hmul
    have ho : ∑ k ∈ univ \ S, |truncate e s k - t k| ≤ 2 / 16 := by
      have hf : ∑ k ∈ univ \ S, (if k ∈ U \ S then δ else 0) =
          ((U \ S).card : ℝ) * δ := by
        rw [← sum_filter]
        have hfilter : ((univ \ S).filter fun k => k ∈ U \ S) = U \ S := by
          ext k
          simp only [mem_filter, mem_sdiff, mem_univ, true_and]
          tauto
        rw [hfilter]
        simp
      calc
        _ ≤ ∑ k ∈ univ \ S, (|t k| + if k ∈ U \ S then δ else 0) :=
          sum_le_sum houtside
        _ ≤ _ := by
          rw [sum_add_distrib, hf]
          have hd := mul_le_mul_of_nonneg_right hUScard (le_of_lt hδ)
          linarith
    rw [← sum_sdiff (subset_univ S)]
    linarith

abbrev realEntry (H : Matrix I I ℚ) (i j : I) : ℝ := H i j

abbrev realCoeff (H : Matrix I I ℚ) (i a b k : I) : ℝ := coeff H i a b k

theorem real_triple_expansion (h : ButsonTowers.IsHadamard H) (i a b j : I) :
    ∑ k, realCoeff H i a b k * realEntry H k j =
      realEntry H i j * realEntry H a j * realEntry H b j := by
  exact_mod_cast triple_expansion h i a b j

theorem sign_margin (h : ButsonTowers.IsHadamard H) (i a b j : I) (w : I → ℝ)
    (hw : ∑ k, |w k - realCoeff H i a b k| ≤ 5 / 16) :
    11 / 16 ≤ realEntry H i j *
      (realEntry H a j * realEntry H b j * ∑ k, w k * realEntry H k j) := by
  let z := ∑ k, w k * realEntry H k j
  let x := realEntry H i j * realEntry H a j * realEntry H b j
  have hsign (k : I) : realEntry H k j = 1 ∨ realEntry H k j = -1 := by
    rcases h.2.1 k j with he | he
    · left
      change ((H k j : ℚ) : ℝ) = 1
      exact_mod_cast he
    · right
      change ((H k j : ℚ) : ℝ) = -1
      exact_mod_cast he
  have hsq (k : I) : realEntry H k j * realEntry H k j = 1 := by
    exact_mod_cast sign_sq h k j
  have hx : x * x = 1 := by
    calc
      _ = (realEntry H i j * realEntry H i j) * (realEntry H a j * realEntry H a j) *
          (realEntry H b j * realEntry H b j) := by dsimp [x]; ring
      _ = _ := by simp [hsq]
  have hsignAbs (k : I) : |realEntry H k j| = 1 := by
    rcases hsign k with hk | hk <;> simp [hk]
  have hs : |x| = 1 := by simp [x, abs_mul, hsignAbs]
  have hd : |z - x| ≤ 5 / 16 := by
    calc
      _ = |∑ k, (w k - realCoeff H i a b k) * realEntry H k j| := by
        simp [z, x, sub_mul, sum_sub_distrib, real_triple_expansion h]
      _ ≤ ∑ k, |(w k - realCoeff H i a b k) * realEntry H k j| := abs_sum_le_sum_abs ..
      _ = ∑ k, |w k - realCoeff H i a b k| := by simp [abs_mul, hsignAbs]
      _ ≤ _ := hw
  have he : |x * z - 1| ≤ 5 / 16 := by
    rw [← hx, ← mul_sub, abs_mul, hs, one_mul]
    exact hd
  have hm := (abs_le.mp he).1
  change 11 / 16 ≤ realEntry H i j * (realEntry H a j * realEntry H b j * z)
  rw [← mul_assoc, ← mul_assoc]
  change 11 / 16 ≤ x * z
  linarith

section Packing

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def vertexDegree (F : Finset E) (group : E → Finset V) (v : V) : ℕ :=
  (F.filter fun e => v ∈ group e).card

theorem maximal_pack_card (F G : Finset E) (group : E → Finset V) (b d : ℕ)
    (hsub : G ⊆ F)
    (hmax : ∀ e ∈ F, ∃ f ∈ G, ∃ v ∈ group e, v ∈ group f)
    (hb : ∀ e ∈ F, (group e).card ≤ b)
    (hd : ∀ v, vertexDegree F group v ≤ d) :
    F.card ≤ G.card * b * d := by
  let cover := G.biUnion group
  have hcover : F ⊆ cover.biUnion (fun v => F.filter (fun e => v ∈ group e)) := by
    intro e he
    obtain ⟨f, hf, v, hvg, hvf⟩ := hmax e he
    exact mem_biUnion.mpr ⟨v, mem_biUnion.mpr ⟨f,hf,hvf⟩, mem_filter.mpr ⟨he,hvg⟩⟩
  calc
    F.card ≤ (cover.biUnion fun v => F.filter (fun e => v ∈ group e)).card :=
      card_le_card hcover
    _ ≤ cover.card * d := card_biUnion_le_card_mul _ _ _ (fun v _ => hd v)
    _ ≤ G.card * b * d :=
      Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ _ (fun e he => hb e (hsub he)))

def greedyPack (group : E → Finset V) : List E → Finset E
  | [] => ∅
  | e :: rest =>
    let G := greedyPack group rest
    if Disjoint (group e) (G.biUnion group) then insert e G else G

theorem greedy_pack_properties (group : E → Finset V) (L : List E)
    (hne : ∀ e ∈ L, (group e).Nonempty) :
    let G := greedyPack group L
    G ⊆ L.toFinset ∧
      (↑G : Set E).Pairwise (fun e f => Disjoint (group e) (group f)) ∧
      ∀ e ∈ L.toFinset, ∃ f ∈ G, ∃ v ∈ group e, v ∈ group f := by
  induction L with
  | nil => simp [greedyPack]
  | cons e rest ih =>
    let G := greedyPack group rest
    obtain ⟨hsub,hdis,hcov⟩ := ih (fun f hf => hne f (List.mem_cons_of_mem e hf))
    have hkeep : G ⊆ insert e rest.toFinset :=
      fun _ hf => mem_insert_of_mem (hsub hf)
    dsimp only [greedyPack]
    simp only [List.toFinset_cons]
    by_cases hd : Disjoint (group e) ((greedyPack group rest).biUnion group)
    · rw [ite_eq_left hd]
      refine ⟨insert_subset (mem_insert_self _ _) hkeep, ?_, ?_⟩
      · simp only [coe_insert]
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with ha | ha
        · subst a
          have hb' : b ∈ G := (Set.mem_insert_iff.mp hb).resolve_left hab.symm
          exact Finset.disjoint_left.mpr fun v hv hwb =>
            Finset.disjoint_left.mp hd hv (mem_biUnion.mpr ⟨b,hb',hwb⟩)
        · rcases Set.mem_insert_iff.mp hb with hb | hb
          · subst b
            exact (Finset.disjoint_left.mpr fun v hv hva =>
              Finset.disjoint_left.mp hd hv (mem_biUnion.mpr ⟨a,ha,hva⟩)).symm
          · exact hdis ha hb hab
      · intro f hf
        rcases mem_insert.mp hf with hf | hf
        · subst f
          obtain ⟨v,hv⟩ := hne e (List.mem_cons_self)
          exact ⟨e, mem_insert_self _ _, v, hv, hv⟩
        · obtain ⟨a,ha,v,hv,hva⟩ := hcov f hf
          exact ⟨a, mem_insert_of_mem ha, v, hv, hva⟩
    · rw [ite_eq_right hd]
      refine ⟨hkeep, hdis, ?_⟩
      intro f hf
      rcases mem_insert.mp hf with hf | hf
      · subst f
        obtain ⟨v,hv,hmem⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨a,ha,hva⟩ := mem_biUnion.mp hmem
        exact ⟨a,ha,v,hv,hva⟩
      · exact hcov f hf

end Packing


theorem large_coeff_card {t : I → ℝ} {s : ℕ} (hs : 0 < s) (ht : SmallTail t s) :
    (univ.filter fun k => 1 / (16 * (s : ℝ)) ≤ |t k|).card ≤ 2 * s := by
  obtain ⟨S, hS, htail⟩ := ht
  let U : Finset I := univ.filter fun k => 1 / (16 * (s : ℝ)) ≤ |t k|
  let δ : ℝ := 1 / (16 * (s : ℝ))
  have hsReal : (0 : ℝ) < s := by exact_mod_cast hs
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hsδ : (s : ℝ) * δ = 1 / 16 := by
    dsimp [δ]
    field_simp
  have hc : ((U \ S).card : ℝ) * δ ≤ (s : ℝ) * δ := by
    rw [hsδ]
    calc
      _ = ∑ _k ∈ U \ S, δ := by simp
      _ ≤ ∑ k ∈ U \ S, |t k| := sum_le_sum fun k hk =>
        (mem_filter.mp (mem_sdiff.mp hk).1).2
      _ ≤ ∑ k ∈ univ \ S, |t k| := sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hk).2⟩)
        (fun k _ _ => abs_nonneg (t k))
      _ ≤ _ := htail
  have hcs : (U \ S).card ≤ s := by
    exact_mod_cast (le_of_mul_le_mul_right hc hd)
  have hci : (U ∩ S).card ≤ S.card := card_le_card inter_subset_right
  have hsplit := card_sdiff_add_card_inter U S
  change U.card ≤ _
  omega

def group (estimate : I → I → I → ℝ) (s : ℕ) (a b : I) : Finset I :=
  insert a (insert b (retained (estimate a b) s))

set_option linter.unusedSectionVars false in
theorem packed_row_groups [LinearOrder I] {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (i : I)
    (s : ℕ) (hs : 0 < s) (estimate : I → I → I → ℝ)
    (ht : ∀ a b, i ≠ a → i ≠ b → a ≠ b → SmallTail (realCoeff H i a b) s)
    (he : ∀ a b, i ≠ a → i ≠ b → a ≠ b →
      ∀ k, |estimate a b k - realCoeff H i a b k| ≤ 1 / (16 * (s : ℝ))) :
    let F : Finset (I × I) := univ.filter fun e => i ≠ e.1 ∧ i ≠ e.2 ∧ e.1 < e.2
    let g (e : I × I) := group estimate s e.1 e.2
    ∀ G ⊆ F, (∀ e ∈ F, ∃ f ∈ G, ∃ v ∈ g e, v ∈ g f) →
      F.card ≤ G.card * (4 * s) * (3 * Fintype.card I * s) := by
  classical
  dsimp only
  intro G hsub hmax
  let F : Finset (I × I) := univ.filter fun e => i ≠ e.1 ∧ i ≠ e.2 ∧ e.1 < e.2
  let g (e : I × I) := group estimate s e.1 e.2
  have hF (e : I × I) (h : e ∈ F) :
      i ≠ e.1 ∧ i ≠ e.2 ∧ e.1 ≠ e.2 := by
    obtain ⟨h1,h2,h3⟩ := (mem_filter.mp h).2
    exact ⟨h1,h2,ne_of_lt h3⟩
  have hsizei (e : I × I) (heF : e ∈ F) : (g e).card ≤ 4*s := by
    obtain ⟨h1,h2,h3⟩ := hF e heF
    have hr := (threshold_bounds hs (ht e.1 e.2 h1 h2 h3) (he e.1 e.2 h1 h2 h3)).1
    have hcard := card_insert_le (s := insert e.2 (retained (estimate e.1 e.2) s)) e.1
    have hcard' := card_insert_le (s := retained (estimate e.1 e.2) s) e.2
    change (insert e.1 (insert e.2 (retained (estimate e.1 e.2) s))).card ≤ _
    omega
  have hd (k : I) : vertexDegree F g k ≤ 3 * Fintype.card I * s := by
    let U := (univ : Finset I).image (fun a => if a < k then (a,k) else (k,a))
    let D (a : I) := if i = a ∨ i = k ∨ a = k then ∅ else
      (univ.filter fun b => 1 / (16 * (s : ℝ)) ≤ |realCoeff H i a k b|).image
        (fun b => (a,b))
    have hcov : F.filter (fun e => k ∈ g e) ⊆ U ∪ univ.biUnion D := by
      intro e mem
      obtain ⟨heF, hm⟩ := mem_filter.mp mem
      obtain ⟨h1,h2,h3⟩ := hF e heF
      have hm' : k = e.1 ∨ k = e.2 ∨ k ∈ retained (estimate e.1 e.2) s := by
        simpa [g,group] using hm
      have hlt := ((mem_filter.mp heF).2).2.2
      have hleft (hk : k = e.1) : e ∈ U := by
        apply mem_image.mpr
        have hh : ¬ e.2 < k := by rw [hk]; exact not_lt_of_ge hlt.le
        exact ⟨e.2, mem_univ _, by rw [ite_eq_right hh, hk]⟩
      have hright (hk : k = e.2) : e ∈ U := by
        apply mem_image.mpr
        have hh : e.1 < k := by rwa [hk]
        exact ⟨e.1, mem_univ _, by rw [ite_eq_left hh, hk]⟩
      rcases hm' with hh | hh | hh
      · exact mem_union_left _ (hleft hh)
      · exact mem_union_left _ (hright hh)
      · by_cases hki : i = k
        · subst k
          have hswap : coeff H i e.1 e.2 i = coeff H i i e.1 e.2 := by
            rw [coeff_swap_middle H i e.1 e.2 i, coeff_swap_second H i e.1 i e.2]
          have hrep := he e.1 e.2 h1 h2 h3 i
          simp only [realCoeff, hswap, coeff_repeated hH, ite_eq_right h3, Rat.cast_zero, sub_zero] at hrep
          have hc := (mem_filter.mp hh).2
          have hhpos : 0 < (1 : ℝ) / (16 * (s : ℝ)) := by positivity
          have hdouble : (1 : ℝ) / (8 * (s : ℝ)) = 2 * (1 / (16 * (s : ℝ))) := by ring
          linarith
        · by_cases hak : e.1 = k
          · exact mem_union_left _ (hleft hak.symm)
          · have hc := (mem_filter.mp hh).2
            have htrue := abs_le_abs_add_error (estimate e.1 e.2 k) (realCoeff H i e.1 e.2 k)
            have hdouble : (1 : ℝ) / (8 * (s : ℝ)) = 2 * (1 / (16 * (s : ℝ))) := by ring
            refine mem_union_right _ (mem_biUnion.mpr ⟨e.1,mem_univ _,?_⟩)
            simp only [D,h1,hki,hak,or_self,ite_false]
            refine mem_image.mpr ⟨e.2,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.eta e⟩
            simp only [realCoeff, ← coeff_swap_middle H i e.1 e.2 k]
            linarith [he e.1 e.2 h1 h2 h3 k]
    have hdD (a : I) : (D a).card ≤ 2 * s := by
      by_cases h : i = a ∨ i = k ∨ a = k
      · simp [D,h]
      · simp only [not_or] at h
        simp only [D,h.1,h.2.1,h.2.2,or_self,ite_false]
        exact card_image_le.trans (large_coeff_card hs (ht a k h.1 h.2.1 h.2.2))
    have h1 : U.card ≤ Fintype.card I := card_image_le.trans_eq card_univ
    have h3 : ((univ : Finset I).biUnion D).card ≤ Fintype.card I * (2*s) := by
      simpa using card_biUnion_le_card_mul univ D (2*s) (fun a _ => hdD a)
    have h4 := card_union_le U (univ.biUnion D)
    have hcount := card_le_card hcov
    unfold vertexDegree
    calc
      _ ≤ Fintype.card I + Fintype.card I * (2*s) := by omega
      _ ≤ Fintype.card I * s + Fintype.card I * (2*s) := by
        have hh : Fintype.card I ≤ Fintype.card I * s := by
          simpa using Nat.mul_le_mul_left (Fintype.card I) hs
        omega
      _ = _ := by ring
  exact maximal_pack_card F G g (4*s) (3 * Fintype.card I * s) hsub hmax hsizei hd

set_option linter.unusedSectionVars false in
theorem greedy_row_groups [LinearOrder I] {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (i : I)
    (s : ℕ) (hs : 0 < s) (estimate : I → I → I → ℝ)
    (ht : ∀ a b, i ≠ a → i ≠ b → a ≠ b → SmallTail (realCoeff H i a b) s)
    (he : ∀ a b, i ≠ a → i ≠ b → a ≠ b →
      ∀ k, |estimate a b k - realCoeff H i a b k| ≤ 1 / (16 * (s : ℝ))) :
    let F : Finset (I × I) := univ.filter fun e => i ≠ e.1 ∧ i ≠ e.2 ∧ e.1 < e.2
    let g (e : I × I) := group estimate s e.1 e.2
    ∀ L : List (I × I), L.toFinset = F →
      (↑(greedyPack g L) : Set (I × I)).Pairwise (fun a b => Disjoint (g a) (g b)) ∧
      F.card ≤ (greedyPack g L).card * (4 * s) * (3 * Fintype.card I * s) := by
  dsimp only
  intro L hL
  let g (e : I × I) := group estimate s e.1 e.2
  have hne : ∀ e ∈ L, (g e).Nonempty := fun e _ => ⟨e.1, mem_insert_self _ _⟩
  obtain ⟨hsub,hdis,hcov⟩ := greedy_pack_properties g L hne
  rw [hL] at hsub hcov
  exact ⟨hdis, packed_row_groups hH i s hs estimate ht he _ hsub hcov⟩

end

end RowProducts
