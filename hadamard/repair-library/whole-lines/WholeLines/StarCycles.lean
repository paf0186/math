import WholeLines.CycleMass

/-! The signed cycle class with one shared label on each opposite pair. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]

abbrev CrossIndex (x y : I) := {a : I // a ≠ x ∧ a ≠ y}

def crossMatrix (H : Matrix I I ℚ) (x y : I) : Matrix (CrossIndex x y) (CrossIndex x y) ℚ :=
  fun a b => correlation H x a.val y b.val

variable {H : Matrix I I ℚ}

theorem cross_matrix_row (h : ButsonTowers.IsHadamard H) {x y : I} (hxy : x ≠ y)
    (a b : CrossIndex x y) :
    ∑ l, crossMatrix H x y a l * crossMatrix H x y b l = if a = b then 1 else 0 := by
  classical
  let f (l : I) := correlation H x a.val y l * correlation H y l x b.val
  have he : ∀ l : CrossIndex x y, crossMatrix H x y a l * crossMatrix H x y b l = f l := by
    intro l
    dsimp [crossMatrix, f]
    rw [correlation_reverse H y l.val x b.val]
  simp_rw [he]
  rw [← sum_subtype (p := fun a : I => a ≠ x ∧ a ≠ y) (univ.filter fun a => a ≠ x ∧ a ≠ y)
    (by simp) f]
  simpa [f, Subtype.ext_iff] using
    cross_star_orthogonality h x y a.val b.val hxy a.property.1.symm a.property.2.symm

theorem cross_matrix_col (h : ButsonTowers.IsHadamard H) {x y : I} (hxy : x ≠ y)
    (a b : CrossIndex x y) :
    ∑ l, crossMatrix H x y l a * crossMatrix H x y l b = if a = b then 1 else 0 := by
  classical
  let f (l : I) := correlation H y a.val x l * correlation H x l y b.val
  have he : ∀ l : CrossIndex x y, crossMatrix H x y l a * crossMatrix H x y l b = f l := by
    intro l
    dsimp [crossMatrix, f]
    rw [correlation_reverse H y a.val x l.val]
  simp_rw [he]
  rw [← sum_subtype (p := fun a : I => a ≠ x ∧ a ≠ y) (univ.filter fun a => a ≠ x ∧ a ≠ y)
    (by simp) f, ← filter_congr (fun l _ => (@and_comm (l ≠ y) (l ≠ x)))]
  simpa [f, Subtype.ext_iff] using
    cross_star_orthogonality h y x a.val b.val hxy.symm a.property.2.symm a.property.1.symm

theorem cross_cycle_abs_le (h : ButsonTowers.IsHadamard H) {x y : I} (hxy : x ≠ y) :
    |∑ a : CrossIndex x y, ∑ b : CrossIndex x y, ∑ c : CrossIndex x y, ∑ d : CrossIndex x y,
      if a ≠ b ∧ c ≠ d then cycle (crossMatrix H x y) a b c d else 0| ≤ order I := by
  classical
  let M := crossMatrix H x y
  rw [overlap_cycle_sum M (cross_matrix_row h hxy) (cross_matrix_col h hxy)]
  have hrow (a : CrossIndex x y) : ∑ c, M a c ^ 2 = 1 := by
    simpa [M, pow_two] using cross_matrix_row h hxy a a
  have hfour (a : CrossIndex x y) : ∑ c, M a c ^ 4 ≤ 1 := by
    rw [← hrow a]
    apply sum_le_sum
    intro c _
    have h₁ : M a c ^ 2 ≤ 1 := hrow a ▸ single_le_sum (fun j _ => sq_nonneg (M a j)) (mem_univ c)
    nlinarith [mul_nonneg (sq_nonneg (M a c)) (sub_nonneg.mpr h₁)]
  have hsum₁ : ∑ a, ∑ c, M a c ^ 4 ≤ order (CrossIndex x y) := by
    simpa using sum_le_sum (fun a (_ : a ∈ (univ : Finset (CrossIndex x y))) => hfour a)
  have hsum₀ : 0 ≤ ∑ a, ∑ c, M a c ^ 4 := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
  have hc : order (CrossIndex x y) ≤ order I := by
    exact_mod_cast (Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : CrossIndex x y → I)))
  rw [abs_of_nonpos (sub_nonpos.mpr hsum₁)]
  linarith

private theorem pair_inter_at (x a b : I) (ha : x ≠ a) (hb : x ≠ b) (hab : a ≠ b) :
    pairLabels (orderedPair x a ha) ∩ pairLabels (orderedPair x b hb) = {x} := by
  ext i
  simp only [ordered_pair_labels, mem_inter, mem_insert, mem_singleton]
  aesop

private theorem pair_at_inj {x a b : I} {ha : x ≠ a} {hb : x ≠ b}
    (he : orderedPair x a ha = orderedPair x b hb) : a = b := by
  have hl := congrArg pairLabels he
  simp only [ordered_pair_labels] at hl
  have hmem : a ∈ ({x,b} : Finset I) := hl ▸ (by simp : a ∈ ({x,a} : Finset I))
  simpa [ha.symm] using hmem

abbrev StarCycleIndex (I : Type*) [Fintype I] [LinearOrder I] :=
  Σ x : I, Σ y : I, (CrossIndex x y × CrossIndex x y) × (CrossIndex x y × CrossIndex x y)

def starCyclePairs (j : StarCycleIndex I) : CycleIndex I :=
  let x := j.1
  let y := j.2.1
  let k := j.2.2
  ((orderedPair x k.1.1.val k.1.1.property.1.symm,
    orderedPair x k.1.2.val k.1.2.property.1.symm),
   (orderedPair y k.2.1.val k.2.1.property.2.symm,
    orderedPair y k.2.2.val k.2.2.property.2.symm))

def starCycleDistinct (j : StarCycleIndex I) : Prop :=
  j.1 ≠ j.2.1 ∧ j.2.2.1.1 ≠ j.2.2.1.2 ∧ j.2.2.2.1 ≠ j.2.2.2.2

private theorem star_cycle_shared (j : StarCycleIndex I) (hj : starCycleDistinct j) :
    pairLabels (starCyclePairs j).1.1 ∩ pairLabels (starCyclePairs j).1.2 = {j.1} ∧
    pairLabels (starCyclePairs j).2.1 ∩ pairLabels (starCyclePairs j).2.2 = {j.2.1} := by
  rcases j with ⟨x,y,⟨a,b⟩,⟨c,d⟩⟩
  exact ⟨pair_inter_at x a.val b.val a.property.1.symm b.property.1.symm
    (Subtype.val_injective.ne hj.2.1), pair_inter_at y c.val d.val c.property.2.symm
    d.property.2.symm (Subtype.val_injective.ne hj.2.2)⟩

private theorem star_cycle_pairs_inj {j k : StarCycleIndex I} (hj : starCycleDistinct j)
    (hk : starCycleDistinct k) (he : starCyclePairs j = starCyclePairs k) : j = k := by
  have hjs := star_cycle_shared j hj
  have hks := star_cycle_shared k hk
  have hx : j.1 = k.1 := by
    rw [he, hks.1] at hjs
    simpa using hjs.1.symm
  have hy : j.2.1 = k.2.1 := by
    rw [he, hks.2] at hjs
    simpa using hjs.2.symm
  rcases j with ⟨x,y,⟨a,b⟩,⟨c,d⟩⟩
  rcases k with ⟨x',y',⟨a',b'⟩,⟨c',d'⟩⟩
  dsimp at hx hy
  subst x' y'
  have ha : a = a' := Subtype.ext (pair_at_inj
    (ha := a.property.1.symm) (hb := a'.property.1.symm) (congrArg (fun j => j.1.1) he))
  have hb : b = b' := Subtype.ext (pair_at_inj
    (ha := b.property.1.symm) (hb := b'.property.1.symm) (congrArg (fun j => j.1.2) he))
  have hc : c = c' := Subtype.ext (pair_at_inj
    (ha := c.property.2.symm) (hb := c'.property.2.symm) (congrArg (fun j => j.2.1) he))
  have hd : d = d' := Subtype.ext (pair_at_inj
    (ha := d.property.2.symm) (hb := d'.property.2.symm) (congrArg (fun j => j.2.2) he))
  subst a' b' c' d'
  rfl

private theorem star_cycle_pairs_surj (h : ButsonTowers.IsHadamard H) (j : CycleIndex I)
    (h₁ : overlap j.1.1 j.1.2 = 1) (h₂ : overlap j.2.1 j.2.2 = 1)
    (hw : cycleWeight H j ≠ 0) :
    ∃ k, starCycleDistinct k ∧ starCyclePairs k = j := by
  rcases j with ⟨⟨A,B⟩,⟨X,Y⟩⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp h₁
  obtain ⟨y,hy⟩ := card_eq_one.mp h₂
  have hx' : x ∈ pairLabels A ∩ pairLabels B := by simp [hx]
  have hy' : y ∈ pairLabels X ∩ pairLabels Y := by simp [hy]
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx'
  obtain ⟨hyX,hyY⟩ := mem_inter.mp hy'
  change centeredGram H A X * centeredGram H B X *
    centeredGram H A Y * centeredGram H B Y ≠ 0 at hw
  have hAX := disjoint_left.mp (centered_gram_disjoint_of_ne_zero h
    (show centeredGram H A X ≠ 0 by aesop))
  have hBX := disjoint_left.mp (centered_gram_disjoint_of_ne_zero h
    (show centeredGram H B X ≠ 0 by aesop))
  have hAY := disjoint_left.mp (centered_gram_disjoint_of_ne_zero h
    (show centeredGram H A Y ≠ 0 by aesop))
  have hxy : x ≠ y := fun e => hAX hxA (e.symm ▸ hyX)
  obtain ⟨a,ha,rfl⟩ := exists_ordered_pair A hxA
  obtain ⟨b,hb,rfl⟩ := exists_ordered_pair B hxB
  obtain ⟨c,hc,rfl⟩ := exists_ordered_pair X hyX
  obtain ⟨d,hd,rfl⟩ := exists_ordered_pair Y hyY
  have hay : a ≠ y := fun e => @hAX a (by simp) (by rw [e]; exact hyX)
  have hby : b ≠ y := fun e => @hBX b (by simp) (by rw [e]; exact hyX)
  have hcx : c ≠ x := fun e => @hAX c (by rw [e]; exact hxA) (by simp)
  have hdx : d ≠ x := fun e => @hAY d (by rw [e]; exact hxA) (by simp)
  let k : StarCycleIndex I := ⟨x,y,
    (⟨a,ha.symm,hay⟩,⟨b,hb.symm,hby⟩),(⟨c,hcx,hc.symm⟩,⟨d,hdx,hd.symm⟩)⟩
  refine ⟨k, ⟨hxy, ?_, ?_⟩, rfl⟩
  · intro e
    have he : a = b := congrArg Subtype.val e
    subst b
    simp at h₁
  · intro e
    have he : c = d := congrArg Subtype.val e
    subst d
    simp at h₂

private theorem cross_entry_eq (x y : I) (hxy : x ≠ y) (a c : CrossIndex x y) :
    centeredGram H (orderedPair x a.val a.property.1.symm) (orderedPair y c.val c.property.2.symm)
      = crossMatrix H x y a c := by
  have he : orderedPair x a.val a.property.1.symm ≠ orderedPair y c.val c.property.2.symm := by
    intro he
    have hl := congrArg pairLabels he
    simp only [ordered_pair_labels] at hl
    have hx : x ∈ ({y,c.val} : Finset I) := hl ▸ (by simp : x ∈ ({x,a.val} : Finset I))
    simp [hxy, c.property.1.symm] at hx
  simp [centeredGram, he, gram_two_ordered_pairs, crossMatrix]

theorem cycle_class_shared_shared_le (h : ButsonTowers.IsHadamard H) :
    |cycleClass H 1 1| ≤ (order I)^3 := by
  classical
  let S := univ.filter (fun j : StarCycleIndex I =>
    starCycleDistinct j ∧ cycleWeight H (starCyclePairs j) ≠ 0)
  let C := univ.filter (fun j : CycleIndex I =>
    (overlap j.1.1 j.1.2 = 1 ∧ overlap j.2.1 j.2.2 = 1) ∧ cycleWeight H j ≠ 0)
  have hsum : ∑ j ∈ S, cycleWeight H (starCyclePairs j) = ∑ j ∈ C, cycleWeight H j := by
    refine sum_bij (fun j _ => starCyclePairs j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
      have hs := star_cycle_shared j hj₁
      refine mem_filter.mpr ⟨mem_univ _, ⟨⟨?_,?_⟩, hj₂⟩⟩
      · simp only [overlap, hs.1, card_singleton]
      · simp only [overlap, hs.2, card_singleton]
    · intro j hj k hk he
      exact star_cycle_pairs_inj (mem_filter.mp hj).2.1 (mem_filter.mp hk).2.1 he
    · intro j hj
      obtain ⟨⟨h₁,h₂⟩,hw⟩ := (mem_filter.mp hj).2
      obtain ⟨k,hk,he⟩ := star_cycle_pairs_surj h j h₁ h₂ hw
      exact ⟨k, by simp [S, hk, he, hw], he⟩
  have hC : ∑ j ∈ C, cycleWeight H j = cycleClass H 1 1 := by
    simp only [C, cycleClass, sum_filter]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  have hS : ∑ j ∈ S, cycleWeight H (starCyclePairs j) =
      ∑ x : I, ∑ y : I, if x ≠ y then
        ∑ a : CrossIndex x y, ∑ b : CrossIndex x y, ∑ c : CrossIndex x y, ∑ d : CrossIndex x y,
          if a ≠ b ∧ c ≠ d then cycle (crossMatrix H x y) a b c d else 0 else 0 := by
    dsimp only [S]
    rw [sum_filter]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, starCycleDistinct]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases hxy : x ≠ y
    · rw [ite_eq_left hxy]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro d _
      have hw : cycleWeight H (starCyclePairs (⟨x,y,((a,b),(c,d))⟩ : StarCycleIndex I)) =
          cycle (crossMatrix H x y) a b c d := by
        simp only [cycleWeight, starCyclePairs, cycle, cross_entry_eq x y hxy]
      rw [hw]
      by_cases hab : a = b <;> by_cases hcd : c = d <;>
        by_cases hzero : cycle (crossMatrix H x y) a b c d = 0 <;> simp [hxy,hab,hcd,hzero]
    · simp [hxy]
  rw [← hC, ← hsum, hS]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : I, ∑ _y : I, order I := by
      apply sum_le_sum
      intro x _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro y _
      split_ifs with hxy
      · exact cross_cycle_abs_le h hxy
      · simp [Nat.cast_nonneg]
    _ = _ := by simp [pow_succ, mul_assoc]

end WholeLines
