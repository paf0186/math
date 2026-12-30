import ListRepair.Listing
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset
open scoped InnerProductSpace

namespace ListRepair.Nested

noncomputable section

abbrev RowSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

def rowVector {n : ℕ} (x : Fin n → Bool) : RowSpace n :=
  WithLp.toLp 2 (fun j => (signEntry (x j) : ℝ))

@[simp] theorem rowVector_apply {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    rowVector x j = (signEntry (x j) : ℝ) := rfl

theorem rowVector_eval_injective {n : ℕ} (x y : Fin n → Bool) (j : Fin n)
    (h : rowVector x j = rowVector y j) : x j = y j := by
  apply signEntry_injective
  simp only [rowVector_apply] at h
  exact_mod_cast h

theorem row_inner {n : ℕ} {H : Fin n → Fin n → Bool}
    (hH : ButsonTowers.IsHadamard (completionMatrix H)) (i j : Fin n) :
    ⟪rowVector (H i), rowVector (H j)⟫_ℝ = if i = j then (n : ℝ) else 0 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) hH.2.2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, order,
    Fintype.card_fin, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    completionMatrix] at h
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, rowVector_apply]
  split_ifs at h ⊢ with hij <;> exact_mod_cast h

def differenceSpace {n : ℕ} (S A : Finset (Fin n)) (H : Fin n → Fin n → Bool) :
    Submodule ℝ (RowSpace n) where
  carrier := {v | (∀ j ∉ S, v j = 0) ∧ (∀ i ∈ A, ⟪rowVector (H i), v⟫_ℝ = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hxo⟩ ⟨hy, hyo⟩
    exact ⟨fun j hj => by simp [hx j hj, hy j hj],
      fun i hi => by simp [inner_add_right, hxo i hi, hyo i hi]⟩
  smul_mem' := by
    rintro a x ⟨hx, hxo⟩
    exact ⟨fun j hj => by simp [hx j hj],
      fun i hi => by simp [inner_smul_right, hxo i hi]⟩

@[simp] theorem mem_differenceSpace {n : ℕ} {S A : Finset (Fin n)}
    {H : Fin n → Fin n → Bool} {v : RowSpace n} :
    v ∈ differenceSpace S A H ↔
      (∀ j ∉ S, v j = 0) ∧ (∀ i ∈ A, ⟪rowVector (H i), v⟫_ℝ = 0) := Iff.rfl

theorem differenceSpace_congr {n : ℕ} {S A : Finset (Fin n)}
    {H K : Fin n → Fin n → Bool} (h : ∀ i ∈ A, H i = K i) :
    differenceSpace S A H = differenceSpace S A K := by
  ext v
  simp only [mem_differenceSpace]
  exact ⟨fun hv => ⟨hv.1, fun i hi => by simpa [← h i hi] using hv.2 i hi⟩,
    fun hv => ⟨hv.1, fun i hi => by simpa [h i hi] using hv.2 i hi⟩⟩

theorem differenceSpace_mono {n : ℕ} {S A A' : Finset (Fin n)}
    {H : Fin n → Fin n → Bool} (h : A ⊆ A') :
    differenceSpace S A' H ≤ differenceSpace S A H :=
  fun _ hv => ⟨hv.1, fun i hi => hv.2 i (h hi)⟩

/-- The difference space has a set of pivot coordinates no larger than its dimension. -/
theorem exists_pivotCoordinates {n : ℕ} (V : Submodule ℝ (RowSpace n)) :
    ∃ J : Finset (Fin n), J.card ≤ Module.finrank ℝ V ∧
      ∀ v ∈ V, (∀ j ∈ J, v j = 0) → v = 0 := by
  classical
  generalize hk : Module.finrank ℝ V = k
  induction k using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    by_cases hV : V = ⊥
    · subst V
      exact ⟨∅, by simp, fun _ hv _ => by simpa using hv⟩
    obtain ⟨v, hv, hv0⟩ := V.ne_bot_iff.mp hV
    have hj : ∃ j, v j ≠ 0 := by
      by_contra! h
      apply hv0
      ext j
      simpa using h j
    obtain ⟨j, hj⟩ := hj
    let W := V ⊓ (innerₛₗ ℝ (EuclideanSpace.single j 1 : RowSpace n)).ker
    have hlt : W < V := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      have hm : v ∈ W := heq ▸ hv
      apply hj
      have hzero := (Submodule.mem_inf.mp hm).2
      simpa [LinearMap.mem_ker, EuclideanSpace.inner_single_left] using hzero
    have hdim : Module.finrank ℝ W < k := hk ▸ Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨J, hJ, hzero⟩ := ih _ hdim W rfl
    refine ⟨insert j J, ?_, fun w hw hwJ => ?_⟩
    · have := Finset.card_insert_le j J
      omega
    apply hzero w ⟨hw, ?_⟩ (fun j' hj' => hwJ j' (mem_insert_of_mem hj'))
    simpa [LinearMap.mem_ker, EuclideanSpace.inner_single_left] using
      hwJ j (mem_insert_self j J)

/-- Any family of sign rows whose pairwise differences lie in the same space
is determined by its signs at the pivot coordinates. -/
theorem rowTrials_card_le {n : ℕ} (V : Submodule ℝ (RowSpace n))
    (L : Finset (Fin n → Bool))
    (hL : ∀ x ∈ L, ∀ y ∈ L, rowVector x - rowVector y ∈ V) :
    L.card ≤ 2 ^ Module.finrank ℝ V := by
  classical
  obtain ⟨J, hJ, hpivot⟩ := exists_pivotCoordinates V
  let restrict (x : Fin n → Bool) (j : J) := x j
  have hinj : Set.InjOn restrict L := by
    intro x hx y hy he
    have hz : rowVector x - rowVector y = 0 := by
      apply hpivot _ (hL x hx y hy)
      intro j hj
      have hxy : x j = y j := congrFun he ⟨j, hj⟩
      simp [hxy]
    exact funext fun j => rowVector_eval_injective x y j (congrFun
      (congrArg WithLp.ofLp (sub_eq_zero.mp hz)) j)
  calc
    L.card = (L.image restrict).card := (card_image_of_injOn hinj).symm
    _ ≤ 2 ^ J.card := by simpa [Fintype.card_fun] using card_le_univ (L.image restrict)
    _ ≤ 2 ^ Module.finrank ℝ V := Nat.pow_le_pow_right (by decide) hJ

/-- The complement of the accepted rows has squared projection at each
coordinate at most the fraction of rows that are still unfinished. -/
theorem differenceSpace_dim_le {n : ℕ} (hn : 0 < n) (S A : Finset (Fin n))
    {H : Fin n → Fin n → Bool}
    (hA : ∀ i ∈ A, ∀ j ∈ A,
      ⟪rowVector (H i), rowVector (H j)⟫_ℝ = if i = j then (n : ℝ) else 0) :
    Module.finrank ℝ (differenceSpace S A H) * n ≤ S.card * (n - A.card) := by
  classical
  let V := differenceSpace S A H
  let b := stdOrthonormalBasis ℝ V
  let k := Module.finrank ℝ V
  let u (a : Fin k) : RowSpace n := (b a : V)
  let c : ℝ := Real.sqrt n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : c ^ 2 = n := Real.sq_sqrt hn'.le
  have hc0 : c ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  let r (i : A) : RowSpace n := c⁻¹ • rowVector (H i)
  let rows : Fin k ⊕ A → RowSpace n := Sum.elim u r
  have hon : Orthonormal ℝ rows := by
    rw [orthonormal_iff_ite]
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        simpa [rows, u, k] using (orthonormal_iff_ite.mp b.orthonormal x y)
      | inr y =>
        have hz := (mem_differenceSpace.mp (b x).property).2 y y.property
        change ⟪((b x : V) : RowSpace n), c⁻¹ • rowVector (H y)⟫_ℝ = 0
        rw [inner_smul_right, real_inner_comm (rowVector (H y)) _, hz, mul_zero]
    | inr x =>
      cases y with
      | inl y =>
        have hz := (mem_differenceSpace.mp (b y).property).2 x x.property
        simp [rows, u, r, real_inner_smul_left, hz]
      | inr y =>
        have hxy : (x.val = y.val) ↔ x = y := Subtype.coe_injective.eq_iff
        simp only [rows, Sum.elim_inr, Sum.inr.injEq, r, real_inner_smul_left,
          inner_smul_right, hA x x.property y y.property, hxy]
        split_ifs with h
        · rw [← hc]
          field_simp
        · simp
  have hu (a : Fin k) : ∑ j ∈ S, (u a j) ^ 2 = 1 := by
    have hz (j : Fin n) (hj : j ∉ S) : u a j = 0 :=
      (mem_differenceSpace.mp (b a).property).1 j hj
    have hnorm : ‖u a‖ = 1 := b.orthonormal.1 a
    have hsum : (∑ j ∈ S, (u a j) ^ 2) = ∑ j : Fin n, (u a j) ^ 2 :=
      sum_subset (subset_univ S) (fun j _ hj => by simp [hz j hj])
    rw [hsum, ← EuclideanSpace.real_norm_sq_eq, hnorm, one_pow]
  have hr (i : A) (j : Fin n) : (r i j) ^ 2 = 1 / n := by
    have hsign : ((signEntry (H i j) : ℝ)) ^ 2 = 1 := by
      cases H i j <;> norm_num [signEntry]
    change (c⁻¹ * (signEntry (H i j) : ℝ)) ^ 2 = 1 / n
    rw [mul_pow, hsign, mul_one, inv_pow, hc, one_div]
  have hbessel (j : Fin n) : ∑ a : Fin k, (u a j) ^ 2 ≤ (n - A.card : ℝ) / n := by
    let e := EuclideanSpace.single j (1 : ℝ)
    have h := hon.sum_inner_products_le (s := univ) e
    have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 j
    simp only [Fintype.sum_sum_type, rows, Sum.elim_inl, Sum.elim_inr, e,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, Real.norm_eq_abs,
      sq_abs, hr, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at h
    rw [he, one_pow] at h
    calc
      _ ≤ 1 - A.card * (1 / (n : ℝ)) := by linarith
      _ = _ := by field_simp
  have hcard : A.card ≤ n := by simpa using card_le_univ A
  have h : (k : ℝ) ≤ S.card * ((n - A.card : ℝ) / n) := calc
    _ = ∑ a : Fin k, ∑ j ∈ S, (u a j) ^ 2 := by simp [hu]
    _ = ∑ j ∈ S, ∑ a : Fin k, (u a j) ^ 2 := sum_comm
    _ ≤ _ := by simpa [nsmul_eq_mul] using sum_le_sum (fun j (_ : j ∈ S) => hbessel j)
  rw [← mul_div_assoc, le_div_iff₀ hn'] at h
  exact_mod_cast h

end

end ListRepair.Nested
