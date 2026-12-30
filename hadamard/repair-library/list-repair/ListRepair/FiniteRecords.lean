import ListRepair.Sampling

open scoped BigOperators

namespace ListRepair

noncomputable section

open Classical

/-- The exact uniform average on a finite type. -/
def uniformMean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

theorem uniformMean_one {A : Type*} [Fintype A] [Nonempty A] :
    uniformMean (fun _ : A => (1 : ℝ)) = 1 := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformMean, hc]

theorem uniformMean_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

theorem uniformMean_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    uniformMean (fun a => f a + g a) = uniformMean f + uniformMean g := by
  simp [uniformMean, Finset.sum_add_distrib, add_div]

theorem uniformMean_mul {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    uniformMean (fun a => c * f a) = c * uniformMean f := by
  simp [uniformMean, ← Finset.mul_sum, mul_div_assoc]

theorem uniformMean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    uniformMean (fun a => f (e a)) = uniformMean f := by
  unfold uniformMean
  rw [Fintype.card_congr e, Equiv.sum_comp e]

theorem uniformMean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    uniformMean f = uniformMean (fun a => uniformMean (fun b => f (a, b))) := by
  simp only [uniformMean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div]
  rw [div_div, mul_comm (Fintype.card B : ℝ)]

theorem uniformMean_cons {A : Type*} [Fintype A] (q : ℕ) (f : (Fin (q + 1) → A) → ℝ) :
    uniformMean f = uniformMean (fun a => uniformMean (fun s => f (Fin.cons a s))) := by
  rw [← uniformMean_equiv (Fin.consEquiv (fun _ : Fin (q + 1) => A)) f, uniformMean_prod]
  rfl

/-- Centered sums of independent uniform observations have additive second moments. -/
theorem uniform_sum_moments {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ)
    (hf : uniformMean f = 0) (q : ℕ) :
    uniformMean (fun s : Fin q → A => ∑ k, f (s k)) = 0 ∧
    uniformMean (fun s : Fin q → A => (∑ k, f (s k)) ^ 2) =
      (q : ℝ) * uniformMean (fun a => f a ^ 2) := by
  induction q with
  | zero => simp [uniformMean]
  | succ q ih =>
    have hc (c : ℝ) : uniformMean (fun _ : Fin q → A => c) = c := by
      simpa [uniformMean_one] using (uniformMean_mul (A := Fin q → A) (fun _ => 1) c)
    constructor
    · rw [uniformMean_cons]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, uniformMean_add, ih.1, hc,
        add_zero, hf]
    · rw [uniformMean_cons]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq, uniformMean_add,
        uniformMean_mul, ih.1, ih.2, hc, mul_zero, add_zero]
      have hc' (c : ℝ) : uniformMean (fun _ : A => c) = c := by
        simpa [uniformMean_one] using (uniformMean_mul (A := A) (fun _ => 1) c)
      rw [hc', Nat.cast_succ]
      ring

/-- A finite Chebyshev bound for the inner record, which needs constant length. -/
theorem inner_record_tail {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε) :
    uniformMean (fun s : Fin q → A =>
      if ε ≤ |(∑ k, f (s k)) / q - uniformMean f| then (1 : ℝ) else 0) ≤
      4 / ((q : ℝ) * ε ^ 2) := by
  let u := uniformMean f
  let g (a : A) := f a - u
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hconst (c : ℝ) : uniformMean (fun _ : A => c) = c := by
    simpa [uniformMean_one] using (uniformMean_mul (A := A) (fun _ => 1) c)
  have hg : uniformMean g = 0 := by
    simp [g, u, uniformMean, Finset.sum_sub_distrib,
      nsmul_eq_mul]
    field_simp [ne_of_gt (show (0 : ℝ) < Fintype.card A by exact_mod_cast Fintype.card_pos)]
    ring
  have hu : |u| ≤ 1 := by
    have hhigh := uniformMean_mono (g := fun _ : A => 1) fun a => (abs_le.mp (hf a)).2
    have hlow := uniformMean_mono (f := fun _ : A => -1) fun a => (abs_le.mp (hf a)).1
    rw [uniformMean_one] at hhigh
    rw [hconst] at hlow
    exact abs_le.mpr ⟨hlow, hhigh⟩
  have hvar : uniformMean (fun a => g a ^ 2) ≤ 4 := by
    rw [← hconst 4]
    apply uniformMean_mono
    intro a
    have hb : |g a| ≤ 2 := by
      dsimp [g]
      calc
        |f a - u| ≤ |f a| + |u| := by simpa using abs_sub_le (f a) 0 u
        _ ≤ 2 := by linarith [hf a]
    rw [← sq_abs]
    nlinarith [abs_nonneg (g a)]
  let bad (s : Fin q → A) : ℝ :=
    if ε ≤ |(∑ k, f (s k)) / q - u| then 1 else 0
  have hpoint (s : Fin q → A) :
      ((q : ℝ) * ε) ^ 2 * bad s ≤ (∑ k, g (s k)) ^ 2 := by
    by_cases h : ε ≤ |(∑ k, f (s k)) / q - u|
    · rw [show bad s = 1 from if_pos h, mul_one, ← sq_abs (∑ k, g (s k))]
      apply pow_le_pow_left₀ (by positivity)
      rw [show (∑ k, g (s k)) = (q : ℝ) * ((∑ k, f (s k)) / q - u) by
        simp [g, Finset.sum_sub_distrib, nsmul_eq_mul]
        field_simp,
        abs_mul, abs_of_pos hq']
      exact mul_le_mul_of_nonneg_left h hq'.le
    · simp [bad, h, sq_nonneg]
  have hb := uniformMean_mono hpoint
  rw [uniformMean_mul, (uniform_sum_moments g hg q).2] at hb
  change uniformMean bad ≤ _
  apply (le_div_iff₀ (by positivity : 0 < (q : ℝ) * ε ^ 2)).mpr
  apply (mul_le_mul_iff_left₀ hq').mp
  nlinarith only [hb, mul_le_mul_of_nonneg_left hvar hq'.le]

theorem sum_list_get {A B : Type*} [AddCommMonoid B] (f : A → B) (s : List A) :
    (∑ i : Fin s.length, f (s.get i)) = (s.map f).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    change (∑ i : Fin (s.length + 1), f ((a :: s).get i)) = _
    rw [Fin.sum_univ_succ]
    simp [ih]

/-- One-sided concentration for finitely many events with any finite probability weights. -/
theorem exists_event_record {A J : Type*} [Fintype A] [Fintype J]
    (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hMass : ∑ a, μ a = 1)
    (event : J → A → Prop) (s : ℕ) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hsize : (Fintype.card J : ℝ) * Real.exp (-(s : ℝ) * δ ^ 2 / 4) < 1) :
    ∃ record : Fin s → A, ∀ j,
      (∑ k, if event j (record k) then (1 : ℝ) else 0) <
        (s : ℝ) * ((∑ a, μ a * (if event j a then 1 else 0)) + δ) := by
  let hit (j : J) (a : A) : ℝ := if event j a then 1 else 0
  let prob (j : J) := ∑ a, μ a * hit j a
  have hp (j : J) : prob j ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun a _ => mul_nonneg (hμ a) (by unfold hit; split <;> norm_num)
    · rw [← hMass]
      exact Finset.sum_le_sum fun a _ => by unfold hit; split <;> simp [hμ a]
  let f (j : J) (a : A) : ℝ := hit j a - prob j
  have hf (j : J) (a : A) : |f j a| ≤ 1 := by
    have h := hp j
    unfold f hit
    split <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2]
  have hz (j : J) : ∑ a, μ a * f j a = 0 := by
    simp [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMass, prob]
  obtain ⟨items, hlen, h⟩ := exists_sample μ hμ hMass f hf hz hd hd' s hsize
  subst s
  refine ⟨items.get, fun j => ?_⟩
  have hj := h j
  rw [← sum_list_get] at hj
  simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hj
  change (∑ k, hit j (items.get k)) < _
  dsimp only [prob] at *
  linarith

end

end ListRepair
