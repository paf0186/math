/- Source: claude-six-products, Young/Six/Decay.lean. -/
import Young.Filler.Defs

/-!
# smaller-full.tex (3): decay of `U` on the arcs

The paper smooths the two measures and uses Plancherel for the kernel
`e(uvw)` on `[-2,2]`.  Here the argument is discrete.  Cut `A/X` into
bins of width `δ`, with `u δ^2 = ±1/M`.  The bin centres turn the main
part of the kernel into a character `e(azz'/d ± jk/M)` of
`Z/d × Z/M`, whose bilinear forms are bounded by orthogonality.  The
three cross terms between a bin centre and the offset inside the bin are
expanded in exponential series, each term separable, at a total factor
`exp(2π Σ |φ||ψ|)`.  Bin masses come from (1).
-/

open Real Finset

namespace Young.Filler

/-! ### The exponential `e` -/

theorem decay_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; push_cast; ring_nf

theorem decay_norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show 2 * (π : ℂ) * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem decay_e_int (n : ℤ) : e n = 1 := by
  unfold e; rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

theorem decay_e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ n : ℤ, x = n := by
  constructor
  · intro h
    unfold e at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨n, ?_⟩
    have h2 : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (x : ℂ) = n := by
      apply mul_left_cancel₀ h2; rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩; exact decay_e_int n

theorem decay_e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

theorem decay_e_mul_conj (x : ℝ) : e x * (starRingEnd ℂ) (e x) = 1 := by
  rw [← decay_e_neg, ← decay_e_add]; simpa using decay_e_int 0

theorem decay_e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e; rw [← Complex.exp_nat_mul]; push_cast; ring_nf

/-- Character sums: `Σ_{j<n} e(cj/n)` is `n` if `n ∣ c` and `0` otherwise. -/
theorem decay_sum_e_range (n : ℕ) (hn : 0 < n) (c : ℤ) :
    ∑ j ∈ range n, e (c * j / n) = if (n : ℤ) ∣ c then (n : ℂ) else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hj : ∀ j : ℕ, e (c * j / n) = e (c / n) ^ j := by
    intro j; rw [← decay_e_nat_mul]; congr 1; ring
  simp_rw [hj]
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have : e (c / n) = 1 := by
      rw [hq]; push_cast; rw [mul_div_cancel_left₀ _ hn']; exact decay_e_int q
    simp [this]
  · have h1 : e (c / n) ≠ 1 := by
      rw [Ne, decay_e_eq_one_iff]
      rintro ⟨q, hq⟩
      apply hd
      refine ⟨q, ?_⟩
      have : (c : ℝ) = n * q := by rw [← hq]; field_simp
      exact_mod_cast this
    rw [geom_sum_eq h1, ← decay_e_nat_mul, show (n : ℝ) * (c / n) = (c : ℤ) by field_simp, decay_e_int]
    simp

/-! ### Bilinear bounds -/

namespace DecayAux

variable {ι κ : Type*}

/-- `H` has bilinear bound `C` against functions bounded by `F` and `G`. -/
def Good (S : Finset ι) (C : ℝ) (H : ι → ι → ℂ) : Prop :=
  ∀ (f g : ι → ℂ) (F G : ℝ), (∀ i ∈ S, ‖f i‖ ≤ F) → (∀ i ∈ S, ‖g i‖ ≤ G) →
    ‖∑ i ∈ S, ∑ j ∈ S, f i * g j * H i j‖ ≤ C * F * G

theorem good_mul {S : Finset ι} {C : ℝ} {H : ι → ι → ℂ} (hH : Good S C H)
    (f0 g0 : ι → ℂ) (hf0 : ∀ i, ‖f0 i‖ ≤ 1) (hg0 : ∀ i, ‖g0 i‖ ≤ 1) :
    Good S C (fun i j => f0 i * g0 j * H i j) := by
  intro f g F G hf hg
  have h1 : ∀ i ∈ S, ‖f i * f0 i‖ ≤ F := fun i hi => by
    rw [norm_mul]; simpa using mul_le_mul (hf i hi) (hf0 i) (norm_nonneg _)
      ((norm_nonneg _).trans (hf i hi))
  have h2 : ∀ i ∈ S, ‖g i * g0 i‖ ≤ G := fun i hi => by
    rw [norm_mul]; simpa using mul_le_mul (hg i hi) (hg0 i) (norm_nonneg _)
      ((norm_nonneg _).trans (hg i hi))
  have := hH (fun i => f i * f0 i) (fun j => g j * g0 j) F G h1 h2
  convert this using 2
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

/-- Multiplying by `e(φ ψ)` costs `exp(2π a b)`, by the exponential series. -/
theorem good_e {S : Finset ι} {C : ℝ} {H : ι → ι → ℂ} (hH : Good S C H)
    (φ ψ : ι → ℝ) (a b : ℝ) (hφ : ∀ i ∈ S, |φ i| ≤ a) (hψ : ∀ i ∈ S, |ψ i| ≤ b) :
    Good S (C * Real.exp (2 * π * a * b)) (fun i j => H i j * e (φ i * ψ j)) := by
  intro f g F G hf hg
  set z : ℂ := 2 * π * Complex.I
  have ser : ∀ i j, HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ) *
      ((φ i : ℂ) ^ n * (ψ j : ℂ) ^ n)) (e (φ i * ψ j)) := by
    intro i j
    have := NormedSpace.expSeries_div_hasSum_exp (z * ((φ i * ψ j : ℝ) : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at this
    have he : e (φ i * ψ j) = Complex.exp (z * ((φ i * ψ j : ℝ) : ℂ)) := by
      unfold e; simp only [z]
    rw [he]
    refine this.congr_fun fun n => ?_
    push_cast; rw [mul_pow, mul_pow]; ring
  have tot : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ) *
      ∑ i ∈ S, ∑ j ∈ S, (f i * (φ i : ℂ) ^ n) * (g j * (ψ j : ℂ) ^ n) * H i j)
      (∑ i ∈ S, ∑ j ∈ S, f i * g j * H i j * e (φ i * ψ j)) := by
    apply (hasSum_sum fun i _ => hasSum_sum fun j _ =>
      ((ser i j).mul_left (f i * g j * H i j))).congr_fun
    intro n
    rw [mul_sum]; apply sum_congr rfl; intro i _
    rw [mul_sum]; apply sum_congr rfl; intro j _
    ring
  simp only [← mul_assoc]
  have ha : ∀ n : ℕ, ∀ i ∈ S, ‖f i * (φ i : ℂ) ^ n‖ ≤ F * a ^ n := by
    intro n i hi
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hf i hi) (pow_le_pow_left₀ (abs_nonneg _) (hφ i hi) n)
      (by positivity) ((norm_nonneg _).trans (hf i hi))
  have hb : ∀ n : ℕ, ∀ i ∈ S, ‖g i * (ψ i : ℂ) ^ n‖ ≤ G * b ^ n := by
    intro n i hi
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hg i hi) (pow_le_pow_left₀ (abs_nonneg _) (hψ i hi) n)
      (by positivity) ((norm_nonneg _).trans (hg i hi))
  have rser : HasSum (fun n : ℕ => C * F * G * ((2 * π * a * b) ^ n / n.factorial))
      (C * Real.exp (2 * π * a * b) * F * G) := by
    have := NormedSpace.expSeries_div_hasSum_exp (2 * π * a * b)
    rw [← Real.exp_eq_exp_ℝ] at this
    rw [show C * Real.exp (2 * π * a * b) * F * G = C * F * G * Real.exp (2 * π * a * b) by ring]
    exact this.mul_left (C * F * G)
  refine tot.norm_le_of_bounded rser fun n => ?_
  rw [norm_mul]
  have hz : ‖z ^ n / (n.factorial : ℂ)‖ = (2 * π) ^ n / n.factorial := by
    simp [z, norm_pow, Complex.norm_I, abs_of_pos Real.pi_pos]
  rw [hz]
  calc (2 * π) ^ n / n.factorial *
        ‖∑ i ∈ S, ∑ j ∈ S, f i * (φ i : ℂ) ^ n * (g j * (ψ j : ℂ) ^ n) * H i j‖
      ≤ (2 * π) ^ n / n.factorial * (C * (F * a ^ n) * (G * b ^ n)) :=
        mul_le_mul_of_nonneg_left (hH _ _ _ _ (ha n) (hb n)) (by positivity)
    _ = C * F * G * ((2 * π * a * b) ^ n / n.factorial) := by ring

/-- Bilinear forms of a kernel with orthogonal columns. -/
theorem bilinear_orth [DecidableEq κ] (T : Finset κ) (K : κ → κ → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (orth : ∀ y ∈ T, ∀ y' ∈ T,
      ∑ x ∈ T, K x y * (starRingEnd ℂ) (K x y') = if y = y' then (c : ℂ) else 0)
    (α β : κ → ℂ) :
    ‖∑ x ∈ T, ∑ y ∈ T, α x * β y * K x y‖ ≤
      √c * √(∑ x ∈ T, ‖α x‖ ^ 2) * √(∑ y ∈ T, ‖β y‖ ^ 2) := by
  set w : κ → ℂ := fun x => ∑ y ∈ T, β y * K x y
  have hw : ∑ x ∈ T, ‖w x‖ ^ 2 = c * ∑ y ∈ T, ‖β y‖ ^ 2 := by
    have h1 : ∀ x, ((‖w x‖ ^ 2 : ℝ) : ℂ) = w x * (starRingEnd ℂ) (w x) := by
      intro x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ∀ y, ((‖β y‖ ^ 2 : ℝ) : ℂ) = β y * (starRingEnd ℂ) (β y) := by
      intro y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have expand : ∀ x, w x * (starRingEnd ℂ) (w x) = ∑ y ∈ T, ∑ y' ∈ T,
        β y * (starRingEnd ℂ) (β y') * (K x y * (starRingEnd ℂ) (K x y')) := by
      intro x; simp only [w, map_sum, map_mul, sum_mul_sum]
      apply sum_congr rfl; intro y _; apply sum_congr rfl; intro y' _; ring
    have key : ∑ x ∈ T, w x * (starRingEnd ℂ) (w x) =
        (c : ℂ) * ∑ y ∈ T, β y * (starRingEnd ℂ) (β y) := by
      simp_rw [expand]
      rw [sum_comm, mul_sum]
      apply sum_congr rfl; intro y hy
      rw [sum_comm]
      simp_rw [← mul_sum]
      rw [sum_eq_single y]
      · rw [orth y hy y hy, if_pos rfl]; ring
      · intro y' hy' hne; rw [orth y hy y' hy', if_neg (Ne.symm hne)]; ring
      · intro h; exact absurd hy h
    have : ((∑ x ∈ T, ‖w x‖ ^ 2 : ℝ) : ℂ) = ((c * ∑ y ∈ T, ‖β y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
      simp_rw [h1, h2]; exact key
    exact_mod_cast this
  calc ‖∑ x ∈ T, ∑ y ∈ T, α x * β y * K x y‖
      = ‖∑ x ∈ T, α x * w x‖ := by
        congr 1; apply sum_congr rfl; intro x _; simp only [w, mul_sum]
        apply sum_congr rfl; intro y _; ring
    _ ≤ ∑ x ∈ T, ‖α x‖ * ‖w x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_); simp
    _ ≤ √(∑ x ∈ T, ‖α x‖ ^ 2) * √(∑ x ∈ T, ‖w x‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √c * √(∑ x ∈ T, ‖α x‖ ^ 2) * √(∑ y ∈ T, ‖β y‖ ^ 2) := by
        rw [hw, Real.sqrt_mul hc]; ring

/-- Pulling a kernel on cells back to the sample space.  `m` bounds each cell count. -/
theorem good_pullback [DecidableEq κ] (S : Finset ι) (T : Finset κ) (γ : ι → κ)
    (hγ : ∀ i ∈ S, γ i ∈ T) (K : κ → κ → ℂ) (B m : ℝ) (hB : 0 ≤ B)
    (bil : ∀ α β : κ → ℂ, ‖∑ x ∈ T, ∑ y ∈ T, α x * β y * K x y‖ ≤
      B * √(∑ x ∈ T, ‖α x‖ ^ 2) * √(∑ y ∈ T, ‖β y‖ ^ 2))
    (hm : ∀ x ∈ T, ((S.filter (fun i => γ i = x)).card : ℝ) ≤ m) :
    Good S (B * (m * S.card)) (fun i j => K (γ i) (γ j)) := by
  intro f g F G hf hg
  rcases S.eq_empty_or_nonempty with hS | ⟨i0, hi0⟩
  · subst hS; simp
  have hF : 0 ≤ F := (norm_nonneg _).trans (hf i0 hi0)
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg i0 hi0)
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans (hm _ (hγ i0 hi0))
  set α : κ → ℂ := fun x => ∑ i ∈ S with γ i = x, f i
  set β : κ → ℂ := fun y => ∑ j ∈ S with γ j = y, g j
  have inner : ∀ i, ∑ j ∈ S, f i * g j * K (γ i) (γ j) = ∑ y ∈ T, f i * β y * K (γ i) y := by
    intro i; rw [← sum_fiberwise_of_maps_to hγ]; apply sum_congr rfl; intro y _
    simp only [β, mul_sum, sum_mul]; apply sum_congr rfl; intro j hj
    rw [(mem_filter.mp hj).2]
  have hsum : ∑ i ∈ S, ∑ j ∈ S, f i * g j * K (γ i) (γ j) =
      ∑ x ∈ T, ∑ y ∈ T, α x * β y * K x y := by
    rw [sum_congr rfl (fun i _ => inner i), ← sum_fiberwise_of_maps_to hγ]
    apply sum_congr rfl; intro x _
    rw [sum_comm]; apply sum_congr rfl; intro y _
    simp only [α, sum_mul]; apply sum_congr rfl; intro i hi
    rw [(mem_filter.mp hi).2]
  have bound : ∀ (h : ι → ℂ) (H : ℝ), (∀ i ∈ S, ‖h i‖ ≤ H) → 0 ≤ H →
      √(∑ x ∈ T, ‖∑ i ∈ S with γ i = x, h i‖ ^ 2) ≤ H * √(m * S.card) := by
    intro h H hh hH0
    have hx : ∀ x ∈ T, ‖∑ i ∈ S with γ i = x, h i‖ ^ 2 ≤
        H ^ 2 * m * ((S.filter (fun i => γ i = x)).card : ℝ) := by
      intro x hx
      have h1 : ‖∑ i ∈ S with γ i = x, h i‖ ≤
          ((S.filter (fun i => γ i = x)).card : ℝ) * H := by
        refine (norm_sum_le _ _).trans ?_
        simpa using sum_le_sum (fun i (hi : i ∈ S.filter (fun i => γ i = x)) =>
          hh i (mem_filter.mp hi).1)
      calc ‖∑ i ∈ S with γ i = x, h i‖ ^ 2
          ≤ (((S.filter (fun i => γ i = x)).card : ℝ) * H) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = H ^ 2 * ((S.filter (fun i => γ i = x)).card : ℝ) *
              ((S.filter (fun i => γ i = x)).card : ℝ) := by ring
        _ ≤ H ^ 2 * m * ((S.filter (fun i => γ i = x)).card : ℝ) := by
            gcongr; exact hm x hx
    have hcard : (S.card : ℝ) = ∑ x ∈ T, ((S.filter (fun i => γ i = x)).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise hγ]; push_cast; rfl
    calc √(∑ x ∈ T, ‖∑ i ∈ S with γ i = x, h i‖ ^ 2)
        ≤ √(H ^ 2 * (m * S.card)) := by
          apply Real.sqrt_le_sqrt
          refine (sum_le_sum hx).trans (le_of_eq ?_)
          rw [hcard, mul_sum, mul_sum]; apply sum_congr rfl; intro x _; ring
      _ = H * √(m * S.card) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hH0]
  rw [hsum]
  refine (bil α β).trans ?_
  have hmS : 0 ≤ m * S.card := by positivity
  calc B * √(∑ x ∈ T, ‖α x‖ ^ 2) * √(∑ y ∈ T, ‖β y‖ ^ 2)
      ≤ B * (F * √(m * S.card)) * (G * √(m * S.card)) := by
        gcongr
        · exact bound f F hf hF
        · exact bound g G hg hG
    _ = B * (m * S.card) * F * G := by
        rw [show B * (F * √(m * S.card)) * (G * √(m * S.card)) =
          B * (√(m * S.card) * √(m * S.card)) * F * G by ring, Real.mul_self_sqrt hmS]

end DecayAux
end Young.Filler
