/- Source: claude-six-products, Young/Six/Minor.lean. -/
import Young.Filler.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 2: Parseval and the bound away from the arcs

`energy` and `offArc` prove `Setup.Energy` and `Setup.OffArc` from the
atom bound.  Both go through the law of the values of `A`: weights `p` on
`[1, M]`, `M = ⌊X⌋`, each at most `ε = X^-.95`.
-/

open Real Finset MeasureTheory

namespace Young.Filler
namespace Minor

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; push_cast; ring_nf

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show 2 * (π : ℂ) * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]

theorem e_int (n : ℤ) : e n = 1 := by
  unfold e
  rw [show 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add, e_int, mul_one]

@[fun_prop] theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem integral_e (n : ℤ) :
    ∫ θ in (0 : ℝ)..1, e (θ * n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp [e]
  · have hc : (2 * π * Complex.I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
    have : (fun θ : ℝ => e (θ * n)) = fun θ : ℝ => Complex.exp ((2 * π * Complex.I * n) * θ) := by
      funext θ; unfold e; push_cast; ring_nf
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * n) = 1 := by
      rw [show 2 * (π : ℂ) * Complex.I * n = n * (2 * π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    simp [h1]

section Weights
variable (M : ℕ) (p : ℕ → ℝ)

/-- The exponential sum of a law with weights `p` on `[1, M]`. -/
noncomputable def W (θ : ℝ) : ℂ :=
  ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ((p a * p b : ℝ) : ℂ) * e (θ * ((a * b : ℕ) : ℝ))

theorem continuous_W : Continuous (W M p) := by
  unfold W; fun_prop

theorem W_mul_conj (θ : ℝ) :
    W M p θ * (starRingEnd ℂ) (W M p θ) =
      ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, ∑ d ∈ Icc 1 M,
        ((p a * p b * (p c * p d) : ℝ) : ℂ) *
          e (θ * (((c * d : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) : ℤ)) := by
  unfold W
  simp only [map_sum, map_mul, Complex.conj_ofReal, conj_e, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  have : θ * (((c * d : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) : ℤ) =
      θ * ((c * d : ℕ) : ℝ) + -(θ * ((a * b : ℕ) : ℝ)) := by push_cast; ring
  rw [this, e_add]; push_cast; ring

theorem integral_normSq_W :
    ∫ θ in (0 : ℝ)..1, ‖W M p θ‖ ^ 2 =
      ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, ∑ d ∈ Icc 1 M,
        if a * b = c * d then p a * p b * (p c * p d) else 0 := by
  have hpt : ∀ θ, ‖W M p θ‖ ^ 2 = (W M p θ * (starRingEnd ℂ) (W M p θ)).re := by
    intro θ; rw [Complex.mul_conj']; norm_cast
  simp_rw [hpt, W_mul_conj]
  rw [show (fun θ : ℝ => (∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, ∑ d ∈ Icc 1 M,
        ((p a * p b * (p c * p d) : ℝ) : ℂ) *
          e (θ * (((c * d : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) : ℤ))).re) =
      fun θ => RCLike.re (∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, ∑ d ∈ Icc 1 M,
        ((p a * p b * (p c * p d) : ℝ) : ℂ) *
          e (θ * (((c * d : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) : ℤ))) from rfl]
  rw [intervalIntegral.intervalIntegral_re (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp (disch := intro _ _; apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_finsetSum]
  simp only [intervalIntegral.integral_const_mul, integral_e]
  simp only [RCLike.re_to_complex, Complex.re_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  by_cases h : a * b = c * d
  · simp [h]
  · have : (c : ℤ) * d - a * b ≠ 0 := by
      intro h'; exact h (by exact_mod_cast (sub_eq_zero.mp h').symm)
    simp [h, this]

end Weights

/-! ### Counting `ab = cd` -/

/-- Quadruples `(a,b,c,d)` in `[1,M]^4` with `ab = cd`. -/
def quads (M : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Icc 1 M ×ˢ Icc 1 M) ×ˢ (Icc 1 M ×ˢ Icc 1 M)).filter
    fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2

theorem card_quads_le (M : ℕ) :
    (quads M).card ≤ ∑ ij ∈ Icc 1 M ×ˢ Icc 1 M, (M / max ij.1 ij.2) ^ 2 := by
  let D := (Icc 1 M ×ˢ Icc 1 M).sigma
    fun ij : ℕ × ℕ => Icc 1 (M / max ij.1 ij.2) ×ˢ Icc 1 (M / max ij.1 ij.2)
  have hD : D.card = ∑ ij ∈ Icc 1 M ×ˢ Icc 1 M, (M / max ij.1 ij.2) ^ 2 := by
    simp only [D, card_sigma, card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
  rw [← hD]
  let φ : (Σ _ : ℕ × ℕ, ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
    ((x.2.1 * x.1.1, x.2.2 * x.1.2), (x.2.1 * x.1.2, x.2.2 * x.1.1))
  refine (card_le_card ?_).trans (card_image_le (f := φ))
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
  simp only [quads, mem_filter, mem_product, mem_Icc] at hq
  obtain ⟨⟨⟨⟨ha1, haM⟩, hb1, hbM⟩, ⟨hc1, hcM⟩, hd1, hdM⟩, hab⟩ := hq
  set g := Nat.gcd a c with hg
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set i := a / g
  set j := c / g
  have hi : i * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a c)
  have hj : j * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right a c)
  have cop : Nat.Coprime i j := Nat.coprime_div_gcd_div_gcd gpos
  have ipos : 0 < i := Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hi; omega)
  have jpos : 0 < j := Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hj; omega)
  have hib : i * b = j * d := by
    have : (i * b) * g = (j * d) * g := by
      calc (i * b) * g = (i * g) * b := by ring
        _ = c * d := by rw [hi, hab]
        _ = (j * g) * d := by rw [hj]
        _ = (j * d) * g := by ring
    exact Nat.eq_of_mul_eq_mul_right gpos this
  have jb : j ∣ b := cop.symm.dvd_of_dvd_mul_left ⟨d, hib⟩
  set μ := b / j
  have hμ : μ * j = b := Nat.div_mul_cancel jb
  have hd : μ * i = d := by
    have : (μ * i) * j = d * j := by
      calc (μ * i) * j = i * (μ * j) := by ring
        _ = j * d := by rw [hμ, hib]
        _ = d * j := by ring
    exact Nat.eq_of_mul_eq_mul_right jpos this
  have μpos : 0 < μ := Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hμ; omega)
  have mpos : 0 < max i j := lt_max_of_lt_left ipos
  rw [mem_image]
  refine ⟨⟨(i, j), (g, μ)⟩, ?_, ?_⟩
  · simp only [D, mem_sigma, mem_product, mem_Icc]
    refine ⟨⟨⟨ipos, ?_⟩, jpos, ?_⟩, ⟨gpos, ?_⟩, μpos, ?_⟩
    · exact (Nat.div_le_self _ _).trans haM
    · exact (Nat.div_le_self _ _).trans hcM
    · rw [Nat.le_div_iff_mul_le mpos, mul_max_of_nonneg _ _ (Nat.zero_le g), mul_comm g i,
        mul_comm g j, hi, hj]
      exact max_le haM hcM
    · rw [Nat.le_div_iff_mul_le mpos, mul_max_of_nonneg _ _ (Nat.zero_le μ), hμ, hd]
      exact max_le hdM hbM
  · simp only [φ]
    rw [mul_comm g i, hi, hμ, mul_comm g j, hj, hd]

theorem sum_inv_max_sq (M : ℕ) :
    ∑ ij ∈ Icc 1 M ×ˢ Icc 1 M, 1 / (max ij.1 ij.2 : ℝ) ^ 2 ≤ 2 * ∑ n ∈ Icc 1 M, 1 / (n : ℝ) := by
  have half : ∑ ij ∈ Icc 1 M ×ˢ Icc 1 M, (if ij.1 ≤ ij.2 then 1 / (ij.2 : ℝ) ^ 2 else 0) =
      ∑ n ∈ Icc 1 M, 1 / (n : ℝ) := by
    rw [sum_product_right]
    refine sum_congr rfl fun j hj => ?_
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have : (Icc 1 M).filter (fun i => i ≤ j) = Icc 1 j := by
      ext i; simp only [mem_filter, mem_Icc] at hj ⊢; omega
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
    have : (j : ℝ) ≠ 0 := by simp only [mem_Icc] at hj; exact_mod_cast (by omega : j ≠ 0)
    field_simp
  have half' : ∑ ij ∈ Icc 1 M ×ˢ Icc 1 M, (if ij.2 ≤ ij.1 then 1 / (ij.1 : ℝ) ^ 2 else 0) =
      ∑ n ∈ Icc 1 M, 1 / (n : ℝ) := by
    rw [sum_product]
    refine sum_congr rfl fun j hj => ?_
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have : (Icc 1 M).filter (fun i => i ≤ j) = Icc 1 j := by
      ext i; simp only [mem_filter, mem_Icc] at hj ⊢; omega
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
    have : (j : ℝ) ≠ 0 := by simp only [mem_Icc] at hj; exact_mod_cast (by omega : j ≠ 0)
    field_simp
  rw [two_mul]
  nth_rewrite 1 [← half]; rw [← half', ← sum_add_distrib]
  refine sum_le_sum fun ij hij => ?_
  simp only [mem_product, mem_Icc] at hij
  rcases le_total ij.1 ij.2 with h | h
  · rw [max_eq_right (by exact_mod_cast h), if_pos h]
    have : (0 : ℝ) ≤ if ij.2 ≤ ij.1 then 1 / (ij.1 : ℝ) ^ 2 else 0 := by split_ifs <;> positivity
    linarith
  · rw [max_eq_left (by exact_mod_cast h), if_pos h]
    have : (0 : ℝ) ≤ if ij.1 ≤ ij.2 then 1 / (ij.2 : ℝ) ^ 2 else 0 := by split_ifs <;> positivity
    linarith

theorem card_quads_real (M : ℕ) (hM : 1 ≤ M) :
    ((quads M).card : ℝ) ≤ 2 * M ^ 2 * (1 + Real.log M) := by
  have h1 : ((quads M).card : ℝ) ≤ ∑ ij ∈ Icc 1 M ×ˢ Icc 1 M, ((M / max ij.1 ij.2 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast card_quads_le M
  have h2 : ∀ ij ∈ Icc 1 M ×ˢ Icc 1 M, ((M / max ij.1 ij.2 : ℕ) : ℝ) ^ 2 ≤
      (M : ℝ) ^ 2 * (1 / (max ij.1 ij.2 : ℝ) ^ 2) := by
    intro ij hij
    simp only [mem_product, mem_Icc] at hij
    have hpos : (0 : ℝ) < max (ij.1 : ℝ) (ij.2 : ℝ) := by
      have : (1 : ℝ) ≤ ij.1 := by exact_mod_cast hij.1.1
      exact lt_max_of_lt_left (by linarith)
    have := Nat.cast_div_le (α := ℝ) (m := M) (n := max ij.1 ij.2)
    push_cast at this
    calc ((M / max ij.1 ij.2 : ℕ) : ℝ) ^ 2 ≤ ((M : ℝ) / max (ij.1 : ℝ) ij.2) ^ 2 := by
          gcongr
      _ = _ := by field_simp
  have h3 : ∑ n ∈ Icc 1 M, 1 / (n : ℝ) ≤ 1 + Real.log M := by
    have := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc ((quads M).card : ℝ) ≤ _ := h1
    _ ≤ ∑ ij ∈ Icc 1 M ×ˢ Icc 1 M, (M : ℝ) ^ 2 * (1 / (max ij.1 ij.2 : ℝ) ^ 2) :=
        sum_le_sum h2
    _ = (M : ℝ) ^ 2 * ∑ ij ∈ Icc 1 M ×ˢ Icc 1 M, 1 / (max ij.1 ij.2 : ℝ) ^ 2 := by
        rw [mul_sum]
    _ ≤ (M : ℝ) ^ 2 * (2 * ∑ n ∈ Icc 1 M, 1 / (n : ℝ)) := by
        gcongr; exact_mod_cast sum_inv_max_sq M
    _ ≤ (M : ℝ) ^ 2 * (2 * (1 + Real.log M)) := by gcongr
    _ = _ := by ring

/-! ### Parseval for a law with small atoms -/

theorem card_quads_eq_sum (M : ℕ) :
    ((quads M).card : ℝ) = ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, ∑ d ∈ Icc 1 M,
      if a * b = c * d then (1 : ℝ) else 0 := by
  rw [quads, card_filter]; push_cast
  simp only [sum_product]

theorem integral_W_le (M : ℕ) (p : ℕ → ℝ) (ε : ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hpε : ∀ a ∈ Icc 1 M, p a ≤ ε) :
    ∫ θ in (0 : ℝ)..1, ‖W M p θ‖ ^ 2 ≤ ε ^ 4 * (quads M).card := by
  rw [integral_normSq_W, card_quads_eq_sum, mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]; refine sum_le_sum fun b hb => ?_
  rw [mul_sum]; refine sum_le_sum fun c hc => ?_
  rw [mul_sum]; refine sum_le_sum fun d hd => ?_
  split_ifs
  · have e0 : 0 ≤ ε := (hp0 a).trans (hpε a ha)
    rw [mul_one, show ε ^ 4 = ε * ε * (ε * ε) by ring]
    exact mul_le_mul (mul_le_mul (hpε a ha) (hpε b hb) (hp0 b) e0)
      (mul_le_mul (hpε c hc) (hpε d hd) (hp0 d) e0)
      (mul_nonneg (hp0 c) (hp0 d)) (mul_nonneg e0 e0)
  · simp

/-! ### Away from the arcs: the generic bound -/

section OffArcGeneric
variable (M : ℕ) (p : ℕ → ℝ)

noncomputable def phi (θ : ℝ) (a : ℕ) : ℂ :=
  ∑ b ∈ Icc 1 M, (p b : ℂ) * e (θ * ((a * b : ℕ) : ℝ))

/-- `S(z) = |Σ_{a ≤ M} e(θ a z)|`. -/
noncomputable def S (θ : ℝ) (z : ℤ) : ℝ := ‖∑ a ∈ Icc 1 M, e (θ * ((a : ℝ) * z))‖

theorem W_eq_phi (θ : ℝ) : W M p θ = ∑ a ∈ Icc 1 M, (p a : ℂ) * phi M p θ a := by
  unfold W phi
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  push_cast; ring

theorem normSq_phi (θ : ℝ) (a : ℕ) :
    ‖phi M p θ a‖ ^ 2 = (∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M,
      ((p b * p c : ℝ) : ℂ) * e (θ * ((a : ℝ) * (((c : ℤ) - b : ℤ) : ℝ)))).re := by
  rw [show ‖phi M p θ a‖ ^ 2 = (phi M p θ a * (starRingEnd ℂ) (phi M p θ a)).re by
    rw [Complex.mul_conj']; norm_cast]
  unfold phi
  simp only [map_sum, map_mul, Complex.conj_ofReal, conj_e, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have : θ * ((a : ℝ) * (((c : ℤ) - b : ℤ) : ℝ)) =
      θ * ((a * c : ℕ) : ℝ) + -(θ * ((a * b : ℕ) : ℝ)) := by push_cast; ring
  rw [this, e_add]; push_cast; ring

theorem sum_normSq_phi_le (θ : ℝ) (hp0 : ∀ a, 0 ≤ p a) :
    ∑ a ∈ Icc 1 M, ‖phi M p θ a‖ ^ 2 ≤
      ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, p b * p c * S M θ ((c : ℤ) - b) := by
  simp_rw [normSq_phi, Complex.re_sum]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [← Complex.re_sum, ← mul_sum]
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hp0 b) (hp0 c))]
  rfl

theorem sum_S_shift_le (θ : ℝ) (c : ℕ) (hc : c ∈ Icc 1 M) :
    ∑ b ∈ Icc 1 M, S M θ ((c : ℤ) - b) ≤ ∑ z ∈ Icc (-(M : ℤ)) M, S M θ z := by
  rw [← sum_image (s := Icc 1 M) (g := fun b : ℕ => (c : ℤ) - b) (f := S M θ)
    (fun x _ y _ h => by simpa using h)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro z hz
  simp only [mem_image, mem_Icc] at hz hc ⊢
  obtain ⟨b, hb, rfl⟩ := hz
  omega

theorem W_sq_le_S (θ ε : ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a ∈ Icc 1 M, p a = 1)
    (hpε : ∀ a ∈ Icc 1 M, p a ≤ ε) :
    ‖W M p θ‖ ^ 2 ≤ ε ^ 2 * ∑ z ∈ Icc (-(M : ℤ)) M, S M θ z := by
  have hε : 0 ≤ ε := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hp1
    · exact (hp0 1).trans (hpε 1 (by simp; omega))
  set T := ∑ z ∈ Icc (-(M : ℤ)) M, S M θ z
  have hW : ‖W M p θ‖ ≤ ∑ a ∈ Icc 1 M, p a * ‖phi M p θ a‖ := by
    rw [W_eq_phi]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 a)]
  calc ‖W M p θ‖ ^ 2 ≤ (∑ a ∈ Icc 1 M, p a * ‖phi M p θ a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hW 2
    _ ≤ (∑ a ∈ Icc 1 M, p a) * ∑ a ∈ Icc 1 M, p a * ‖phi M p θ a‖ ^ 2 :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => hp0 a)
          (fun a _ => mul_nonneg (hp0 a) (sq_nonneg _)) (fun a _ => le_of_eq (by ring))
    _ = ∑ a ∈ Icc 1 M, p a * ‖phi M p θ a‖ ^ 2 := by rw [hp1, one_mul]
    _ ≤ ∑ a ∈ Icc 1 M, ε * ‖phi M p θ a‖ ^ 2 :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hpε a ha) (sq_nonneg _)
    _ = ε * ∑ a ∈ Icc 1 M, ‖phi M p θ a‖ ^ 2 := by rw [mul_sum]
    _ ≤ ε * ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, p b * p c * S M θ ((c : ℤ) - b) :=
        mul_le_mul_of_nonneg_left (sum_normSq_phi_le M p θ hp0) hε
    _ = ε * ∑ c ∈ Icc 1 M, p c * ∑ b ∈ Icc 1 M, p b * S M θ ((c : ℤ) - b) := by
        rw [sum_comm]; congr 1
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun b _ => ?_; ring
    _ ≤ ε * ∑ c ∈ Icc 1 M, p c * (ε * T) := by
        gcongr with c hc
        · exact hp0 c
        · calc ∑ b ∈ Icc 1 M, p b * S M θ ((c : ℤ) - b)
              ≤ ∑ b ∈ Icc 1 M, ε * S M θ ((c : ℤ) - b) :=
                sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hpε b hb) (norm_nonneg _)
            _ = ε * ∑ b ∈ Icc 1 M, S M θ ((c : ℤ) - b) := by rw [mul_sum]
            _ ≤ ε * T := mul_le_mul_of_nonneg_left (sum_S_shift_le M θ c hc) hε
    _ = ε ^ 2 * T := by rw [← sum_mul, hp1]; ring

/-! ### Geometric sums -/

/-- Distance from `zθ` to the nearest integer, with sign. -/
noncomputable def u (θ : ℝ) (z : ℤ) : ℝ := (z : ℝ) * θ - round ((z : ℝ) * θ)

/-- The bound for `S`: `min(M, 1/(2|u|))`, and `M` at `u = 0`. -/
noncomputable def G (M : ℕ) (v : ℝ) : ℝ := if v = 0 then (M : ℝ) else min (M : ℝ) (1 / (2 * |v|))

theorem G_le_M (M : ℕ) (v : ℝ) : G M v ≤ M := by
  unfold G; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem e_nat_mul (n : ℕ) (v : ℝ) : e (n * v) = e v ^ n := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem geom_Icc (w : ℂ) (M : ℕ) : (∑ a ∈ Icc 1 M, w ^ a) * (w - 1) = w ^ (M + 1) - w := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega), add_mul, ih]; ring

theorem norm_e_sub_one (v : ℝ) (hv : |v| ≤ 1 / 2) : 4 * |v| ≤ ‖e v - 1‖ := by
  have h1 : e v = Complex.exp (Complex.I * ((2 * π * v : ℝ) : ℂ)) := by
    unfold e; congr 1; push_cast; ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two, show 2 * π * v / 2 = π * v by ring]
  have hs : 2 * |v| ≤ |Real.sin (π * v)| := by
    have key : ∀ w : ℝ, 0 ≤ w → w ≤ 1 / 2 → 2 * w ≤ Real.sin (π * w) := by
      intro w h0 h1
      have := Real.mul_le_sin (x := π * w) (by positivity) (by nlinarith [Real.pi_pos])
      rwa [show 2 / π * (π * w) = 2 * w by field_simp] at this
    rcases le_or_gt 0 v with h | h
    · rw [abs_of_nonneg h]; exact (key v h (by rwa [abs_of_nonneg h] at hv)).trans (le_abs_self _)
    · rw [abs_of_neg h]
      have := key (-v) (by linarith) (by rw [abs_of_neg h] at hv; linarith)
      rw [show π * -v = -(π * v) by ring, Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  linarith

theorem S_le_G (M : ℕ) (θ : ℝ) (z : ℤ) : S M θ z ≤ G M (u θ z) := by
  have hM : S M θ z ≤ M := by
    unfold S
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_e]
  unfold G
  split_ifs with h0
  · exact hM
  refine le_min hM ?_
  set v := u θ z
  have hv : |v| ≤ 1 / 2 := abs_sub_round _
  have hvpos : 0 < |v| := abs_pos.mpr h0
  have hterm : ∀ a : ℕ, e (θ * ((a : ℝ) * z)) = e v ^ a := by
    intro a
    rw [← e_nat_mul]
    have : θ * ((a : ℝ) * z) = (a : ℝ) * v + ((a * round ((z : ℝ) * θ) : ℤ) : ℝ) := by
      simp only [v, u]; push_cast; ring
    rw [this, e_add_int]
  unfold S
  simp_rw [hterm]
  have hw := norm_e_sub_one v hv
  have hwpos : 0 < ‖e v - 1‖ := by linarith
  have hgeom := geom_Icc (e v) M
  have hnum : ‖e v ^ (M + 1) - e v‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_e, one_pow]; norm_num
  have : ‖∑ a ∈ Icc 1 M, e v ^ a‖ * ‖e v - 1‖ ≤ 2 := by rw [← norm_mul, hgeom]; exact hnum
  rw [le_div_iff₀ (by positivity)]
  have h2 : ‖∑ a ∈ Icc 1 M, e v ^ a‖ * (4 * |v|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans this
  nlinarith [norm_nonneg (∑ a ∈ Icc 1 M, e v ^ a)]

/-! ### Spacing of `zθ` modulo one -/

theorem spacing (θ : ℝ) (a0 : ℤ) (d : ℕ) (hd : 1 ≤ d) (hcop : Int.gcd a0 d = 1)
    (happ : |θ - a0 / d| ≤ 1 / (d : ℝ) ^ 2) (m n : ℤ) (hm0 : m ≠ 0) (hmd : 2 * |m| ≤ d) :
    1 ≤ 2 * d * |(m : ℝ) * θ - n| := by
  have dpos : (0 : ℝ) < d := by exact_mod_cast hd
  set k : ℤ := m * a0 - n * d
  have hk : k ≠ 0 := by
    intro hk0
    have hdvd : (d : ℤ) ∣ m * a0 := ⟨n, by simp only [k] at hk0; linarith⟩
    have hdm : (d : ℤ) ∣ m := Int.dvd_of_dvd_mul_left_of_gcd_one hdvd
      (by rw [Int.gcd_comm]; exact hcop)
    have : |m| < d := by omega
    exact hm0 (Int.eq_zero_of_abs_lt_dvd hdm this)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  set β := θ - a0 / d
  have heq : (d : ℝ) * ((m : ℝ) * θ - n) = k + m * d * β := by
    simp only [k, β]; push_cast; field_simp; ring
  have hmR : 2 * |(m : ℝ)| ≤ d := by exact_mod_cast hmd
  have hsmall : |(m : ℝ) * d * β| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos dpos]
    calc |(m : ℝ)| * d * |β| ≤ |(m : ℝ)| * d * (1 / (d : ℝ) ^ 2) := by gcongr
      _ = |(m : ℝ)| / d := by field_simp
      _ ≤ 1 / 2 := by rw [div_le_iff₀ dpos]; linarith
  have : 1 / 2 ≤ |(d : ℝ) * ((m : ℝ) * θ - n)| := by
    rw [heq]
    have := abs_sub_abs_le_abs_sub (k : ℝ) (-(m * d * β))
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  rw [abs_mul, abs_of_pos dpos] at this
  linarith

/-- Sum of `G` over a run of `L` consecutive integers. -/
theorem sum_G_le (M d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (a0 : ℤ) (hcop : Int.gcd a0 d = 1)
    (happ : |θ - a0 / d| ≤ 1 / (d : ℝ) ^ 2) (z0 : ℤ) (L : ℕ) :
    ∑ z ∈ Ico z0 (z0 + L), G M (u θ z) ≤
      ((L / (d / 2) + 1 : ℕ) : ℝ) * (2 * ((M : ℝ) + d * ∑ i ∈ range d, 1 / ((i : ℝ) + 1))) := by
  set B := d / 2 with hBdef
  have hB : 1 ≤ B := by omega
  have hBd : 2 * B ≤ d := by omega
  have dpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let key : ℤ → ℕ × Bool × ℕ := fun z =>
    (((z - z0) / B).toNat, decide (0 ≤ u θ z), ⌊2 * d * |u θ z|⌋₊)
  let gg : ℕ × Bool × ℕ → ℝ := fun y => if y.2.2 = 0 then (M : ℝ) else d / y.2.2
  have gg_nonneg : ∀ y, 0 ≤ gg y := by
    intro y; simp only [gg]; split_ifs <;> positivity
  have hpt : ∀ z, G M (u θ z) ≤ gg (key z) := by
    intro z
    simp only [gg, key]
    split_ifs with hj
    · exact G_le_M _ _
    · have hj1 : (1 : ℝ) ≤ ⌊2 * d * |u θ z|⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      have hfl : (⌊2 * d * |u θ z|⌋₊ : ℝ) ≤ 2 * d * |u θ z| := Nat.floor_le (by positivity)
      have hupos : 0 < |u θ z| := by
        by_contra hcon; push Not at hcon
        have : 2 * d * |u θ z| ≤ 0 := by nlinarith [abs_nonneg (u θ z)]
        linarith
      have hu0 : u θ z ≠ 0 := abs_pos.mp hupos
      unfold G; rw [if_neg hu0]
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
  have hinj : Set.InjOn key (Ico z0 (z0 + L) : Set ℤ) := by
    intro z1 h1 z2 h2 heq
    simp only [coe_Ico, Set.mem_Ico] at h1 h2
    simp only [key, Prod.mk.injEq] at heq
    obtain ⟨hq, hs, hf⟩ := heq
    have q1 : 0 ≤ (z1 - z0) / B := Int.ediv_nonneg (by omega) (by omega)
    have q2 : 0 ≤ (z2 - z0) / B := Int.ediv_nonneg (by omega) (by omega)
    have hq' : (z1 - z0) / B = (z2 - z0) / B := by
      rw [← Int.toNat_of_nonneg q1, ← Int.toNat_of_nonneg q2, hq]
    have e1 := Int.emod_add_mul_ediv (z1 - z0) B
    have e2 := Int.emod_add_mul_ediv (z2 - z0) B
    have r1 := Int.emod_nonneg (z1 - z0) (by omega : (B : ℤ) ≠ 0)
    have r2 := Int.emod_nonneg (z2 - z0) (by omega : (B : ℤ) ≠ 0)
    have r1' := Int.emod_lt_of_pos (z1 - z0) (by omega : (0 : ℤ) < B)
    have r2' := Int.emod_lt_of_pos (z2 - z0) (by omega : (0 : ℤ) < B)
    rw [hq'] at e1
    have hclose : |z1 - z2| < B := by rw [abs_lt]; constructor <;> linarith
    by_contra hne
    have hsp := spacing θ a0 d (by omega) hcop happ (z1 - z2)
      (round ((z1 : ℝ) * θ) - round ((z2 : ℝ) * θ)) (sub_ne_zero.mpr hne) (by omega)
    have hdiff : ((z1 - z2 : ℤ) : ℝ) * θ - ((round ((z1 : ℝ) * θ) - round ((z2 : ℝ) * θ) : ℤ) : ℝ)
        = u θ z1 - u θ z2 := by simp only [u]; push_cast; ring
    rw [hdiff] at hsp
    have fl1 := Nat.floor_le (show 0 ≤ 2 * (d : ℝ) * |u θ z1| by positivity)
    have fl2 := Nat.floor_le (show 0 ≤ 2 * (d : ℝ) * |u θ z2| by positivity)
    have lt1 := Nat.lt_floor_add_one (2 * (d : ℝ) * |u θ z1|)
    have lt2 := Nat.lt_floor_add_one (2 * (d : ℝ) * |u θ z2|)
    rw [hf] at fl1 lt1
    have habs : |u θ z1 - u θ z2| = abs (|u θ z1| - |u θ z2|) := by
      by_cases s1 : 0 ≤ u θ z1
      · have s2 : 0 ≤ u θ z2 := by simpa [s1] using hs.symm
        rw [abs_of_nonneg s1, abs_of_nonneg s2]
      · have s2 : ¬ 0 ≤ u θ z2 := by simpa [s1] using hs.symm
        push Not at s1 s2
        rw [abs_of_neg s1, abs_of_neg s2, ← abs_neg]; ring_nf
    rw [habs] at hsp
    have : 2 * (d : ℝ) * abs (|u θ z1| - |u θ z2|) < 1 := by
      rw [show 2 * (d : ℝ) * abs (|u θ z1| - |u θ z2|) =
        abs (2 * d * |u θ z1| - 2 * d * |u θ z2|) by
          rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * d by linarith)]]
      rw [abs_lt]; constructor <;> linarith
    linarith
  have hmaps : ∀ z ∈ Ico z0 (z0 + L), key z ∈ range (L / B + 1) ×ˢ (univ : Finset Bool) ×ˢ range (d + 1) := by
    intro z hz
    simp only [mem_Ico] at hz
    simp only [key, mem_product, mem_range, mem_univ, true_and]
    constructor
    · have hB0 : (0 : ℤ) < (B : ℤ) := by exact_mod_cast (by omega : 0 < B)
      have hle : (z - z0) / (B : ℤ) ≤ (L : ℤ) / (B : ℤ) :=
        Int.ediv_le_ediv hB0 (by linarith [hz.2])
      have hLB : ((L / B : ℕ) : ℤ) = (L : ℤ) / (B : ℤ) := Int.natCast_ediv L B
      rw [← hLB] at hle
      generalize (z - z0) / (B : ℤ) = q at hle ⊢
      generalize L / B = n at hle ⊢
      omega
    · have : 2 * (d : ℝ) * |u θ z| ≤ d := by
        have := abs_sub_round ((z : ℝ) * θ)
        simp only [u]; nlinarith
      exact Nat.lt_succ_of_le (Nat.floor_le_of_le this)
  calc ∑ z ∈ Ico z0 (z0 + L), G M (u θ z) ≤ ∑ z ∈ Ico z0 (z0 + L), gg (key z) :=
        sum_le_sum fun z _ => hpt z
    _ = ∑ y ∈ (Ico z0 (z0 + L)).image key, gg y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ range (L / B + 1) ×ˢ (univ : Finset Bool) ×ˢ range (d + 1), gg y :=
        sum_le_sum_of_subset_of_nonneg (fun y hy => by
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hy; exact hmaps z hz) (fun y _ _ => gg_nonneg y)
    _ = ∑ x ∈ range (L / B + 1), ∑ b ∈ (univ : Finset Bool), ∑ j ∈ range (d + 1),
          (if j = 0 then (M : ℝ) else d / j) := by
        rw [sum_product]; simp only [sum_product]; rfl
    _ = _ := by
        have hr : ∑ j ∈ range (d + 1), (if j = 0 then (M : ℝ) else d / j) =
            M + d * ∑ i ∈ range d, 1 / ((i : ℝ) + 1) := by
          rw [sum_range_succ', if_pos rfl, add_comm, mul_sum]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [if_neg (Nat.succ_ne_zero i)]; push_cast; field_simp
        rw [hr]
        simp only [sum_const, card_range, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        push_cast; ring

/-- The bound away from the arcs, for a law with weights `p`. -/
theorem W_sq_le_dirichlet (M : ℕ) (p : ℕ → ℝ) (ε θ : ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a ∈ Icc 1 M, p a = 1) (hpε : ∀ a ∈ Icc 1 M, p a ≤ ε)
    (a0 : ℤ) (d : ℕ) (hd : 2 ≤ d) (hcop : Int.gcd a0 d = 1)
    (happ : |θ - a0 / d| ≤ 1 / (d : ℝ) ^ 2) :
    ‖W M p θ‖ ^ 2 ≤ ε ^ 2 * ((((2 * M + 1) / (d / 2) + 1 : ℕ) : ℝ) *
      (2 * ((M : ℝ) + d * ∑ i ∈ range d, 1 / ((i : ℝ) + 1)))) := by
  refine (W_sq_le_S M p θ ε hp0 hp1 hpε).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hI : Icc (-(M : ℤ)) M = Ico (-(M : ℤ)) (-(M : ℤ) + ((2 * M + 1 : ℕ) : ℤ)) := by
    ext z; simp only [mem_Icc, mem_Ico]; push_cast; omega
  rw [hI]
  exact (sum_le_sum fun z _ => S_le_G M θ z).trans
    (sum_G_le M d hd θ a0 hcop happ _ _)

set_option maxRecDepth 4096 in
theorem offArc_numeric (r : ℝ) (hr : 2 ^ 19 ≤ r) (M d : ℕ) (hMX : (M : ℝ) ≤ r ^ 100)
    (hd2 : 2 ≤ d) (hdlo : r ^ 40 < d) (hdhi : (d : ℝ) ≤ r ^ 160) (H : ℝ) (H0 : 0 ≤ H)
    (hH : H ≤ 1 + 160 * r) :
    ((((2 * M + 1) / (d / 2) + 1 : ℕ)) : ℝ) * (2 * ((M : ℝ) + d * H)) ≤ r ^ 163 := by
  have r1 : 1 ≤ r := le_trans (by norm_num) hr
  have r0 : 0 < r := by linarith
  have dpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set nb : ℕ := (2 * M + 1) / (d / 2) + 1
  have hd3 : (d : ℝ) / 3 ≤ ((d / 2 : ℕ) : ℝ) := by
    have : d ≤ 3 * (d / 2) := by omega
    have : (d : ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hd2pos : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d / 2)
  have h100 : (1 : ℝ) ≤ r ^ 100 := one_le_pow₀ r1
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hnb : (nb : ℝ) ≤ 3 * (2 * M + 1) / d + 1 := by
    simp only [nb]; push_cast
    have h1 : (((2 * M + 1) / (d / 2) : ℕ) : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) / ((d / 2 : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h2 : ((2 * M + 1 : ℕ) : ℝ) / ((d / 2 : ℕ) : ℝ) ≤ 3 * (2 * M + 1) / d := by
      rw [div_le_div_iff₀ hd2pos dpos]; push_cast; nlinarith
    linarith
  have h3 : 3 * (2 * (M : ℝ) + 1) ≤ 9 * r ^ 100 := by linarith
  have hnbd : (nb : ℝ) * d ≤ 10 * r ^ 160 := by
    have : r ^ 100 ≤ r ^ 160 := pow_le_pow_right₀ r1 (by norm_num)
    calc (nb : ℝ) * d ≤ (3 * (2 * M + 1) / d + 1) * d := mul_le_mul_of_nonneg_right hnb dpos.le
      _ = 3 * (2 * M + 1) + d := by field_simp
      _ ≤ 10 * r ^ 160 := by linarith
  have hnb2 : (nb : ℝ) ≤ 10 * r ^ 60 := by
    have h60 : (1 : ℝ) ≤ r ^ 60 := one_le_pow₀ r1
    have : 3 * (2 * (M : ℝ) + 1) / d ≤ 9 * r ^ 60 := by
      rw [div_le_iff₀ dpos]
      have : 9 * r ^ 100 = 9 * r ^ 60 * r ^ 40 := by ring
      nlinarith [pow_pos r0 60]
    linarith
  have hr3 : 40 + 3200 * r ≤ r ^ 3 := by
    have : (2 : ℝ) ^ 38 ≤ r ^ 2 := by
      calc (2 : ℝ) ^ 38 = (2 ^ 19) ^ 2 := by norm_num
        _ ≤ r ^ 2 := by gcongr
    nlinarith
  have hp160 : 0 ≤ r ^ 160 := by positivity
  calc (nb : ℝ) * (2 * ((M : ℝ) + d * H)) = 2 * (nb * M) + 2 * ((nb * d) * H) := by ring
    _ ≤ 2 * (10 * r ^ 60 * r ^ 100) + 2 * (10 * r ^ 160 * (1 + 160 * r)) := by
        gcongr
    _ = r ^ 160 * (40 + 3200 * r) := by ring
    _ ≤ r ^ 160 * r ^ 3 := by gcongr
    _ = r ^ 163 := by ring

end OffArcGeneric

end Minor
open Minor

/-! ### The law of `A` -/

namespace Setup
variable (σ : Setup)

/-- Largest value of `A`. -/
noncomputable def minor_Mx : ℕ := ⌊X σ.h σ.m⌋₊

/-- `P(A = a)`. -/
noncomputable def minor_pA (a : ℕ) : ℝ := σ.prob (fun ω => σ.A ω = a)

variable {σ}

theorem minor_X_ge (hb : σ.Basic) : (2 : ℝ) ^ (1900 : ℝ) ≤ X σ.h σ.m := by
  rw [hb.X_eq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hb.t_gt.le

theorem minor_X_pos (hb : σ.Basic) : 0 < X σ.h σ.m :=
  lt_of_lt_of_le (by positivity) (minor_X_ge hb)

theorem minor_one_le_X (hb : σ.Basic) : 1 ≤ X σ.h σ.m :=
  le_trans (Real.one_le_rpow (by norm_num) (by norm_num)) (minor_X_ge hb)

theorem minor_b_pos (hb : σ.Basic) : 0 < σ.b := lt_of_le_of_lt (Nat.zero_le _) hb.P0_lt_b

theorem minor_D0_pos (hb : σ.Basic) : 0 < σ.D0 :=
  lt_of_lt_of_le (by exact_mod_cast minor_b_pos hb) hb.b_le_D0

theorem minor_F_nonempty (hb : σ.Basic) : σ.F.Nonempty := by
  rw [← Finset.card_pos]
  have := hb.F_card
  have := minor_D0_pos hb
  exact_mod_cast (show (0 : ℝ) < σ.F.card by linarith)

theorem minor_Pi_nonempty (hb : σ.Basic) : σ.Pi.Nonempty := by
  obtain ⟨q, hq⟩ := hb.P_nonempty
  exact ⟨fun _ => q, Fintype.mem_piFinset.mpr fun _ => hq⟩

theorem minor_Ω_card_pos (hb : σ.Basic) : 0 < σ.Ω.card := by
  rw [Finset.card_pos]; exact (minor_F_nonempty hb).product (minor_Pi_nonempty hb)

theorem minor_A_mem (hb : σ.Basic) {ω : ℕ × (Fin σ.k → ℕ)} (hω : ω ∈ σ.Ω) :
    σ.A ω ∈ Icc 1 σ.minor_Mx := by
  simp only [Ω, mem_product] at hω
  obtain ⟨hF, hP⟩ := hω
  have hP' : ∀ i, ω.2 i ∈ σ.P := fun i => Fintype.mem_piFinset.mp hP i
  obtain ⟨hlo, hhi⟩ := hb.F_mem _ hF
  have D0p := minor_D0_pos hb
  have fpos : 0 < ω.1 := by
    have : (0 : ℝ) < ω.1 := by linarith
    exact_mod_cast this
  have ppos : 0 < ∏ i, ω.2 i :=
    Finset.prod_pos fun i _ => (σ.prime _ (hP' i)).pos
  rw [mem_Icc]
  refine ⟨Nat.mul_pos fpos ppos, Nat.le_floor ?_⟩
  have hprod : (∏ i, (ω.2 i : ℝ)) ≤ (σ.b : ℝ) ^ σ.k := by
    calc (∏ i, (ω.2 i : ℝ)) ≤ ∏ _i : Fin σ.k, (σ.b : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity)
            (fun i _ => by exact_mod_cast σ.le _ (hP' i))
      _ = (σ.b : ℝ) ^ σ.k := by simp
  have bk : (0 : ℝ) < (σ.b : ℝ) ^ σ.k := by have := minor_b_pos hb; positivity
  unfold A; push_cast
  calc (ω.1 : ℝ) * ∏ i, (ω.2 i : ℝ) ≤ σ.D0 * (σ.b : ℝ) ^ σ.k :=
        mul_le_mul hhi hprod (by positivity) D0p.le
    _ = X σ.h σ.m := by unfold D0; field_simp

theorem minor_Mx_pos (hb : σ.Basic) : 1 ≤ σ.minor_Mx :=
  Nat.le_floor (by exact_mod_cast minor_one_le_X hb)

theorem minor_pA_nonneg (a : ℕ) : 0 ≤ σ.minor_pA a := by
  unfold minor_pA prob; positivity

theorem minor_sum_A (hb : σ.Basic) (f : ℕ → ℂ) :
    ∑ ω ∈ σ.Ω, f (σ.A ω) = ∑ a ∈ Icc 1 σ.minor_Mx, ((σ.Ω.filter fun ω => σ.A ω = a).card : ℂ) * f a := by
  rw [← sum_fiberwise_of_maps_to' (g := σ.A) (t := Icc 1 σ.minor_Mx) (fun ω hω => minor_A_mem hb hω)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_const, nsmul_eq_mul]

theorem minor_U_eq_W (hb : σ.Basic) (θ : ℝ) : σ.U θ = W σ.minor_Mx σ.minor_pA θ := by
  have hΩ : (σ.Ω.card : ℂ) ≠ 0 := by exact_mod_cast (minor_Ω_card_pos hb).ne'
  unfold U
  have inner : ∀ ω, ∑ ω' ∈ σ.Ω, e (θ * ((σ.A ω * σ.A ω' : ℕ) : ℝ)) =
      ∑ b ∈ Icc 1 σ.minor_Mx, ((σ.Ω.filter fun ω => σ.A ω = b).card : ℂ) *
        e (θ * ((σ.A ω * b : ℕ) : ℝ)) :=
    fun ω => minor_sum_A hb (fun b => e (θ * ((σ.A ω * b : ℕ) : ℝ)))
  rw [sum_congr rfl fun ω _ => inner ω]
  rw [minor_sum_A hb (fun a => ∑ b ∈ Icc 1 σ.minor_Mx, ((σ.Ω.filter fun ω => σ.A ω = b).card : ℂ) *
        e (θ * ((a * b : ℕ) : ℝ)))]
  unfold W minor_pA prob
  rw [sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun b _ => ?_
  push_cast
  field_simp

theorem minor_eps4 (hb : σ.Basic) :
    (X σ.h σ.m ^ (-0.95 : ℝ)) ^ 4 = X σ.h σ.m ^ (-3.8 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (minor_X_pos hb).le]; norm_num

/-- Section 2, Parseval: `Setup.Energy` from the atom bound. -/
theorem energy (σ : Setup) (hb : σ.Basic) (ha : σ.AtomBound) : σ.Energy := by
  unfold Energy
  have hX := minor_X_pos hb
  have hM := minor_Mx_pos hb
  have hMX : (σ.minor_Mx : ℝ) ≤ X σ.h σ.m := Nat.floor_le hX.le
  have hM1 : (1 : ℝ) ≤ σ.minor_Mx := by exact_mod_cast hM
  simp_rw [minor_U_eq_W hb]
  calc ∫ θ in (0 : ℝ)..1, ‖W σ.minor_Mx σ.minor_pA θ‖ ^ 2
      ≤ (X σ.h σ.m ^ (-0.95 : ℝ)) ^ 4 * (quads σ.minor_Mx).card :=
        integral_W_le _ _ _ minor_pA_nonneg (fun a _ => ha a)
    _ ≤ X σ.h σ.m ^ (-3.8 : ℝ) * (2 * σ.minor_Mx ^ 2 * (1 + Real.log σ.minor_Mx)) := by
        rw [minor_eps4 hb]; gcongr; exact card_quads_real _ hM
    _ ≤ _ := by gcongr

theorem minor_sum_pA (hb : σ.Basic) : ∑ a ∈ Icc 1 σ.minor_Mx, σ.minor_pA a = 1 := by
  have hΩ : (σ.Ω.card : ℝ) ≠ 0 := by exact_mod_cast (minor_Ω_card_pos hb).ne'
  unfold minor_pA prob
  rw [← sum_div, div_eq_one_iff_eq hΩ]
  have := card_eq_sum_card_fiberwise (f := σ.A) (s := σ.Ω) (t := Icc 1 σ.minor_Mx)
    (fun ω hω => minor_A_mem hb hω)
  exact_mod_cast this.symm

/-- `r = X^(1/100)`; all exponents below are multiples of `1/100`. -/
theorem minor_rpow_nat (hb : σ.Basic) (n : ℕ) :
    (X σ.h σ.m ^ (0.01 : ℝ)) ^ n = X σ.h σ.m ^ ((n : ℝ) * 0.01) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (minor_X_pos hb).le, mul_comm]

set_option maxRecDepth 4096 in
/-- Section 2, away from the arcs: `Setup.OffArc` from the atom bound. -/
theorem offArc (σ : Setup) (hb : σ.Basic) (ha : σ.AtomBound) : σ.OffArc := by
  intro θ hθ
  have hX := minor_X_pos hb
  set r := (X σ.h σ.m) ^ (0.01 : ℝ) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos hX _
  have hr19 : (2 : ℝ) ^ 19 ≤ r := by
    have e1 : ((2 : ℝ) ^ (1900 : ℝ)) ^ (0.01 : ℝ) = 2 ^ 19 := by
      rw [← Real.rpow_mul (by norm_num), show (1900 : ℝ) * 0.01 = ((19 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [← e1]; exact Real.rpow_le_rpow (by positivity) (minor_X_ge hb) (by norm_num)
  have r1 : 1 ≤ r := le_trans (by norm_num) hr19
  have pw : ∀ n : ℕ, r ^ n = (X σ.h σ.m) ^ ((n : ℝ) * 0.01) := minor_rpow_nat hb
  have hX100 : (X σ.h σ.m) = r ^ 100 := by rw [pw]; norm_num
  have hQ : Q σ.h σ.m = r ^ 40 := by rw [pw]; unfold Q; norm_num
  have hN : N σ.h σ.m = r ^ 200 := by rw [hb.N_eq, hX100]; ring
  have hNQ : N σ.h σ.m / Q σ.h σ.m = r ^ 160 := by
    rw [hN, hQ, div_eq_iff (by positivity)]; ring
  have hε : (X σ.h σ.m) ^ (-0.95 : ℝ) = (r ^ 95)⁻¹ := by
    rw [Real.rpow_neg hX.le, pw]; norm_num
  have h27 : (X σ.h σ.m) ^ (-0.27 : ℝ) = (r ^ 27)⁻¹ := by
    rw [Real.rpow_neg hX.le, pw]; norm_num
  -- Dirichlet approximation with parameter ⌊N/Q⌋
  set n0 := ⌊r ^ 160⌋₊ with hn0
  have n0pos : 0 < n0 := Nat.floor_pos.mpr (one_le_pow₀ r1)
  have hn0le : (n0 : ℝ) ≤ r ^ 160 := Nat.floor_le (by positivity)
  have hn0lt : r ^ 160 < n0 + 1 := Nat.lt_floor_add_one _
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le θ n0pos
  set g := Int.gcd j k with hg
  have gpos : 0 < g := Int.gcd_pos_of_ne_zero_right _ hk0.ne'
  set a0 := j / (g : ℤ)
  set dZ := k / (g : ℤ)
  have hj : j = a0 * g := (Int.ediv_mul_cancel (Int.gcd_dvd_left j k)).symm
  have hk : k = dZ * g := (Int.ediv_mul_cancel (Int.gcd_dvd_right j k)).symm
  have gZ : (1 : ℤ) ≤ g := by exact_mod_cast gpos
  have dZpos : 0 < dZ := by
    by_contra h; push Not at h
    have : k ≤ 0 := by rw [hk]; exact Int.mul_nonpos_of_nonpos_of_nonneg h (by omega)
    omega
  have dZk : dZ ≤ k := by rw [hk]; nlinarith
  set d := dZ.toNat
  have hdZ : (d : ℤ) = dZ := Int.toNat_of_nonneg dZpos.le
  have hcop : Int.gcd a0 d = 1 := by rw [hdZ]; exact Int.gcd_ediv_gcd_ediv_gcd (by omega)
  have hd1 : 1 ≤ d := by omega
  have hdn : d ≤ n0 := by omega
  have dpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have gR : (1 : ℝ) ≤ g := by exact_mod_cast gpos
  have happ0 : |(d : ℝ) * θ - a0| ≤ 1 / (n0 + 1) := by
    have : |(k : ℝ) * θ - j| = g * |(d : ℝ) * θ - a0| := by
      rw [hk, hj, ← hdZ]; push_cast
      rw [show ((d : ℝ) * g * θ - a0 * g) = g * ((d : ℝ) * θ - a0) by ring, abs_mul,
        abs_of_pos (by positivity)]
    have h0 := abs_nonneg ((d : ℝ) * θ - a0)
    nlinarith
  have happ1 : |θ - a0 / d| ≤ 1 / (d * (n0 + 1)) := by
    rw [show θ - a0 / d = ((d : ℝ) * θ - a0) / d by field_simp, abs_div, abs_of_pos dpos,
      div_le_iff₀ dpos]
    calc |(d : ℝ) * θ - a0| ≤ 1 / (n0 + 1) := happ0
      _ = 1 / (d * (n0 + 1)) * d := by field_simp
  have hn1 : (0 : ℝ) < n0 + 1 := by positivity
  -- large denominator
  have hdQ : r ^ 40 < d := by
    by_contra hle; push Not at hle
    apply hθ
    refine ⟨a0, d, hd1, by rw [hQ]; exact hle, happ1.trans ?_⟩
    rw [hQ, hN]
    have h40 : 0 < r ^ 40 := by positivity
    have : 1 / ((d : ℝ) * (n0 + 1)) ≤ 1 / (n0 + 1) := by
      apply one_div_le_one_div_of_le hn1
      nlinarith [(by exact_mod_cast hd1 : (1 : ℝ) ≤ d)]
    refine this.trans ?_
    rw [div_le_div_iff₀ hn1 (by positivity)]
    have : r ^ 200 = r ^ 160 * r ^ 40 := by ring
    nlinarith
  have hd2 : 2 ≤ d := by
    have : (1 : ℝ) < d := lt_of_le_of_lt (one_le_pow₀ r1) hdQ
    exact_mod_cast this
  have happ : |θ - a0 / d| ≤ 1 / (d : ℝ) ^ 2 := by
    refine happ1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have : (d : ℝ) ≤ n0 := by exact_mod_cast hdn
    nlinarith
  have hdhi : (d : ℝ) ≤ r ^ 160 := (by exact_mod_cast hdn : (d : ℝ) ≤ n0).trans hn0le
  -- the generic bound
  have hW := W_sq_le_dirichlet σ.minor_Mx σ.minor_pA ((X σ.h σ.m) ^ (-0.95 : ℝ)) θ minor_pA_nonneg
    (minor_sum_pA hb) (fun a _ => ha a) a0 d hd2 hcop happ
  rw [minor_U_eq_W hb]
  refine hW.trans ?_
  set H := ∑ i ∈ range d, 1 / ((i : ℝ) + 1)
  have hH0 : 0 ≤ H := sum_nonneg fun i _ => by positivity
  have hH : H ≤ 1 + 160 * r := by
    have h1 : H = (harmonic d : ℝ) := by
      simp only [H, harmonic, Rat.cast_sum, Rat.cast_inv, one_div]; push_cast; rfl
    rw [h1]
    refine (harmonic_le_one_add_log d).trans ?_
    have : Real.log d ≤ 160 * r := by
      calc Real.log d ≤ Real.log (r ^ 160) := Real.log_le_log dpos hdhi
        _ = 160 * Real.log r := by rw [Real.log_pow]; norm_num
        _ ≤ 160 * r := by
          have := Real.log_le_sub_one_of_pos r0; linarith
    linarith
  have hMX : (σ.minor_Mx : ℝ) ≤ r ^ 100 := by rw [← hX100]; exact Nat.floor_le hX.le
  have hnum := offArc_numeric r hr19 σ.minor_Mx d hMX hd2 hdQ hdhi H hH0 hH
  rw [hε, h27]
  calc ((r ^ 95)⁻¹) ^ 2 * ((((2 * σ.minor_Mx + 1) / (d / 2) + 1 : ℕ) : ℝ) *
        (2 * ((σ.minor_Mx : ℝ) + d * H))) ≤ ((r ^ 95)⁻¹) ^ 2 * r ^ 163 := by gcongr
    _ = (r ^ 27)⁻¹ := by field_simp

end Setup

end Young.Filler
