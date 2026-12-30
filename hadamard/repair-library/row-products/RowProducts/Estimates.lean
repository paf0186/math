import RowProducts.Channel

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

namespace RowProducts

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Observations (I : Type*) := I → I → ℝ

def observed (H : Matrix I I ℚ) (ω : Sample I) : Observations I :=
  fun i j => cellValue (realEntry H i j) (ω j i)

theorem abs_realEntry {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H) (i j : I) :
    |realEntry H i j| = 1 := by
  rcases hH.2.1 i j with h | h <;> simp [realEntry, h]

theorem sq_realEntry {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H) (i j : I) :
    realEntry H i j ^ 2 = 1 := by
  rw [← sq_abs, abs_realEntry hH]
  norm_num

def fourProduct (Z : Observations I) (i a b k l : I) : ℝ :=
  Z i l * Z a l * Z b l * Z k l

/-- The estimator is used on distinct triples. A repeated output index gives a known zero. -/
def estimate (c : Channel) (Z : Observations I) (i a b k j : I) : ℝ :=
  if k = i ∨ k = a ∨ k = b then 0 else
    (∑ l ∈ univ.erase j, fourProduct Z i a b k l) /
      ((Fintype.card I : ℝ) * c.p ^ 4 * c.ρ ^ 4)

theorem estimate_eq_of_off_column (c : Channel) {Z Z' : Observations I} (i a b k j : I)
    (h : ∀ r l, l ≠ j → Z r l = Z' r l) :
    estimate c Z i a b k j = estimate c Z' i a b k j := by
  unfold estimate
  split_ifs
  · rfl
  · congr 1
    apply sum_congr rfl
    intro l hl
    simp [fourProduct, h _ _ (ne_of_mem_erase hl)]

theorem realCoeff_zero_of_repeat {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    {i a b k : I} (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (hk : k = i ∨ k = a ∨ k = b) :
    realCoeff H i a b k = 0 := by
  have hs (u v w : I) : coeff H u u v w = if v = w then 1 else 0 :=
    coeff_repeated hH u v w
  rcases hk with h | h | h
  · subst k
    have h : coeff H i a b i = coeff H i i a b := by
      rw [coeff_swap_middle H i a b i, coeff_swap_second H i a i b]
    simp [realCoeff, h, hs, hab]
  · subst k
    have h : coeff H i a b a = coeff H a a i b := by
      rw [coeff_swap_middle H i a b a, coeff_swap_first H i a a b,
        coeff_swap_second H a i a b]
    simp [realCoeff, h, hs, hib]
  · subst k
    have h : coeff H i a b b = coeff H b b i a := by
      rw [coeff_swap_second H i a b b, coeff_swap_first H i b a b,
        coeff_swap_middle H b i a b, coeff_swap_second H b i b a]
    simp [realCoeff, h, hs, hia]

omit [Fintype I] [DecidableEq I] in
private theorem four_injective (i a b k : I)
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (hki : k ≠ i) (hka : k ≠ a) (hkb : k ≠ b) :
    Function.Injective (![i, a, b, k] : Fin 4 → I) := by
  intro r t
  fin_cases r <;> fin_cases t <;>
    simp [hia, hib, hab, hki, hka, hkb, Ne.symm hia, Ne.symm hib, Ne.symm hab,
      Ne.symm hki, Ne.symm hka, Ne.symm hkb]

theorem four_product_moments (c : Channel) {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (i a b k l : I)
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (hki : k ≠ i) (hka : k ≠ a) (hkb : k ≠ b) :
    (∫ ω, fourProduct (observed H ω) i a b k l ∂sampleLaw c) =
      (c.p ^ 4 * c.ρ ^ 4) * fourProduct (realEntry H) i a b k l ∧
    (∫ ω, fourProduct (observed H ω) i a b k l ^ 2 ∂sampleLaw c) = c.p ^ 4 := by
  let r : Fin 4 → I := ![i, a, b, k]
  let X (q : Fin 4) (u : Column I) := cellValue (realEntry H (r q) l) (u (r q))
  have hind : iIndepFun X (columnLaw c) :=
    (independent_column_signs c (fun i => realEntry H i l)).precomp
      (four_injective i a b k hia hib hab hki hka hkb)
  have hf (q : Fin 4) : ∫ u, X q u ∂columnLaw c = c.p * c.ρ * realEntry H (r q) l :=
    column_sign_mean c (fun k => realEntry H k l) (r q)
  have hg (q : Fin 4) : ∫ u, X q u ^ 2 ∂columnLaw c = c.p :=
    (column_sign_second_moment c (fun k => realEntry H k l) (r q)).trans (by
      rw [sq_realEntry hH, mul_one])
  have hformula (u : Column I) : (∏ q, X q u) =
      fourProduct (fun r j => cellValue (realEntry H r j) (u r)) i a b k l := by
    rw [Fin.prod_univ_four]
    rfl
  have hformula2 (u : Column I) : (∏ q, X q u ^ 2) = (∏ q, X q u)^2 := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    simp only [mul_pow]
  have hprod : (∫ u : Column I, ∏ q, X q u ∂columnLaw c) = ∏ q, ∫ u, X q u ∂columnLaw c :=
    hind.integral_fun_prod_eq_prod_integral
      (fun q => (measurable_of_finite (X q)).aestronglyMeasurable)
  have hind' : iIndepFun (fun q u => X q u ^ 2) (columnLaw c) :=
    hind.comp (fun (_ : Fin 4) (x : ℝ) => x ^ 2) (fun _ => by fun_prop)
  have hprod' : (∫ u : Column I, ∏ q, X q u ^ 2 ∂columnLaw c) =
      ∏ q, ∫ u, X q u ^ 2 ∂columnLaw c :=
    hind'.integral_fun_prod_eq_prod_integral
      (fun q => (measurable_of_finite (fun u => X q u ^ 2)).aestronglyMeasurable)
  have hmap : Measure.map (fun ω : Sample I => ω l) (sampleLaw c) = columnLaw c :=
    (column_law c l).map_eq
  constructor
  · have he (ω : Sample I) : fourProduct (observed H ω) i a b k l = ∏ q, X q (ω l) :=
      (hformula (ω l)).symm
    simp_rw [he]
    rw [← integral_map (φ := fun ω : Sample I => ω l) (f := fun u => ∏ q, X q u)
      (measurable_pi_apply l).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
      hmap, hprod]
    simp_rw [hf]
    rw [Fin.prod_univ_four]
    change (c.p * c.ρ * realEntry H i l) * (c.p * c.ρ * realEntry H a l) *
      (c.p * c.ρ * realEntry H b l) * (c.p * c.ρ * realEntry H k l) = _
    unfold fourProduct
    ring
  · have he (ω : Sample I) : fourProduct (observed H ω) i a b k l ^ 2 =
        ∏ q, X q (ω l) ^ 2 := by rw [hformula2, hformula]; rfl
    simp_rw [he]
    rw [← integral_map (φ := fun ω : Sample I => ω l) (f := fun u => ∏ q, X q u ^ 2)
      (measurable_pi_apply l).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
      hmap, hprod']
    simp_rw [hg]
    rw [Fin.prod_univ_four]
    ring

private theorem abs_four_observed {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (ω : Sample I) (i a b k l : I) :
    |fourProduct (observed H ω) i a b k l| ≤ 1 := by
  have h (r : I) : |observed H ω r l| ≤ 1 := by
    unfold observed cellValue
    split_ifs <;> simp [abs_realEntry hH]
  simp only [fourProduct, abs_mul]
  calc
    _ ≤ (1 * 1 * 1 * 1 : ℝ) := by gcongr <;> exact h _
    _ = _ := by norm_num

omit [DecidableEq I] in
private theorem realCoeff_eq_four {H : Matrix I I ℚ} (i a b k : I) :
    realCoeff H i a b k =
      (∑ l, fourProduct (realEntry H) i a b k l) / (Fintype.card I : ℝ) := by
  simp only [realCoeff, coeff, fourProduct, realEntry, Rat.cast_div, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_natCast]

variable {H : Matrix I I ℚ}

theorem estimate_expectation (c : Channel) (hH : ButsonTowers.IsHadamard H)
    (i a b k j : I) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (hki : k ≠ i) (hka : k ≠ a) (hkb : k ≠ b) :
    (∫ ω, estimate c (observed H ω) i a b k j ∂sampleLaw c) =
      realCoeff H i a b k - fourProduct (realEntry H) i a b k j / (Fintype.card I : ℝ) := by
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hp := c.p_pos.ne'
  have hr := c.rho_pos.ne'
  simp only [estimate, hki, hka, hkb, or_self, ite_false]
  rw [integral_div, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [fun l => (four_product_moments c hH i a b k l hia hib hab hki hka hkb).1]
  rw [← mul_sum, realCoeff_eq_four, ← add_sum_erase _ _ (mem_univ j)]
  field_simp
  ring

theorem estimate_error (c : Channel) (hH : ButsonTowers.IsHadamard H)
    (i a b k j : I) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (s : ℕ) (hs : 0 < s) (hn : 32 * s ≤ Fintype.card I) :
    (sampleLaw c).real {ω : Sample I |
      1 / (16 * (s : ℝ)) < |estimate c (observed H ω) i a b k j - realCoeff H i a b k|}
      ≤ 2 * Real.exp (- (Fintype.card I : ℝ) * c.p ^ 4 * c.ρ ^ 8 / (4096 * (s : ℝ) ^ 2)) := by
  classical
  by_cases hk : k = i ∨ k = a ∨ k = b
  · have he : ∀ ω : Sample I, estimate c (observed H ω) i a b k j - realCoeff H i a b k = 0 :=
      fun _ => by simp [estimate, hk, realCoeff_zero_of_repeat hH hia hib hab hk]
    have h : ¬ (1 : ℝ) / (16 * (s : ℝ)) < 0 := not_lt_of_ge (by positivity)
    simp only [he, abs_zero, h, Set.ofPred_false, measureReal_empty]
    positivity
  push Not at hk
  let n : ℝ := Fintype.card I
  let m : ℝ := c.p ^ 4 * c.ρ ^ 4
  let E (l : I) := m * fourProduct (realEntry H) i a b k l
  let X (l : I) (ω : Sample I) := fourProduct (observed H ω) i a b k l - E l
  have hnpos : 0 < n := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast (show 0 < Fintype.card I by omega)
  have hp := c.p_pos
  have hr := c.rho_pos
  have hmpos : 0 < m := by dsimp [m]; positivity
  have hnm : 0 < n * m := mul_pos hnpos hmpos
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hc (l : I) := four_product_moments c hH i a b k l hia hib hab hk.1 hk.2.1 hk.2.2
  have hmean (l : I) : ∫ ω, X l ω ∂sampleLaw c = 0 := by
    rw [show X l = _ from rfl, integral_sub Integrable.of_finite (integrable_const _),
      (hc l).1, integral_const]
    simp [E, m]
  have hvar (l : I) : ∫ ω, X l ω ^ 2 ∂sampleLaw c ≤ c.p ^ 4 := by
    have heq (ω : Sample I) : X l ω ^ 2 =
        fourProduct (observed H ω) i a b k l ^ 2 -
        2 * E l * fourProduct (observed H ω) i a b k l + E l ^ 2 := by
      dsimp [X]
      ring
    simp_rw [heq]
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, (hc l).1, (hc l).2, integral_const]
    change _ - 2 * E l * E l + _ ≤ _
    simp only [probReal_univ, one_smul]
    nlinarith [sq_nonneg (E l)]
  have habs (l : I) : |fourProduct (realEntry H) i a b k l| = 1 := by
    simp [fourProduct, abs_mul, abs_realEntry hH]
  have hmle : m ≤ 1 := calc
    m ≤ (1 : ℝ) ^ 4 * (1 : ℝ) ^ 4 := by dsimp [m]; gcongr <;> first
      | exact c.p_le_one
      | exact c.rho_le_one
    _ = _ := by norm_num
  have hbound (l : I) (ω : Sample I) : |X l ω| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [show |E l| = m by simp [E, abs_mul, habs, hmpos.le]]
    linarith [abs_four_observed hH ω i a b k l]
  have hind : iIndepFun X (sampleLaw c) := by
    let f (l : I) (u : Column I) := fourProduct
      (fun r j => cellValue (realEntry H r j) (u r)) i a b k l - E l
    exact (independent_columns c).comp f (fun _ => measurable_of_finite _)
  let t := c.ρ ^ 4 / (64 * (s : ℝ))
  let ε := n * m / (32 * (s : ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hr4 : c.ρ ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ c.rho_pos.le c.rho_le_one 4
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : t ≤ 1 / 2 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hsamples : (∑ l ∈ univ.erase j, c.p ^ 4) ≤ n * c.p ^ 4 := by
    simp only [sum_const, nsmul_eq_mul]
    gcongr
    change ((univ.erase j).card : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast card_le_univ (univ.erase j)
  have htail := centered_sum_two_tails (univ.erase j) (fun l => measurable_of_finite (X l))
    hind (fun l _ => hbound l) (fun l _ => hmean l) (fun _ => c.p ^ 4)
    (fun l _ => hvar l) t ε ht ht'
  have hexp : -t * ε + t ^ 2 * (n * c.p ^ 4) =
      -n * c.p ^ 4 * c.ρ ^ 8 / (4096 * (s : ℝ) ^ 2) := by
    dsimp [t, ε, m]
    field_simp
    ring
  have hbias : (1 : ℝ) / n ≤ 1 / (32 * (s : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    change 32 * (s : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hn
  have hsub : {ω : Sample I | 1 / (16 * (s : ℝ)) <
      |estimate c (observed H ω) i a b k j - realCoeff H i a b k|} ⊆
      {ω | ε ≤ |∑ l ∈ univ.erase j, X l ω|} := by
    intro ω hω
    by_contra h
    have hsmall : |(∑ l ∈ univ.erase j, X l ω) / (n * m)| < 1 / (32 * (s : ℝ)) := by
      rw [abs_div, abs_of_pos hnm, div_lt_iff₀ hnm]
      simpa [ε, div_eq_mul_inv, mul_comm] using (lt_of_not_ge h :
        |∑ l ∈ univ.erase j, X l ω| < ε)
    have heq : estimate c (observed H ω) i a b k j - realCoeff H i a b k =
        (∑ l ∈ univ.erase j, X l ω) / (n * m) -
          fourProduct (realEntry H) i a b k j / n := by
      simp only [estimate, hk.1, hk.2.1, hk.2.2, or_self, ite_false,
        realCoeff_eq_four, X, E, sum_sub_distrib, ← mul_sum]
      rw [← add_sum_erase _ _ (mem_univ j)]
      change _ / (n * c.p ^ 4 * c.ρ ^ 4) - _ / n =
        (_ - m * _) / (n * m) - _
      have hpn : c.p ≠ 0 := c.p_pos.ne'
      have hrn : c.ρ ≠ 0 := c.rho_pos.ne'
      dsimp [m] at *
      field_simp
      ring
    have hb : |fourProduct (realEntry H) i a b k j / n| = 1 / n := by
      rw [abs_div, abs_of_pos hnpos, habs]
    change 1 / (16 * (s : ℝ)) <
      |estimate c (observed H ω) i a b k j - realCoeff H i a b k| at hω
    rw [heq] at hω
    have hdouble : (1 : ℝ) / (16 * (s : ℝ)) = 2 * (1 / (32 * (s : ℝ))) := by ring
    linarith [abs_sub ((∑ l ∈ univ.erase j, X l ω) / (n * m))
      (fourProduct (realEntry H) i a b k j / n)]
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := htail
    _ ≤ 2 * Real.exp (-t * ε + t ^ 2 * (n * c.p ^ 4)) := by gcongr
    _ = _ := by rw [hexp]

end

end RowProducts
