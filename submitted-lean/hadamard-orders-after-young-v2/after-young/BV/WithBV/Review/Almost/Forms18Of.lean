/- Source: claude-young-review, Review/Almost/Forms18Of.lean. -/
import WithBV.Review.Almost.Fourth
import WithBV.Review.Almost.FormsMat
import WithBV.Review.LocalFactor

/-!
# `Forms18` from Lemma 1 of almost.tex and the local factors

`Lemma1Almost` is Lemma 1 of almost.tex for the 256 eighteen-form sums
`T_sigma`: each equals a common factor `M0` (volume times congruence
fraction times `2^18`, of size `<< Y^7/Delta^6`) times the Euler product of
local factors, `E_p(all forms)` for `p <= z` and `E_p(prime-weighted forms)`
for `p > z`, truncated at `(log Y)^A`, up to `<< Y^7/Delta^6 (log Y)^(-A)`.
The local factors are `Review.LocalFactor.Eloc` for the forms
`Forms.almostForms` with constant term `-1`.

`forms18_of` proves `Forms18` from it: the factors through `z` are common to
all `sigma`, each factor beyond `z` is `1 + O(1/p^2)` (`Eloc_near_one`,
using that the forms are pairwise independent modulo every odd prime),
and the product through `z` is bounded.
-/

open Finset Real Filter Review.LocalFactor

namespace Review.Almost

def Aalm (p : ℕ) : Fin 18 → Fin 7 → ZMod p := fun i k => (Mf i k : ZMod p)
def Calm (p : ℕ) : Fin 18 → ZMod p := fun _ => -1

/-- The local factor of the almost.tex forms at `p` (`1` if `p` is not prime). -/
noncomputable def Ealm (p : ℕ) (S : Finset (Fin 18)) : ℝ :=
  if hp : p.Prime then @Eloc p ⟨hp⟩ 7 18 (Aalm p) (Calm p) S else 1

/-- The forms carrying a prime weight under `sigma`: the two `b` forms, and
the two forms of each slot where `sigma` chooses `B`. -/
def lamForm (σ : Fin 4 × Fin 2 → Bool) (i : Fin 18) : Bool :=
  decide (i.val < 2) ||
    !σ (⟨(i.val - 2) / 4, by omega⟩, ⟨if (i.val - 2) % 4 < 2 then 0 else 1, by split_ifs <;> omega⟩)

def Sσ (σ : Fin 4 × Fin 2 → Bool) : Finset (Fin 18) := univ.filter fun i => lamForm σ i = true

noncomputable def primesIn (a b : ℕ) : Finset ℕ := (Icc a b).filter Nat.Prime

/-- Lemma 1 of almost.tex, for the eighteen-form sums `T_sigma`. -/
def Lemma1Almost : Prop :=
  ∃ K > (0 : ℝ), ∀ z : ℕ, ∀ A > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∃ M0 : ℝ,
    0 ≤ M0 ∧ M0 ≤ K * (Y X ^ 7 / (Δ X : ℝ) ^ 6) ∧ ∀ σ : Fin 4 × Fin 2 → Bool,
      |Tσ z X σ - M0 * ∏ p ∈ primesIn 3 ⌊log (Y X) ^ A⌋₊,
          Ealm p (if p ≤ z then univ else Sσ σ)| ≤
        K * (Y X ^ 7 / (Δ X : ℝ) ^ 6) * log (Y X) ^ (-A)

/-- The draft only uses cutoffs at least two. Keep the original all-cutoff
statement available for existing callers. -/
def Lemma1AlmostFromTwo : Prop :=
  ∃ K > (0 : ℝ), ∀ z : ℕ, 2 ≤ z → ∀ A > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∃ M0 : ℝ,
    0 ≤ M0 ∧ M0 ≤ K * (Y X ^ 7 / (Δ X : ℝ) ^ 6) ∧ ∀ σ : Fin 4 × Fin 2 → Bool,
      |Tσ z X σ - M0 * ∏ p ∈ primesIn 3 ⌊log (Y X) ^ A⌋₊,
          Ealm p (if p ≤ z then univ else Sσ σ)| ≤
        K * (Y X ^ 7 / (Δ X : ℝ) ^ 6) * log (Y X) ^ (-A)

theorem Lemma1Almost.fromTwo (h : Lemma1Almost) : Lemma1AlmostFromTwo := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, fun z _ => h z⟩

theorem Aalm_row {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (i : Fin 18) : Aalm p i ≠ 0 := by
  obtain ⟨k, hk⟩ := Mf_row i
  intro h
  exact cast_pow2_ne hodd hk (congrFun h k)

theorem Aalm_minor {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (i j : Fin 18) (hij : i ≠ j) :
    ∃ k l, Aalm p i k * Aalm p j l - Aalm p i l * Aalm p j k ≠ 0 := by
  obtain ⟨k, l, h⟩ := Mf_minor i j hij
  refine ⟨k, l, ?_⟩
  have := cast_pow2_ne (p := p) hodd h
  simpa [Aalm] using this

theorem Ealm_near_one {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p) (S : Finset (Fin 18)) :
    |Ealm p S - 1| ≤ 400 / (p : ℝ) ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p ≠ 2 := by omega
  unfold Ealm; rw [dif_pos hp]
  exact Eloc_near_one (Aalm p) (Calm p) S (le_trans (card_le_univ S) (by simp)) h37 (by norm_num)
    (Aalm_row hodd) (Aalm_minor hodd)

theorem Ealm_nonneg (p : ℕ) (S : Finset (Fin 18)) : 0 ≤ Ealm p S := by
  unfold Ealm; split_ifs with hp
  · haveI : Fact p.Prime := ⟨hp⟩; exact Eloc_nonneg _ _ _
  · norm_num

theorem Ealm_le (p : ℕ) (S : Finset (Fin 18)) : Ealm p S ≤ 2 ^ 18 := by
  unfold Ealm; split_ifs with hp
  · haveI : Fact p.Prime := ⟨hp⟩
    refine (Eloc_le _ _ S).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (le_trans (card_le_univ S) (by simp))
  · norm_num

/-- `1 - sum a <= prod (1 - a)` for `0 <= a_i <= 1`. -/
theorem one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have a0 := h0 j (mem_insert_self j s)
    have a1 := h1 j (mem_insert_self j s)
    have S0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have : (1 - a j) * (1 - ∑ i ∈ s, a i) ≤ (1 - a j) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

/-- `|prod x - 1| <= 2 sum a` when `|x_i - 1| <= a_i` and `sum a <= 1`. -/
theorem prod_near_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (x a : ι → ℝ)
    (hx : ∀ i ∈ s, |x i - 1| ≤ a i) (hs : ∑ i ∈ s, a i ≤ 1) :
    |∏ i ∈ s, x i - 1| ≤ 2 * ∑ i ∈ s, a i := by
  have a0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => (abs_nonneg _).trans (hx i hi)
  have S0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg a0
  have a1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => (single_le_sum a0 hi).trans hs
  have xlo : ∀ i ∈ s, 1 - a i ≤ x i := fun i hi => by linarith [(abs_le.mp (hx i hi)).1]
  have xhi : ∀ i ∈ s, x i ≤ 1 + a i := fun i hi => by linarith [(abs_le.mp (hx i hi)).2]
  have lo : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, x i :=
    (one_sub_sum_le_prod s a a0 a1).trans
      (prod_le_prod₀ (fun i hi => by linarith [a1 i hi]) xlo)
  have hi : ∏ i ∈ s, x i ≤ 1 + 2 * ∑ i ∈ s, a i := by
    have p1 : ∏ i ∈ s, x i ≤ ∏ i ∈ s, (1 + a i) :=
      prod_le_prod₀ (fun i hi => by linarith [xlo i hi, a1 i hi]) xhi
    have p2 : ∏ i ∈ s, (1 + a i) ≤ exp (∑ i ∈ s, a i) := by
      rw [exp_sum]
      exact prod_le_prod₀ (fun i hi => by linarith [a0 i hi]) fun i _ => by
        linarith [add_one_le_exp (a i)]
    have := abs_exp_sub_one_le (x := ∑ i ∈ s, a i) (by rw [abs_of_nonneg S0]; exact hs)
    rw [abs_of_nonneg S0] at this
    linarith [(abs_le.mp this).2]
  rw [abs_le]; constructor <;> linarith

/-- `sum_{p in (z, R]} 400/p^2 <= 800/z`. -/
theorem tail_sum (z R : ℕ) (hz : 1 ≤ z) :
    ∑ p ∈ primesIn (z + 1) R, (400 : ℝ) / (p : ℝ) ^ 2 ≤ 800 / (z : ℝ) := by
  have sub : primesIn (z + 1) R ⊆ Ioo z (R + 1) := by
    intro p hp; have := (mem_filter.mp hp).1; simp only [mem_Icc] at this
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  calc ∑ p ∈ primesIn (z + 1) R, 400 / (p : ℝ) ^ 2
      ≤ ∑ i ∈ Ioo z (R + 1), 400 / (i : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ = 400 * ∑ i ∈ Ioo z (R + 1), ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ 400 * (2 / ((z : ℝ) + 1)) := by gcongr; exact sum_Ioo_inv_sq_le z (R + 1)
    _ ≤ 800 / z := by
        rw [show (400 : ℝ) * (2 / (z + 1)) = 800 / (z + 1) by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hz) (by linarith)

theorem Pz_le (z : ℕ) : ∏ p ∈ primesIn 3 z, Ealm p univ ≤ 2 ^ (18 * 37) * exp 400 := by
  classical
  rw [← prod_filter_mul_prod_filter_not (primesIn 3 z) (fun p => p < 37)]
  have small : ∏ p ∈ (primesIn 3 z).filter (fun p => p < 37), Ealm p univ ≤ 2 ^ (18 * 37) := by
    calc ∏ p ∈ (primesIn 3 z).filter (fun p => p < 37), Ealm p univ
        ≤ ∏ _p ∈ (primesIn 3 z).filter (fun p => p < 37), (2 : ℝ) ^ 18 :=
          prod_le_prod₀ (fun p _ => Ealm_nonneg p univ) fun p _ => Ealm_le p univ
      _ = (2 : ℝ) ^ (18 * ((primesIn 3 z).filter (fun p => p < 37)).card) := by
          rw [prod_const, ← pow_mul]
      _ ≤ 2 ^ (18 * 37) := by
          apply pow_le_pow_right₀ (by norm_num)
          apply Nat.mul_le_mul_left
          calc ((primesIn 3 z).filter (fun p => p < 37)).card ≤ (range 37).card :=
                card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
            _ = 37 := card_range 37
  have large : ∏ p ∈ (primesIn 3 z).filter (fun p => ¬ p < 37), Ealm p univ ≤ exp 400 := by
    set s := (primesIn 3 z).filter (fun p => ¬ p < 37)
    have each : ∀ p ∈ s, Ealm p univ ≤ exp (400 / (p : ℝ) ^ 2) := by
      intro p hp
      obtain ⟨hpI, h37⟩ := mem_filter.mp hp
      have pp := (mem_filter.mp hpI).2
      have := (abs_le.mp (Ealm_near_one pp (by omega) univ)).2
      linarith [add_one_le_exp (400 / (p : ℝ) ^ 2)]
    calc ∏ p ∈ s, Ealm p univ ≤ ∏ p ∈ s, exp (400 / (p : ℝ) ^ 2) :=
          prod_le_prod₀ (fun p _ => Ealm_nonneg p univ) each
      _ = exp (∑ p ∈ s, 400 / (p : ℝ) ^ 2) := (exp_sum _ _).symm
      _ ≤ exp 400 := by
          apply exp_le_exp.mpr
          have sub : s ⊆ Ioo 1 (z + 1) := by
            intro p hp
            have := (mem_filter.mp (mem_filter.mp hp).1).1; simp only [mem_Icc] at this
            exact mem_Ioo.mpr ⟨by omega, by omega⟩
          calc ∑ p ∈ s, 400 / (p : ℝ) ^ 2 ≤ ∑ i ∈ Ioo 1 (z + 1), 400 / (i : ℝ) ^ 2 :=
                sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
            _ = 400 * ∑ i ∈ Ioo 1 (z + 1), ((i : ℝ) ^ 2)⁻¹ := by
                rw [mul_sum]; simp [div_eq_mul_inv]
            _ ≤ 400 * (2 / ((1 : ℕ) + 1 : ℝ)) := by gcongr; exact sum_Ioo_inv_sq_le 1 (z + 1)
            _ = 400 := by norm_num
  have l0 : 0 ≤ ∏ p ∈ (primesIn 3 z).filter (fun p => ¬ p < 37), Ealm p univ :=
    prod_nonneg fun p _ => Ealm_nonneg p univ
  calc _ ≤ (2 : ℝ) ^ (18 * 37) * ∏ p ∈ (primesIn 3 z).filter (fun p => ¬ p < 37), Ealm p univ :=
        mul_le_mul_of_nonneg_right small l0
    _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)

theorem prod_split (z R : ℕ) (hz2 : 2 ≤ z) (hzR : z ≤ R) (σ : Fin 4 × Fin 2 → Bool) :
    ∏ p ∈ primesIn 3 R, Ealm p (if p ≤ z then univ else Sσ σ) =
      (∏ p ∈ primesIn 3 z, Ealm p univ) * ∏ p ∈ primesIn (z + 1) R, Ealm p (Sσ σ) := by
  classical
  have e : primesIn 3 R = primesIn 3 z ∪ primesIn (z + 1) R := by
    ext p; simp only [primesIn, mem_filter, mem_Icc, mem_union]; constructor
    · rintro ⟨⟨a, b⟩, c⟩
      by_cases h : p ≤ z
      · exact Or.inl ⟨⟨a, h⟩, c⟩
      · exact Or.inr ⟨⟨by omega, b⟩, c⟩
    · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩)
      · exact ⟨⟨a, by omega⟩, c⟩
      · exact ⟨⟨by omega, b⟩, c⟩
  have d : Disjoint (primesIn 3 z) (primesIn (z + 1) R) := by
    rw [disjoint_left]; intro p a b
    simp only [primesIn, mem_filter, mem_Icc] at a b; omega
  rw [e, prod_union d]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have : p ≤ z := (mem_Icc.mp (mem_filter.mp hp).1).2
    rw [if_pos this]
  · refine prod_congr rfl fun p hp => ?_
    have : ¬ p ≤ z := by have := (mem_Icc.mp (mem_filter.mp hp).1).1; omega
    rw [if_neg this]

/-- `Forms18` from Lemma 1 of almost.tex. -/
theorem forms18_of_fromTwo (hL1 : Lemma1AlmostFromTwo) : Forms18 := by
  obtain ⟨K, hK, hL⟩ := hL1
  set B0 : ℝ := 2 ^ (18 * 37) * exp 400
  have B00 : 0 ≤ B0 := by positivity
  refine ⟨K * (1 + 1600 * B0), by positivity, ?_⟩
  have tY : Tendsto (fun X : ℕ => log (Y X)) atTop atTop := by
    have : (fun X : ℕ => log (Y X)) = fun X : ℕ => log (X : ℝ) ^ (9 / 10 : ℝ) := by
      funext X; unfold Y; rw [log_exp]
    rw [this]; exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_logX
  filter_upwards [eventually_ge_atTop 800] with z hz
  filter_upwards [hL z (by omega) 1 one_pos, tY.eventually_ge_atTop ((z : ℝ) + 1)] with X ⟨M0, hM0, hMK, hT⟩ hlog
  set Pz := ∏ p ∈ primesIn 3 z, Ealm p univ
  refine ⟨M0 * Pz, fun σ => ?_⟩
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  set V := Y X ^ 7 / (Δ X : ℝ) ^ 6
  have V0 : 0 ≤ V := by have := Y_pos X; positivity
  have zR : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  set R := ⌊log (Y X) ^ (1 : ℝ)⌋₊
  have hzR : z ≤ R := by
    apply Nat.le_floor; rw [rpow_one]; linarith
  have hs := hT σ
  rw [prod_split z R (by omega) hzR σ] at hs
  set Qσ := ∏ p ∈ primesIn (z + 1) R, Ealm p (Sσ σ)
  have hQ : |Qσ - 1| ≤ 1600 / z := by
    have ts := tail_sum z R (by omega)
    have : 800 / (z : ℝ) ≤ 1 := by rw [div_le_one zR]; exact_mod_cast (show 800 ≤ z by omega)
    have pn := prod_near_one (primesIn (z + 1) R) (fun p => Ealm p (Sσ σ)) (fun p => 400 / (p : ℝ) ^ 2)
      (fun p hp => by
        have pp := (mem_filter.mp hp).2
        have := (mem_Icc.mp (mem_filter.mp hp).1).1
        exact Ealm_near_one pp (by omega) (Sσ σ)) (ts.trans this)
    have : 2 * (800 / (z : ℝ)) = 1600 / z := by ring
    linarith
  have Pz0 : 0 ≤ Pz := prod_nonneg fun p _ => Ealm_nonneg p univ
  have PzB : Pz ≤ B0 := Pz_le z
  have err : K * V * log (Y X) ^ (-(1 : ℝ)) ≤ K * V / z := by
    rw [rpow_neg_one]
    have lY : 0 < log (Y X) := by linarith
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ zR (by linarith)
  have mid : |M0 * Pz * Qσ - M0 * Pz| ≤ K * V * B0 * (1600 / z) := by
    rw [show M0 * Pz * Qσ - M0 * Pz = M0 * Pz * (Qσ - 1) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    have : M0 * Pz ≤ K * V * B0 := by
      calc M0 * Pz ≤ (K * V) * B0 := mul_le_mul hMK PzB Pz0 (by positivity)
        _ = K * V * B0 := rfl
    exact mul_le_mul this hQ (abs_nonneg _) (by positivity)
  calc |Tσ z X σ - M0 * Pz|
      ≤ |Tσ z X σ - M0 * (Pz * Qσ)| + |M0 * Pz * Qσ - M0 * Pz| := by
        have := abs_sub_le (Tσ z X σ) (M0 * (Pz * Qσ)) (M0 * Pz)
        rw [show M0 * (Pz * Qσ) = M0 * Pz * Qσ by ring] at this ⊢
        exact this
    _ ≤ K * V / z + K * V * B0 * (1600 / z) := add_le_add (hs.trans err) mid
    _ = K * (1 + 1600 * B0) / z * V := by field_simp

theorem forms18_of (hL1 : Lemma1Almost) : Forms18 :=
  forms18_of_fromTwo hL1.fromTwo

end Review.Almost
