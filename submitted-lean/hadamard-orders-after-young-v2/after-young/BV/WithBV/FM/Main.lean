/- Source: claude-review-base, Young/FM/Main.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Forms18
import WithBV.FM.Expand
import Mathlib.Analysis.PSeries

/-! `FourthMoment` (four-density.tex (holder), second estimate) from the
draft's Lemma "forms" applied to the eighteen forms. -/

open Finset Filter Real
namespace Young.FM
open Young.Review

/-- The local factor at `p` for the forms `T` carrying a prime weight
(`1` at `p = 2` and at non-primes, where it is not used). -/
noncomputable def locf (p : ℕ) (T : Finset (Fin 18)) : ℝ :=
  if h : p.Prime ∧ p ≠ 2 then by
    haveI : Fact p.Prime := ⟨h.1⟩
    exact (forms18 h.2).ep T
  else 1

lemma locf_bound (p : ℕ) (T : Finset (Fin 18)) : |locf p T - 1| ≤ 5 ^ 18 / (p:ℝ) ^ 2 := by
  unfold locf
  split_ifs with h
  · haveI : Fact p.Prime := ⟨h.1⟩
    refine ((forms18 h.2).ep_bound T).trans ?_
    have : T.card ≤ 18 := by simpa using card_le_univ T
    gcongr
    · norm_num
  · simp; positivity

lemma locf_nonneg (p : ℕ) (T : Finset (Fin 18)) : 0 ≤ locf p T := by
  unfold locf
  split_ifs with h
  · haveI : Fact p.Prime := ⟨h.1⟩
    unfold Family.ep
    have p2 : (2:ℝ) ≤ p := by exact_mod_cast h.1.two_le
    apply div_nonneg _ (by positivity)
    refine sum_nonneg fun x _ => prod_nonneg fun i _ => ?_
    split_ifs
    · exact le_rfl
    · apply div_nonneg <;> linarith
  · norm_num

/-- The two forms of the factor at position `k`. -/
def formsOf (k : Fin 4 × Bool) : Finset (Fin 18) :=
  {⟨2 + 4 * k.1.val + (if k.2 then 2 else 0), by have := k.1.isLt; split_ifs <;> omega⟩,
   ⟨3 + 4 * k.1.val + (if k.2 then 2 else 0), by have := k.1.isLt; split_ifs <;> omega⟩}

/-- Forms carrying a prime weight in pattern `S`: `L-1`, `L'-1`, and the two
forms of every factor not replaced by the model. -/
def lamForms (S : Finset (Fin 4 × Bool)) : Finset (Fin 18) :=
  {0, 1} ∪ (univ.filter (fun k => k ∉ S)).biUnion formsOf

noncomputable def smallP (X : ℝ) : Finset ℕ :=
  (range (⌊log X ^ 12⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

noncomputable def largeP (X : ℝ) : Finset ℕ :=
  (Ioc ⌊log X ^ 12⌋₊ ⌊Yof X⌋₊).filter Nat.Prime

/-- four-density.tex, Lemma "forms", for the pattern sums of the fourth
moment: each equals a common volume factor `V0 ≪ Y^7` times the local
factors (all eighteen forms at odd `p ≤ z`, the prime-weighted ones at
`p > z`; the product is truncated at `Y`, which changes it by `1 + O(1/Y)`),
up to `O(Y^7 (log X)^-13)`. -/
def FormsHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∃ V0 : ℝ, 0 ≤ V0 ∧ V0 ≤ C * Yof X ^ 7 ∧
    ∀ S ∈ (univ : Finset (Fin 4 × Bool)).powerset,
      |P (log X ^ 12) (Yof X) S - V0 * (∏ p ∈ smallP X, locf p univ) *
          ∏ p ∈ largeP X, locf p (lamForms S)| ≤ C * Yof X ^ 7 / log X ^ 13

/-- Products of numbers near one. -/
lemma prod_near_one (Q : Finset ℕ) (a δ : ℕ → ℝ) (hδ : ∀ p ∈ Q, 0 ≤ δ p)
    (ha : ∀ p ∈ Q, |a p| ≤ δ p) :
    |∏ p ∈ Q, (1 + a p) - 1| ≤ exp (∑ p ∈ Q, δ p) - 1 := by
  classical
  have e1 : ∏ p ∈ Q, (1 + a p) - 1 = ∑ J ∈ Q.powerset.erase ∅, ∏ p ∈ J, a p := by
    rw [prod_one_add, ← add_sum_erase _ _ (empty_mem_powerset Q), prod_empty]; ring
  have e2 : ∏ p ∈ Q, (1 + δ p) - 1 = ∑ J ∈ Q.powerset.erase ∅, ∏ p ∈ J, δ p := by
    rw [prod_one_add, ← add_sum_erase _ _ (empty_mem_powerset Q), prod_empty]; ring
  rw [e1]
  calc |∑ J ∈ Q.powerset.erase ∅, ∏ p ∈ J, a p| ≤ ∑ J ∈ Q.powerset.erase ∅, ∏ p ∈ J, δ p := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ => ?_)
        have sub := mem_powerset.mp (mem_of_mem_erase hJ)
        rw [abs_prod]
        exact prod_le_prod₀ (fun p _ => abs_nonneg _) (fun p hp => ha p (sub hp))
    _ = ∏ p ∈ Q, (1 + δ p) - 1 := e2.symm
    _ ≤ exp (∑ p ∈ Q, δ p) - 1 := by
        rw [exp_sum]
        gcongr with p hp
        · exact fun p hp => by linarith [hδ p hp]
        · linarith [add_one_le_exp (δ p)]

lemma sum_inv_sq_largeP (X : ℝ) :
    ∑ p ∈ largeP X, 5 ^ 18 / (p:ℝ) ^ 2 ≤ 5 ^ 18 * (2 / ((⌊log X ^ 12⌋₊ : ℝ) + 1)) := by
  rw [show (∑ p ∈ largeP X, (5:ℝ) ^ 18 / (p:ℝ) ^ 2) = 5 ^ 18 * ∑ p ∈ largeP X, 1 / (p:ℝ) ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  gcongr
  have sub : largeP X ⊆ Ioo ⌊log X ^ 12⌋₊ (⌊Yof X⌋₊ + 1) := by
    intro p hp
    simp only [largeP, mem_filter, mem_Ioc] at hp
    exact mem_Ioo.mpr ⟨hp.1.1, by omega⟩
  calc ∑ p ∈ largeP X, 1 / (p:ℝ) ^ 2 ≤ ∑ p ∈ Ioo ⌊log X ^ 12⌋₊ (⌊Yof X⌋₊ + 1), ((p:ℝ) ^ 2)⁻¹ := by
        simp_rw [one_div]
        exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := sum_Ioo_inv_sq_le _ _

lemma sum_inv_sq_smallP (X : ℝ) : ∑ p ∈ smallP X, 5 ^ 18 / (p:ℝ) ^ 2 ≤ 5 ^ 18 := by
  rw [show (∑ p ∈ smallP X, (5:ℝ) ^ 18 / (p:ℝ) ^ 2) = 5 ^ 18 * ∑ p ∈ smallP X, 1 / (p:ℝ) ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  have sub : smallP X ⊆ Ioo 2 (⌊log X ^ 12⌋₊ + 1) := by
    intro p hp
    simp only [smallP, mem_filter, mem_range] at hp
    have := hp.2.1.two_le
    exact mem_Ioo.mpr ⟨by omega, hp.1⟩
  have : ∑ p ∈ smallP X, 1 / (p:ℝ) ^ 2 ≤ 1 := by
    calc ∑ p ∈ smallP X, 1 / (p:ℝ) ^ 2 ≤ ∑ p ∈ Ioo 2 (⌊log X ^ 12⌋₊ + 1), ((p:ℝ) ^ 2)⁻¹ := by
          simp_rw [one_div]
          exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ 2 / ((2:ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le _ _
      _ ≤ 1 := by norm_num
  nlinarith

theorem fourthMoment_of_forms (hF : FormsHyp) : FourthMoment := by
  obtain ⟨C, C0, ev⟩ := hF
  set K : ℝ := 5 ^ 18
  refine ⟨256 * C + C * exp K * 256 * (4 * K), by positivity, ?_⟩
  have evz : ∀ᶠ X : ℝ in atTop, 4 * K ≤ log X ^ 12 ∧ 1 ≤ log X := by
    have h1 := (tendsto_pow_atTop (by norm_num : (12:ℕ) ≠ 0)).comp tendsto_log_atTop
    filter_upwards [h1.eventually_ge_atTop (4 * K), tendsto_log_atTop.eventually_ge_atTop 1]
      with X a b
    exact ⟨a, b⟩
  filter_upwards [ev, evz] with X ⟨V0, hV0, hV0C, hS⟩ ⟨hz, hL⟩
  set z := log X ^ 12
  set Y := Yof X
  have Y0 : 0 ≤ Y := (exp_pos _).le
  have L0 : 0 < log X := by linarith
  set E0 := ∏ p ∈ smallP X, locf p univ
  set E : Finset (Fin 4 × Bool) → ℝ := fun S => ∏ p ∈ largeP X, locf p (lamForms S)
  set U := (univ : Finset (Fin 4 × Bool)).powerset
  rw [moment_expand]
  -- the main terms cancel to O(1/z)
  have hE : ∀ S, |E S - 1| ≤ 2 * (K * (2 / ((⌊z⌋₊ : ℝ) + 1))) := by
    intro S
    have pn := prod_near_one (largeP X) (fun p => locf p (lamForms S) - 1)
      (fun p => K / (p:ℝ) ^ 2) (fun p _ => by positivity) (fun p _ => locf_bound p _)
    have e : ∀ p, 1 + (locf p (lamForms S) - 1) = locf p (lamForms S) := fun p => by ring
    simp only [e] at pn
    have sb : ∑ p ∈ largeP X, K / (p:ℝ) ^ 2 ≤ K * (2 / ((⌊z⌋₊ : ℝ) + 1)) := sum_inv_sq_largeP X
    have fl : (z:ℝ) ≤ (⌊z⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one z).le
    have small : K * (2 / ((⌊z⌋₊ : ℝ) + 1)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]; linarith
    have s0 : 0 ≤ ∑ p ∈ largeP X, K / (p:ℝ) ^ 2 := sum_nonneg fun _ _ => by positivity
    have := abs_exp_sub_one_le (x := ∑ p ∈ largeP X, K / (p:ℝ) ^ 2)
      (by rw [abs_of_nonneg s0]; linarith)
    rw [abs_of_nonneg s0] at this
    calc |E S - 1| ≤ exp (∑ p ∈ largeP X, K / (p:ℝ) ^ 2) - 1 := pn
      _ ≤ |exp (∑ p ∈ largeP X, K / (p:ℝ) ^ 2) - 1| := le_abs_self _
      _ ≤ 2 * ∑ p ∈ largeP X, K / (p:ℝ) ^ 2 := this
      _ ≤ _ := by gcongr
  have hE0 : 0 ≤ E0 ∧ E0 ≤ exp K := by
    refine ⟨prod_nonneg fun p _ => locf_nonneg p _, ?_⟩
    have pn := prod_near_one (smallP X) (fun p => locf p univ - 1)
      (fun p => K / (p:ℝ) ^ 2) (fun p _ => by positivity) (fun p _ => locf_bound p _)
    have e : ∀ p, 1 + (locf p univ - 1) = locf p univ := fun p => by ring
    simp only [e] at pn
    have hs : ∑ p ∈ smallP X, K / (p:ℝ) ^ 2 ≤ K := sum_inv_sq_smallP X
    have e1 : E0 - 1 ≤ exp (∑ p ∈ smallP X, K / (p:ℝ) ^ 2) - 1 := (abs_le.mp pn).2
    have h2 : exp (∑ p ∈ smallP X, K / (p:ℝ) ^ 2) ≤ exp K := exp_le_exp.mpr hs
    exact ((sub_le_sub_iff_right (1:ℝ)).mp e1).trans h2
  have alt : ∑ S ∈ U, (-1:ℝ) ^ S.card = 0 := by
    have := sum_powerset_neg_one_pow_card_of_nonempty (x := (univ : Finset (Fin 4 × Bool)))
      univ_nonempty
    exact_mod_cast this
  have cardU : (U.card : ℝ) = 256 := by simp [U]
  have hsplit : ∑ S ∈ U, (-1:ℝ) ^ S.card * P z Y S =
      ∑ S ∈ U, (-1:ℝ) ^ S.card * (P z Y S - V0 * E0 * E S) +
        V0 * E0 * ∑ S ∈ U, (-1:ℝ) ^ S.card * (E S - 1) := by
    have : ∑ S ∈ U, (-1:ℝ) ^ S.card * (E S - 1) = ∑ S ∈ U, (-1:ℝ) ^ S.card * E S := by
      rw [show (∑ S ∈ U, (-1:ℝ) ^ S.card * E S) =
        ∑ S ∈ U, (-1:ℝ) ^ S.card * (E S - 1) + ∑ S ∈ U, (-1:ℝ) ^ S.card by
          rw [← sum_add_distrib]; exact sum_congr rfl fun S _ => by ring, alt, add_zero]
    rw [this, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by ring
  have sgn : ∀ S : Finset (Fin 4 × Bool), |(-1:ℝ) ^ S.card| = 1 := fun S => by simp
  have t1 : |∑ S ∈ U, (-1:ℝ) ^ S.card * (P z Y S - V0 * E0 * E S)| ≤ 256 * (C * Y ^ 7 / log X ^ 13) := by
    calc _ ≤ ∑ S ∈ U, |(-1:ℝ) ^ S.card * (P z Y S - V0 * E0 * E S)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ U, C * Y ^ 7 / log X ^ 13 := by
          refine sum_le_sum fun S hSU => ?_
          rw [abs_mul, sgn, one_mul]
          exact hS S hSU
      _ = _ := by rw [sum_const, nsmul_eq_mul, cardU]
  have t2 : |V0 * E0 * ∑ S ∈ U, (-1:ℝ) ^ S.card * (E S - 1)| ≤
      C * Y ^ 7 * exp K * (256 * (2 * (K * (2 / ((⌊z⌋₊ : ℝ) + 1))))) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hV0, abs_of_nonneg hE0.1]
    have s : |∑ S ∈ U, (-1:ℝ) ^ S.card * (E S - 1)| ≤ 256 * (2 * (K * (2 / ((⌊z⌋₊ : ℝ) + 1)))) := by
      calc _ ≤ ∑ S ∈ U, |(-1:ℝ) ^ S.card * (E S - 1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ U, 2 * (K * (2 / ((⌊z⌋₊ : ℝ) + 1))) := by
            refine sum_le_sum fun S _ => ?_
            rw [abs_mul, sgn, one_mul]; exact hE S
        _ = _ := by rw [sum_const, nsmul_eq_mul, cardU]
    have E0b := hE0.2
    have E00 := hE0.1
    have a0 : 0 ≤ |∑ S ∈ U, (-1:ℝ) ^ S.card * (E S - 1)| := abs_nonneg _
    exact mul_le_mul (mul_le_mul hV0C E0b E00 (by positivity)) s a0 (by positivity)
  -- assemble
  have fl : z ≤ (⌊z⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one z).le
  have zpos : 0 < z := by positivity
  have L13 : C * Y ^ 7 / log X ^ 13 ≤ C * Y ^ 7 / z := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc log X ^ 12 = log X ^ 12 * 1 := (mul_one _).symm
      _ ≤ log X ^ 12 * log X := by gcongr
      _ = log X ^ 13 := by ring
  have inv : 2 / ((⌊z⌋₊ : ℝ) + 1) ≤ 2 / z := by
    exact div_le_div_of_nonneg_left (by norm_num) zpos fl
  rw [hsplit]
  show _ ≤ (256 * C + C * exp K * 256 * (4 * K)) * Y ^ 7 / z
  calc _ ≤ |∑ S ∈ U, (-1:ℝ) ^ S.card * (P z Y S - V0 * E0 * E S) +
        V0 * E0 * ∑ S ∈ U, (-1:ℝ) ^ S.card * (E S - 1)| := le_abs_self _
    _ ≤ 256 * (C * Y ^ 7 / log X ^ 13) +
        C * Y ^ 7 * exp K * (256 * (2 * (K * (2 / ((⌊z⌋₊ : ℝ) + 1))))) :=
        (abs_add_le _ _).trans (add_le_add t1 t2)
    _ ≤ 256 * (C * Y ^ 7 / z) + C * Y ^ 7 * exp K * (256 * (2 * (K * (2 / z)))) := by
        gcongr
    _ = (256 * C + C * exp K * 256 * (4 * K)) * Y ^ 7 / z := by
        field_simp; ring

end Young.FM
