/- Source: claude-review-base, Young/FM/Bonf.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Exponential

/-! Brun's pure sieve: Bonferroni truncation of inclusion-exclusion at depth
`K`, with the main term `N ∏ (1 - ρ_p)` when the sifted counts are close to
`N ∏_{p ∈ B} ρ_p`. -/

open Finset Real

namespace Young.FM.Bonf

lemma alt_choose (m K : ℕ) :
    ∑ j ∈ range (K+1), (-1:ℝ) ^ j * ((m+1).choose j : ℝ) = (-1) ^ K * (m.choose K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- `|1[m = 0] - ∑_{j ≤ K} (-1)^j C(m, j)| ≤ C(m, K+1)`. -/
lemma bonf_point (m K : ℕ) :
    |(if m = 0 then 1 else 0) - ∑ j ∈ range (K+1), (-1:ℝ) ^ j * (m.choose j : ℝ)| ≤
      (m.choose (K+1) : ℝ) := by
  rcases m with _ | m
  · rw [sum_range_succ']
    simp
  · rw [alt_choose, if_neg (Nat.succ_ne_zero m), zero_sub, abs_neg, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact_mod_cast (Nat.choose_succ_succ m K).symm ▸ Nat.le_add_right _ _

variable {α : Type*}

/-- The number of points of `Rg` meeting every condition indexed by `B`. -/
def cnt (Rg : Finset α) (bad : ℕ → α → Prop) [∀ p x, Decidable (bad p x)] (B : Finset ℕ) : ℕ :=
  (Rg.filter fun x => ∀ p ∈ B, bad p x).card

lemma card_sub_bad (P : Finset ℕ) (bad : ℕ → α → Prop) [∀ p x, Decidable (bad p x)] (x : α)
    (j : ℕ) :
    ∑ B ∈ powersetCard j P, (if ∀ p ∈ B, bad p x then (1:ℝ) else 0) =
      ((P.filter fun p => bad p x).card.choose j : ℝ) := by
  rw [← card_powersetCard, sum_boole]
  congr 2
  ext B
  simp only [mem_filter, mem_powersetCard, subset_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun p hp => ⟨h1 hp, h3 p hp⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun p hp => (h1 hp).1, h2⟩, fun p hp => (h1 hp).2⟩

theorem sieve_bonf (Rg : Finset α) (P : Finset ℕ) (bad : ℕ → α → Prop)
    [∀ p x, Decidable (bad p x)] (K : ℕ) :
    |((Rg.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) -
        ∑ j ∈ range (K+1), (-1:ℝ) ^ j * ∑ B ∈ powersetCard j P, (cnt Rg bad B : ℝ)| ≤
      ∑ B ∈ powersetCard (K+1) P, (cnt Rg bad B : ℝ) := by
  have e1 : ((Rg.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) =
      ∑ x ∈ Rg, (if (P.filter fun p => bad p x).card = 0 then 1 else 0) := by
    rw [← sum_boole]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    simp only [card_eq_zero, filter_eq_empty_iff]
  have e2 : ∀ j, ∑ B ∈ powersetCard j P, (cnt Rg bad B : ℝ) =
      ∑ x ∈ Rg, ((P.filter fun p => bad p x).card.choose j : ℝ) := by
    intro j
    have c : ∀ B, (cnt Rg bad B : ℝ) = ∑ x ∈ Rg, if ∀ p ∈ B, bad p x then (1:ℝ) else 0 :=
      fun B => by simp only [cnt, sum_boole]
    simp only [c]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => card_sub_bad P bad x j
  simp only [e2, e1, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => bonf_point _ K)

/-- `j! e_j(ρ) ≤ (∑ ρ)^j`. -/
lemma esymm_le (P : Finset ℕ) (ρ : ℕ → ℝ) (hρ : ∀ p ∈ P, 0 ≤ ρ p) (j : ℕ) :
    ∑ B ∈ powersetCard j P, ∏ p ∈ B, ρ p ≤ (∑ p ∈ P, ρ p) ^ j / j.factorial := by
  rw [le_div_iff₀ (by exact_mod_cast j.factorial_pos)]
  have key : ∀ j, (∑ B ∈ powersetCard j P, ∏ p ∈ B, ρ p) * j.factorial ≤ (∑ p ∈ P, ρ p) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have s0 : 0 ≤ ∑ p ∈ P, ρ p := sum_nonneg hρ
      -- each (j+1)-set arises from a j-set and one new element in j+1 ways
      have step : (∑ B ∈ powersetCard (j+1) P, ∏ p ∈ B, ρ p) * (j+1) ≤
          (∑ B ∈ powersetCard j P, ∏ p ∈ B, ρ p) * ∑ p ∈ P, ρ p := by
        rw [sum_mul]
        have : ∀ B ∈ powersetCard (j+1) P, (∏ p ∈ B, ρ p) * (j+1) =
            ∑ q ∈ B, (∏ p ∈ B.erase q, ρ p) * ρ q := by
          intro B hB
          rw [mem_powersetCard] at hB
          rw [show ((j:ℝ)+1) = ((B.card : ℕ) : ℝ) by rw [hB.2]; push_cast; ring,
            mul_comm, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun q hq => by rw [mul_comm, mul_prod_erase B ρ hq]
        rw [sum_congr rfl this]
        calc ∑ B ∈ powersetCard (j+1) P, ∑ q ∈ B, (∏ p ∈ B.erase q, ρ p) * ρ q
            = ∑ x ∈ ((powersetCard (j+1) P) ×ˢ P).filter (fun x => x.2 ∈ x.1),
                (∏ p ∈ x.1.erase x.2, ρ p) * ρ x.2 := by
              rw [sum_filter, sum_product]
              refine sum_congr rfl fun B hB => ?_
              rw [← sum_filter]
              congr 1
              ext q
              simp only [mem_filter]
              exact ⟨fun h => ⟨(mem_powersetCard.mp hB).1 h, h⟩, fun h => h.2⟩
          _ = ∑ y ∈ (((powersetCard (j+1) P) ×ˢ P).filter (fun x => x.2 ∈ x.1)).image
                (fun x => (x.1.erase x.2, x.2)), (∏ p ∈ y.1, ρ p) * ρ y.2 := by
              rw [sum_image]
              intro x hx y hy hxy
              simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
              simp only [Prod.mk.injEq] at hxy
              have e : x.1 = y.1 := by
                rw [← insert_erase hx.2, ← insert_erase hy.2, hxy.1, hxy.2]
              exact Prod.ext e hxy.2
          _ ≤ ∑ x ∈ (powersetCard j P) ×ˢ P, (∏ p ∈ x.1, ρ p) * ρ x.2 := by
              refine sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro y hy
                obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
                rw [mem_filter, mem_product, mem_powersetCard] at hx
                rw [mem_product, mem_powersetCard, card_erase_of_mem hx.2, hx.1.1.2]
                exact ⟨⟨(erase_subset _ _).trans hx.1.1.1, rfl⟩, hx.1.2⟩
              · intro y hy _
                rw [mem_product, mem_powersetCard] at hy
                exact mul_nonneg (prod_nonneg fun p hp => hρ p (hy.1.1 hp)) (hρ _ hy.2)
          _ = _ := by rw [sum_product, sum_mul_sum]
      calc (∑ B ∈ powersetCard (j+1) P, ∏ p ∈ B, ρ p) * ((j+1).factorial : ℕ)
          = ((∑ B ∈ powersetCard (j+1) P, ∏ p ∈ B, ρ p) * (j+1)) * j.factorial := by
            push_cast [Nat.factorial_succ]; ring
        _ ≤ ((∑ B ∈ powersetCard j P, ∏ p ∈ B, ρ p) * ∑ p ∈ P, ρ p) * j.factorial :=
            mul_le_mul_of_nonneg_right step (by positivity)
        _ = ((∑ B ∈ powersetCard j P, ∏ p ∈ B, ρ p) * j.factorial) * ∑ p ∈ P, ρ p := by ring
        _ ≤ (∑ p ∈ P, ρ p) ^ j * ∑ p ∈ P, ρ p := mul_le_mul_of_nonneg_right ih s0
        _ = _ := by ring
  exact key j

lemma prod_one_sub_eq (P : Finset ℕ) (ρ : ℕ → ℝ) (M : ℕ) (hM : P.card < M) :
    ∏ p ∈ P, (1 - ρ p) = ∑ j ∈ range M, (-1:ℝ) ^ j * ∑ B ∈ powersetCard j P, ∏ p ∈ B, ρ p := by
  have h1 := prod_add (fun p => -ρ p) (fun _ => (1:ℝ)) P
  simp only [prod_const_one, mul_one] at h1
  rw [show (fun p => 1 - ρ p) = (fun p => -ρ p + 1) by funext p; ring, h1,
    ← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (P.card + 1))
      (fun y hy => by rw [mem_range, Nat.lt_succ_iff]; exact card_le_card (mem_powerset.mp hy))]
  simp only [← powersetCard_eq_filter]
  rw [← sum_range_add_sum_Ico _ (show P.card + 1 ≤ M by omega)]
  have z : ∑ j ∈ Ico (P.card + 1) M, (-1:ℝ) ^ j * ∑ B ∈ powersetCard j P, ∏ p ∈ B, ρ p = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [powersetCard_eq_empty.mpr (by simp at hj; omega), sum_empty, mul_zero]
  rw [z, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [prod_neg, (mem_powersetCard.mp hB).2]

lemma tail_le (s : ℝ) (hs : 0 ≤ s) (K M : ℕ) :
    ∑ j ∈ Ico (K+1) M, s ^ j / j.factorial ≤ s ^ (K+1) / (K+1).factorial * exp s := by
  rcases le_or_gt M (K+1) with h | h
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity
  rw [sum_Ico_eq_sum_range]
  calc ∑ k ∈ range (M - (K + 1)), s ^ (K + 1 + k) / ((K + 1 + k).factorial : ℝ)
      ≤ ∑ k ∈ range (M - (K + 1)), s ^ (K+1) / (K+1).factorial * (s ^ k / k.factorial) := by
        refine sum_le_sum fun k _ => ?_
        rw [pow_add, div_mul_div_comm]
        have f : ((K+1).factorial : ℝ) * k.factorial ≤ (K + 1 + k).factorial := by
          exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (K+1) k)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) f
    _ = s ^ (K+1) / (K+1).factorial * ∑ k ∈ range (M - (K + 1)), s ^ k / k.factorial := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hs _) (by positivity)

/-- Brun's pure sieve with a main term. -/
theorem sieve_main (Rg : Finset α) (P : Finset ℕ) (bad : ℕ → α → Prop)
    [∀ p x, Decidable (bad p x)] (K : ℕ) (N : ℝ) (hN : 0 ≤ N) (ρ : ℕ → ℝ)
    (hρ : ∀ p ∈ P, 0 ≤ ρ p) (η : Finset ℕ → ℝ)
    (hA : ∀ j ∈ range (K+2), ∀ B ∈ powersetCard j P,
      |(cnt Rg bad B : ℝ) - N * ∏ p ∈ B, ρ p| ≤ η B) :
    |((Rg.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) - N * ∏ p ∈ P, (1 - ρ p)| ≤
      2 * N * ((∑ p ∈ P, ρ p) ^ (K+1) / (K+1).factorial * exp (∑ p ∈ P, ρ p)) +
        ∑ j ∈ range (K+2), ∑ B ∈ powersetCard j P, η B := by
  set s := ∑ p ∈ P, ρ p
  have s0 : 0 ≤ s := sum_nonneg hρ
  set T := s ^ (K+1) / (K+1).factorial
  have T0 : 0 ≤ T := by positivity
  set e : ℕ → ℝ := fun j => ∑ B ∈ powersetCard j P, ∏ p ∈ B, ρ p
  have he : ∀ j, e j ≤ s ^ j / j.factorial := fun j => esymm_le P ρ hρ j
  have he0 : ∀ j, 0 ≤ e j := fun j =>
    sum_nonneg fun B hB => prod_nonneg fun p hp => hρ p ((mem_powersetCard.mp hB).1 hp)
  set M := P.card + K + 2
  have hprod := prod_one_sub_eq P ρ M (by omega)
  have hsplit : ∑ j ∈ range M, (-1:ℝ) ^ j * e j =
      ∑ j ∈ range (K+1), (-1:ℝ) ^ j * e j + ∑ j ∈ Ico (K+1) M, (-1:ℝ) ^ j * e j :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  have tail : |∑ j ∈ Ico (K+1) M, (-1:ℝ) ^ j * e j| ≤ T * exp s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans (tail_le s s0 K M))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (he0 j)]
    exact he j
  have bon := sieve_bonf Rg P bad K
  have errj : |∑ j ∈ range (K+1), (-1:ℝ) ^ j * ∑ B ∈ powersetCard j P, (cnt Rg bad B : ℝ) -
      N * ∑ j ∈ range (K+1), (-1:ℝ) ^ j * e j| ≤
        ∑ j ∈ range (K+1), ∑ B ∈ powersetCard j P, η B := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [show (-1:ℝ) ^ j * ∑ B ∈ powersetCard j P, (cnt Rg bad B : ℝ) - N * ((-1) ^ j * e j) =
      (-1) ^ j * ∑ B ∈ powersetCard j P, ((cnt Rg bad B : ℝ) - N * ∏ p ∈ B, ρ p) by
        simp only [e, sum_sub_distrib, mul_sum]; ring_nf; simp only [sum_mul]]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B hB => hA j ?_ B hB)
    simp at hj ⊢; omega
  have top : ∑ B ∈ powersetCard (K+1) P, (cnt Rg bad B : ℝ) ≤
      N * T + ∑ B ∈ powersetCard (K+1) P, η B := by
    have : ∑ B ∈ powersetCard (K+1) P, (cnt Rg bad B : ℝ) ≤
        ∑ B ∈ powersetCard (K+1) P, (N * ∏ p ∈ B, ρ p + η B) :=
      sum_le_sum fun B hB => by
        have := hA (K+1) (by simp) B hB
        linarith [le_abs_self ((cnt Rg bad B : ℝ) - N * ∏ p ∈ B, ρ p)]
    rw [sum_add_distrib, ← mul_sum] at this
    have := mul_le_mul_of_nonneg_left (he (K+1)) hN
    linarith
  have last : ∑ j ∈ range (K+2), ∑ B ∈ powersetCard j P, η B =
      ∑ j ∈ range (K+1), ∑ B ∈ powersetCard j P, η B + ∑ B ∈ powersetCard (K+1) P, η B :=
    sum_range_succ _ _
  rw [hprod, hsplit, last]
  have es : 1 ≤ exp s := one_le_exp s0
  have NT : N * T ≤ N * (T * exp s) := mul_le_mul_of_nonneg_left (by nlinarith) hN
  have Nt := mul_le_mul_of_nonneg_left tail hN
  rw [← abs_of_nonneg hN, ← abs_mul] at Nt
  rw [abs_of_nonneg hN] at Nt
  set X := ((Rg.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) -
    ∑ j ∈ range (K+1), (-1:ℝ) ^ j * ∑ B ∈ powersetCard j P, (cnt Rg bad B : ℝ)
  set W := ∑ j ∈ range (K+1), (-1:ℝ) ^ j * ∑ B ∈ powersetCard j P, (cnt Rg bad B : ℝ) -
    N * ∑ j ∈ range (K+1), (-1:ℝ) ^ j * e j
  set Z := N * ∑ j ∈ Ico (K+1) M, (-1:ℝ) ^ j * e j
  have eq : ((Rg.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) -
      N * (∑ j ∈ range (K+1), (-1:ℝ) ^ j * e j + ∑ j ∈ Ico (K+1) M, (-1:ℝ) ^ j * e j) =
      (X + W) - Z := by simp only [X, W, Z]; ring
  have hX : |X| ≤ N * T + ∑ B ∈ powersetCard (K+1) P, η B := bon.trans top
  rw [eq]
  have a1 := abs_sub (X + W) Z
  have a2 := abs_add_le X W
  linarith

end Young.FM.Bonf
