/- Source: claude-review-base, Young/FM/Model4.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Transfer
import WithBV.FM.Bonf
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The model pattern sum by Brun's pure sieve, with explicit error:
`Pw C_R = 2^18 #Bx ∏_{odd p ≤ R} e_p(T_p) + O(R^18 (Y^7 ρ_K + (K+2) (1+36R^7)^{K+1} Y^6))`,
where `ρ_K = s^{K+1} e^s / (K+1)!` and `s = 18 (1 + log R)`. -/

open Finset Real

namespace Young.FM
open Young.Review Count1

section local_factor
variable {p : ℕ} [Fact p.Prime]

lemma card_univ7 : ((univ : Finset (Fin 7 → ZMod p)).card : ℝ) = (p:ℝ) ^ 7 := by
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring

lemma ep_eq (hp2 : p ≠ 2) (T : Finset (Fin 18)) :
    (forms18 hp2).ep T = ((p:ℝ) / (p - 1)) ^ T.card *
      (1 - ((univ.filter fun x => ∃ i ∈ T, (forms18 hp2).zero i x).card : ℝ) / (p:ℝ) ^ 7) := by
  have p0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold Family.ep
  have e : ∀ x : Fin 7 → ZMod p, ∏ i ∈ T, (if (forms18 hp2).zero i x then 0 else (p:ℝ) / (p - 1)) =
      if ∃ i ∈ T, (forms18 hp2).zero i x then 0 else ((p:ℝ) / (p - 1)) ^ T.card := by
    intro x
    split_ifs with h
    · obtain ⟨i, hi, hz⟩ := h
      exact prod_eq_zero hi (if_pos hz)
    · push_neg at h
      rw [prod_congr rfl fun i hi => if_neg (h i hi), prod_const]
  simp only [e]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7 → ZMod p)))
    (fun x => ∃ i ∈ T, (forms18 hp2).zero i x)
  have c' : ((univ.filter fun x => ¬ ∃ i ∈ T, (forms18 hp2).zero i x).card : ℝ) =
      (p:ℝ) ^ 7 - ((univ.filter fun x => ∃ i ∈ T, (forms18 hp2).zero i x).card : ℝ) := by
    rw [← card_univ7]; rw [← c]; push_cast; ring
  rw [c']
  field_simp

lemma card_bad_le (hp2 : p ≠ 2) (T : Finset (Fin 18)) :
    ((univ.filter fun x => ∃ i ∈ T, (forms18 hp2).zero i x).card : ℝ) ≤ 18 * (p:ℝ) ^ 6 := by
  have p0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have one : ∀ i, ((univ.filter fun x => (forms18 hp2).zero i x).card : ℝ) ≤ (p:ℝ) ^ 6 := by
    intro i
    have := (forms18 hp2).count_K {i}
    simp only [mem_singleton, forall_eq, card_singleton] at this
    rw [show min 1 2 = 1 by rfl, pow_one] at this
    have : ((univ.filter fun x => (forms18 hp2).zero i x).card : ℝ) * p ≤ (p:ℝ) ^ 6 * p := by
      rw [← pow_succ]; exact this
    exact le_of_mul_le_mul_right this p0
  have sub : (univ.filter fun x => ∃ i ∈ T, (forms18 hp2).zero i x) ⊆
      T.biUnion fun i => univ.filter fun x => (forms18 hp2).zero i x := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hx ⊢
    exact hx
  calc _ ≤ ((T.biUnion fun i => univ.filter fun x => (forms18 hp2).zero i x).card : ℝ) := by
        exact_mod_cast card_le_card sub
    _ ≤ ∑ i ∈ T, ((univ.filter fun x => (forms18 hp2).zero i x).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ T, (p:ℝ) ^ 6 := sum_le_sum fun i _ => one i
    _ = T.card * (p:ℝ) ^ 6 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 18 * (p:ℝ) ^ 6 := by
        have : (T.card : ℝ) ≤ 18 := by exact_mod_cast (card_le_univ T).trans (by simp)
        gcongr

end local_factor

lemma mem_PR {R : ℝ} {p : ℕ} : p ∈ PR R ↔ p ≤ ⌊R⌋₊ ∧ p.Prime ∧ p ≠ 2 := by
  simp only [PR, mem_filter, mem_range, Nat.lt_succ_iff]

/-- `ρ_p = #Bad / p^7`. -/
noncomputable def rho (z : ℝ) (S : Finset (Fin 4 × Bool)) (p : ℕ) : ℝ :=
  ((Bad z S p).card : ℝ) / (p:ℝ) ^ 7

lemma locf_eq {z : ℝ} {S : Finset (Fin 4 × Bool)} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    locf p (Tset z S p) = (1 - 1/(p:ℝ))⁻¹ ^ (Tset z S p).card * (1 - rho z S p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have p1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold locf
  rw [dif_pos ⟨hp, hp2⟩, ep_eq hp2]
  have hc : (p:ℝ) / (p - 1) = (1 - 1/(p:ℝ))⁻¹ := by
    have : (p:ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hc]
  unfold rho Bad
  rw [dif_pos ⟨hp, hp2⟩]

lemma rho_le {z : ℝ} {S : Finset (Fin 4 × Bool)} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 ≤ rho z S p ∧ rho z S p ≤ 18 / p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have p0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨by unfold rho; positivity, ?_⟩
  unfold rho Bad; rw [dif_pos ⟨hp, hp2⟩]
  rw [div_le_div_iff₀ (by positivity) p0]
  have := card_bad_le hp2 (Tset z S p)
  calc _ ≤ 18 * (p:ℝ) ^ 6 * p := mul_le_mul_of_nonneg_right this p0.le
    _ = _ := by ring

lemma card_Bad_le {z : ℝ} {S : Finset (Fin 4 × Bool)} {p : ℕ} :
    ((Bad z S p).card : ℝ) ≤ 18 * (p:ℝ) ^ 6 := by
  unfold Bad
  split_ifs with h
  · haveI : Fact p.Prime := ⟨h.1⟩
    exact card_bad_le h.2 _
  · simp only [card_empty, Nat.cast_zero]; positivity

/-- The constant of the model sum in terms of the local normalizations. -/
lemma CS_eq {R z : ℝ} (hz : 2 ≤ z) (hzR : z ≤ R) (S : Finset (Fin 4 × Bool)) :
    CS R z S = 2 ^ 18 * ∏ p ∈ PR R, (1 - 1/(p:ℝ))⁻¹ ^ (Tset z S p).card := by
  have fz : ⌊z⌋₊ ≤ ⌊R⌋₊ := Nat.floor_le_floor hzR
  have z2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have ft : ∀ i, ⌊tS R z S i⌋₊ ≤ ⌊R⌋₊ := fun i => by unfold tS; split_ifs <;> simp [fz]
  have fz' : ∀ i, ⌊z⌋₊ ≤ ⌊tS R z S i⌋₊ := fun i => by unfold tS; split_ifs <;> simp [fz]
  have hPr : ∀ i, Pr (tS R z S i) = (Pr R).filter fun l => l ≤ ⌊tS R z S i⌋₊ := by
    intro i; ext l; simp only [Pr, mem_filter, mem_range]; have := ft i
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h2⟩
  unfold CS
  simp_rw [hPr, prod_filter]
  rw [prod_comm]
  have hins : Pr R = insert 2 (PR R) := by
    ext l; simp only [Pr, PR, mem_insert, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; by_cases l2 : l = 2
      · exact Or.inl l2
      · exact Or.inr ⟨h1, h2, l2⟩
    · rintro (rfl | ⟨h1, h2, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨h1, h2⟩
  rw [hins, prod_insert (by simp [PR])]
  congr 1
  · rw [prod_congr rfl fun i _ => if_pos (by have := fz' i; omega)]
    simp; norm_num
  · refine prod_congr rfl fun p hp => ?_
    rw [mem_PR] at hp
    rw [← prod_filter, prod_const]
    congr 1
    unfold Tset
    split_ifs with hpz
    · rw [filter_true_of_mem fun i _ => (by have := fz' i; omega)]
    · congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      unfold tS
      split_ifs with hi
      · simp [hi]; omega
      · simp [hi]; omega

lemma CS_le {R z : ℝ} (hz : 2 ≤ z) (hzR : z ≤ R) (S : Finset (Fin 4 × Bool)) :
    CS R z S ≤ R ^ 18 := by
  unfold CS
  have : ∀ i, ∏ l ∈ Pr (tS R z S i), (1 - 1/(l:ℝ))⁻¹ ≤ R := by
    intro i
    have t2 : 2 ≤ tS R z S i := by unfold tS; split_ifs <;> linarith
    have f1 : 1 ≤ ⌊tS R z S i⌋₊ := Nat.le_floor (by push_cast; linarith)
    have := prod_inv_le _ f1
    refine this.trans ?_
    have : ((⌊tS R z S i⌋₊ : ℕ) : ℝ) ≤ tS R z S i := Nat.floor_le (by linarith)
    have : tS R z S i ≤ R := by unfold tS; split_ifs <;> linarith
    linarith
  calc _ ≤ ∏ _i : Fin 18, R := prod_le_prod₀ (fun i _ => prod_nonneg fun l hl =>
        factor_nonneg (mem_filter.mp hl).2) fun i _ => this i
    _ = R ^ 18 := by simp

lemma Bx_card_le {Y : ℝ} (hY : 0 ≤ Y) : ((Bx Y).card : ℝ) ≤ (8 * Y + 1) ^ 7 := by
  have : (Bx Y).card ≤ (Il Y).card * (Il Y).card * ((Ks Y).card * (Iv Y).card ^ 4) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_product, card_product, Fintype.card_piFinset, prod_const, card_univ,
      Fintype.card_fin]
  have h1 := card_Il hY
  have h2 := card_Iv hY
  have h3 := card_Ks hY
  calc ((Bx Y).card : ℝ) ≤ (Il Y).card * (Il Y).card * ((Ks Y).card * (Iv Y).card ^ 4) := by
        exact_mod_cast this
    _ ≤ (8 * Y + 1) * (8 * Y + 1) * ((8 * Y + 1) * (8 * Y + 1) ^ 4) := by gcongr
    _ = _ := by ring

lemma odd_dB {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2) : Odd (∏ p ∈ B, p) := by
  rw [Nat.odd_iff, prod_nat_mod]
  rw [prod_congr rfl fun p hp => (Nat.odd_iff.mp ((hB p hp).1.odd_of_ne_two (hB p hp).2))]
  simp

/-- Brun's sieve for the region with the forbidden residues `Bad`. -/
theorem avoid_bound {Y : ℝ} (hY : 0 ≤ Y) (R z : ℝ) (S : Finset (Fin 4 × Bool)) (K : ℕ) :
    |(((Bx Y).filter fun y => ∀ p ∈ PR R, red p y ∉ Bad z S p).card : ℝ) -
        (Bx Y).card * ∏ p ∈ PR R, (1 - rho z S p)| ≤
      2 * (Bx Y).card * ((∑ p ∈ PR R, rho z S p) ^ (K+1) / (K+1).factorial *
          exp (∑ p ∈ PR R, rho z S p)) +
        ∑ j ∈ range (K+2), ∑ B ∈ powersetCard j (PR R),
          (∏ p ∈ B, ((Bad z S p).card : ℝ)) * (100 * (8 * Y + 1) ^ 6) := by
  have hρ : ∀ p ∈ PR R, 0 ≤ rho z S p := fun p hp => by unfold rho; positivity
  have := Bonf.sieve_main (Bx Y) (PR R) (fun p y => red p y ∈ Bad z S p) K
    ((Bx Y).card : ℝ) (Nat.cast_nonneg _) (rho z S) hρ
    (fun B => (∏ p ∈ B, ((Bad z S p).card : ℝ)) * (100 * (8 * Y + 1) ^ 6)) ?_
  · exact this
  intro j _ B hB
  have hBP : ∀ p ∈ B, p.Prime ∧ p ≠ 2 := fun p hp => by
    have := (mem_powersetCard.mp hB).1 hp
    rw [mem_PR] at this; exact this.2
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => (hBP p hp).1
  have e1 : (Bonf.cnt (Bx Y) (fun p y => red p y ∈ Bad z S p) B : ℝ) =
      (((Bx Y).filter fun y => red (dB B) y ∈ OmegaB B hBp (Bad z S)).card : ℝ) := by
    unfold Bonf.cnt
    congr 2
    exact filter_congr fun y _ => (red_mem_OmegaB B hBp (Bad z S) y).symm
  have hodd : Odd (dB B) := by rw [dB_eq]; exact odd_dB hBP
  have oc := omega_count hY hodd (OmegaB B hBp (Bad z S))
  rw [card_OmegaB] at oc
  have e2 : ((∏ p ∈ B, (Bad z S p).card : ℕ) : ℝ) * ((Bx Y).card : ℝ) / (dB B : ℝ) ^ 7 =
      ((Bx Y).card : ℝ) * ∏ p ∈ B, rho z S p := by
    rw [dB_eq]
    unfold rho
    push_cast
    rw [prod_div_distrib, ← prod_pow]
    have : (∏ p ∈ B, (p:ℝ) ^ 7) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => by
      have := (hBp p hp).pos; positivity
    field_simp
  rw [e1, ← e2]
  push_cast at oc ⊢
  exact oc

/-- `∑_{p ≤ R} 1/p ≤ 1 + log R`. -/
lemma sum_PR_inv {R : ℝ} (hR : 1 ≤ R) : ∑ p ∈ PR R, 1 / (p:ℝ) ≤ 1 + log R := by
  have sub : PR R ⊆ Icc 1 ⌊R⌋₊ := by
    intro p hp; rw [mem_PR] at hp; exact mem_Icc.mpr ⟨hp.2.1.one_lt.le, hp.1⟩
  calc ∑ p ∈ PR R, 1 / (p:ℝ) ≤ ∑ n ∈ Icc 1 ⌊R⌋₊, 1 / (n:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ = (harmonic ⌊R⌋₊ : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    _ ≤ 1 + log ⌊R⌋₊ := harmonic_le_one_add_log _
    _ ≤ 1 + log R := by
        have f1 : (1:ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hR)
        gcongr
        exact Nat.floor_le (by linarith)

lemma rhoK_mono {K : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ (K+1) / (K+1).factorial * exp a ≤ b ^ (K+1) / (K+1).factorial * exp b := by
  have hb : 0 ≤ b := ha.trans hab
  exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity))
    (exp_le_exp.mpr hab) (exp_pos _).le (by positivity)

/-- The explicit model estimate. -/
theorem model_explicit {Y : ℝ} (hY : 1 ≤ Y) {R z : ℝ} (hz : 2 ≤ z) (hzR : z ≤ R)
    (S : Finset (Fin 4 × Bool)) (K : ℕ) :
    |Pw (Cz R) z Y S - 2 ^ 18 * (Bx Y).card * ∏ p ∈ PR R, locf p (Tset z S p)| ≤
      R ^ 18 * (2 * (8 * Y + 1) ^ 7 * ((18 * (1 + log R)) ^ (K+1) / (K+1).factorial *
          exp (18 * (1 + log R))) +
        (K + 2) * (1 + 36 * R ^ 7) ^ (K+1) * (100 * (8 * Y + 1) ^ 6)) := by
  have R1 : 1 ≤ R := by linarith
  have Y0 : 0 ≤ Y := by linarith
  rw [model_sum hY hzR S]
  have main : 2 ^ 18 * ((Bx Y).card : ℝ) * ∏ p ∈ PR R, locf p (Tset z S p) =
      CS R z S * (((Bx Y).card : ℝ) * ∏ p ∈ PR R, (1 - rho z S p)) := by
    rw [CS_eq hz hzR]
    rw [prod_congr rfl fun p hp => locf_eq (mem_PR.mp hp).2.1 (mem_PR.mp hp).2.2, prod_mul_distrib]
    ring
  rw [main, ← mul_sub, abs_mul]
  have CS0 : 0 ≤ CS R z S := prod_nonneg fun i _ => prod_nonneg fun l hl =>
    factor_nonneg (mem_filter.mp hl).2
  rw [abs_of_nonneg CS0]
  refine mul_le_mul (CS_le hz hzR S) ((avoid_bound Y0 R z S K).trans ?_) (abs_nonneg _)
    (by positivity)
  -- bounds on the two error terms
  have hs : ∑ p ∈ PR R, rho z S p ≤ 18 * (1 + log R) := by
    calc ∑ p ∈ PR R, rho z S p ≤ ∑ p ∈ PR R, 18 * (1 / (p:ℝ)) :=
          sum_le_sum fun p hp => by
            have := (rho_le (z := z) (S := S) (mem_PR.mp hp).2.1 (mem_PR.mp hp).2.2).2
            rw [mul_one_div]; exact this
      _ = 18 * ∑ p ∈ PR R, 1 / (p:ℝ) := by rw [mul_sum]
      _ ≤ _ := by gcongr; exact sum_PR_inv R1
  have s0 : 0 ≤ ∑ p ∈ PR R, rho z S p :=
    sum_nonneg fun p hp => (rho_le (z := z) (S := S) (mem_PR.mp hp).2.1 (mem_PR.mp hp).2.2).1
  have t1 : 2 * ((Bx Y).card : ℝ) * ((∑ p ∈ PR R, rho z S p) ^ (K+1) / (K+1).factorial *
      exp (∑ p ∈ PR R, rho z S p)) ≤ 2 * (8 * Y + 1) ^ 7 * ((18 * (1 + log R)) ^ (K+1) /
        (K+1).factorial * exp (18 * (1 + log R))) := by
    have b1 := Bx_card_le Y0
    have b2 := rhoK_mono (K := K) s0 hs
    have p1 : 0 ≤ (∑ p ∈ PR R, rho z S p) ^ (K+1) / (K+1).factorial *
        exp (∑ p ∈ PR R, rho z S p) := by positivity
    have := mul_le_mul b1 b2 p1 (by positivity)
    linarith
  have M : ∑ p ∈ PR R, ((Bad z S p).card : ℝ) ≤ 36 * R ^ 7 := by
    calc ∑ p ∈ PR R, ((Bad z S p).card : ℝ) ≤ ∑ _p ∈ PR R, 18 * R ^ 6 :=
          sum_le_sum fun p hp => card_Bad_le.trans (by
            have : (p:ℝ) ≤ R := (Nat.cast_le.mpr (mem_PR.mp hp).1).trans (Nat.floor_le (by linarith))
            have : (0:ℝ) ≤ p := Nat.cast_nonneg _
            gcongr)
      _ = (PR R).card * (18 * R ^ 6) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (R + 1) * (18 * R ^ 6) := by
          gcongr
          have : (PR R).card ≤ ⌊R⌋₊ + 1 := (card_filter_le _ _).trans (card_range _).le
          have : ((PR R).card : ℝ) ≤ ⌊R⌋₊ + 1 := by exact_mod_cast this
          linarith [Nat.floor_le (by linarith : (0:ℝ) ≤ R)]
      _ ≤ 36 * R ^ 7 := by nlinarith [pow_pos (by linarith : (0:ℝ) < R) 6]
  have t2 : ∑ j ∈ range (K+2), ∑ B ∈ powersetCard j (PR R),
      (∏ p ∈ B, ((Bad z S p).card : ℝ)) * (100 * (8 * Y + 1) ^ 6) ≤
        (K + 2) * (1 + 36 * R ^ 7) ^ (K+1) * (100 * (8 * Y + 1) ^ 6) := by
    simp_rw [← sum_mul]
    gcongr
    calc ∑ j ∈ range (K+2), ∑ B ∈ powersetCard j (PR R), ∏ p ∈ B, ((Bad z S p).card : ℝ)
        ≤ ∑ j ∈ range (K+2), (∑ p ∈ PR R, ((Bad z S p).card : ℝ)) ^ j / j.factorial :=
          sum_le_sum fun j _ => Bonf.esymm_le _ _ (fun p _ => Nat.cast_nonneg _) j
      _ ≤ ∑ _j ∈ range (K+2), (1 + 36 * R ^ 7) ^ (K+1) := by
          refine sum_le_sum fun j hj => ?_
          have hj' : j ≤ K + 1 := by simp at hj; omega
          have m0 : 0 ≤ ∑ p ∈ PR R, ((Bad z S p).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
          calc (∑ p ∈ PR R, ((Bad z S p).card : ℝ)) ^ j / j.factorial
              ≤ (∑ p ∈ PR R, ((Bad z S p).card : ℝ)) ^ j :=
                div_le_self (by positivity) (by exact_mod_cast j.factorial_pos)
            _ ≤ (1 + 36 * R ^ 7) ^ j := by gcongr; linarith
            _ ≤ (1 + 36 * R ^ 7) ^ (K+1) :=
                pow_le_pow_right₀ (by nlinarith [pow_pos (by linarith : (0:ℝ) < R) 7]) hj'
      _ = (K + 2) * (1 + 36 * R ^ 7) ^ (K+1) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  linarith

end Young.FM
