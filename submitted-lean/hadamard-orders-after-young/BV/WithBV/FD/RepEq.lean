/- Source: claude-review-four, Young/FD/RepEq.lean. -/
import WithBV.FD.Rep

/-!
# `Pw` equals the box sum of the eighteen weights
-/

open Finset Real

namespace Young.FD
open Young.Review Young.FM Review.Lemma1
open scoped Classical

theorem sum_nat_int (T : Finset ℕ) (N1 : ℕ) (hT : ∀ n ∈ T, 1 ≤ n ∧ n ≤ N1) (f : ℕ → ℂ) :
    ∑ n ∈ T, f n =
      ∑ m ∈ Icc (-(N1:ℤ)) N1, (if 1 ≤ m ∧ m.toNat ∈ T then f m.toNat else 0) := by
  rw [← sum_filter]
  refine sum_nbij' (fun n => (n:ℤ)) (fun m => m.toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have := hT n hn
    simp only [mem_coe, mem_filter, mem_Icc, Int.toNat_natCast]
    exact ⟨⟨by omega, by omega⟩, by omega, hn⟩
  · intro m hm
    simp only [mem_coe, mem_filter] at hm
    exact hm.2.2
  · intro n _; simp
  · intro m hm
    simp only [mem_coe, mem_filter] at hm
    omega
  · intro n _; simp

theorem Wl_val (w : ℕ → ℝ) (Y : ℝ) (L : ℤ) :
    Wl w Y (L - 1) = if 1 ≤ L ∧ L.toNat ∈ Ls8 Y then (w (L.toNat - 1) : ℂ) else 0 := by
  unfold Wl
  rw [sub_add_cancel]
  by_cases h : 1 ≤ L
  · have e : (L - 1).toNat = L.toNat - 1 := by omega
    rw [e]
    by_cases h2 : L.toNat ∈ Ls8 Y
    · rw [if_pos ⟨by omega, h2⟩, if_pos ⟨h, h2⟩]
    · rw [if_neg (fun h' => h2 h'.2), if_neg (fun h' => h2 h'.2)]
  · rw [if_neg (fun h' => h (by omega)), if_neg (fun h' => h h'.1)]

theorem Wv_two (u : ℕ → ℝ) (Y : ℝ) (v : ℤ) :
    Wv u Y (2 * v - 1) = if 1 ≤ v ∧ v.toNat ∈ Vs4 Y then (u (2 * v.toNat - 1) : ℂ) else 0 := by
  unfold Wv
  have e1 : (2 * v - 1 + 1) / 2 = v := by omega
  have odd : Odd (2 * v - 1) := ⟨v - 1, by ring⟩
  rw [e1]
  by_cases h : 1 ≤ v
  · have e : (2 * v - 1).toNat = 2 * v.toNat - 1 := by omega
    rw [e]
    by_cases h2 : v.toNat ∈ Vs4 Y
    · rw [if_pos ⟨by omega, odd, h2⟩, if_pos ⟨h, h2⟩]
    · rw [if_neg (fun h' => h2 h'.2.2), if_neg (fun h' => h2 h'.2)]
  · rw [if_neg (fun h' => h (by omega)), if_neg (fun h' => h h'.1)]

theorem rngLs8 {Y : ℝ} {L : ℕ} (h : L ∈ Ls8 Y) : 7 * Y ≤ L ∧ (L:ℝ) ≤ 7.01 * Y :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).2.1, (mem_filter.mp (mem_filter.mp h).1).2.2.1⟩
theorem rngVs4 {Y : ℝ} {v : ℕ} (h : v ∈ Vs4 Y) : 5 * Y ≤ v ∧ (v:ℝ) ≤ 5.2 * Y :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).2.1, (mem_filter.mp (mem_filter.mp h).1).2.2.1⟩

theorem Wd_val (u : ℕ → ℝ) {Y : ℝ} (hY : 10 ≤ Y) {L v : ℕ} (hL : L ∈ Ls8 Y) (hv : v ∈ Vs4 Y) :
    Wd u Y (2 * (L:ℤ) - 2 * (v:ℤ) - 1) = (u (2 * L - 2 * v - 1) : ℂ) := by
  have rL := rngLs8 hL
  have rv := rngVs4 hv
  have vL : v + 1 ≤ L := by
    have : (v:ℝ) + 1 ≤ L := by linarith
    exact_mod_cast this
  unfold Wd
  have odd : Odd (2 * (L:ℤ) - 2 * (v:ℤ) - 1) := ⟨(L:ℤ) - v - 1, by ring⟩
  have hle : ((2 * (L:ℤ) - 2 * (v:ℤ) - 1 : ℤ) : ℝ) ≤ 5 * Y := by push_cast; linarith
  have hlo : 3 * Y < ((2 * (L:ℤ) - 2 * (v:ℤ) - 1 : ℤ) : ℝ) := by push_cast; linarith
  rw [if_pos ⟨by omega, odd, hlo, hle⟩]
  congr 2
  omega

/-- The `v`-sum factor of slot `i`. -/
noncomputable def Ti (w : ℕ → ℝ) (z Y : ℝ) (S : Finset (Fin 4 × Bool)) (i : Fin 4)
    (L L' h v : ℤ) : ℂ :=
  Wv (uS w z S (i, false)) Y (2 * v - 1) * Wd (uS w z S (i, false)) Y (2 * L - 2 * v - 1) *
    Wv (uS w z S (i, true)) Y (2 * (v + h) - 1) *
    Wd (uS w z S (i, true)) Y (2 * L' - 2 * (v + h) - 1)

theorem box_form (w : ℕ → ℝ) (z Y : ℝ) (S : Finset (Fin 4 × Bool)) (N1 : ℕ) :
    ∑ x ∈ boxZ 7 N1, ∏ j, Wfd w z Y S j (psiZ coef x j) =
      ∑ L ∈ Icc (-(N1 : ℤ)) N1, ∑ L' ∈ Icc (-(N1 : ℤ)) N1, ∑ h ∈ Icc (-(N1 : ℤ)) N1,
        (Wl w Y (L - 1) * Wl w Y (L' - 1)) * ∏ i : Fin 4, ∑ v ∈ Icc (-(N1 : ℤ)) N1,
          Ti w z Y S i L L' h v := by
  rw [box_mk7, ← box_split N1 (fun L L' _ => Wl w Y (L - 1) * Wl w Y (L' - 1))
    (fun i L L' h v => Ti w z Y S i L L' h v)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod18]
  simp only [(psi_01 _ _ _ _).1, (psi_01 _ _ _ _).2, (psi_slot _ _ _ _ _).1,
    (psi_slot _ _ _ _ _).2.1, (psi_slot _ _ _ _ _).2.2.1, (psi_slot _ _ _ _ _).2.2.2,
    (Wfd_0 w z Y S).1, (Wfd_0 w z Y S).2, (Wfd_slot w z Y S _).1, (Wfd_slot w z Y S _).2.1,
    (Wfd_slot w z Y S _).2.2.1, (Wfd_slot w z Y S _).2.2.2]
  rfl

theorem selw_false (w : ℕ → ℝ) (z : ℝ) (S : Finset (Fin 4 × Bool)) (L L' : ℕ)
    (q : Fin 4 → ℕ × ℕ) (i : Fin 4) :
    selw w z S L L' q (i, false) =
      uS w z S (i, false) (2 * (q i).1 - 1) * uS w z S (i, false) (2 * L - 2 * (q i).1 - 1) := by
  show (if (i, false) ∈ S then Bw z L (q i).1 else Aww w L (q i).1) = _
  unfold uS Bw Aww; split_ifs <;> rfl

theorem selw_true (w : ℕ → ℝ) (z : ℝ) (S : Finset (Fin 4 × Bool)) (L L' : ℕ)
    (q : Fin 4 → ℕ × ℕ) (i : Fin 4) :
    selw w z S L L' q (i, true) =
      uS w z S (i, true) (2 * (q i).2 - 1) * uS w z S (i, true) (2 * L' - 2 * (q i).2 - 1) := by
  show (if (i, true) ∈ S then Bw z L' (q i).2 else Aww w L' (q i).2) = _
  unfold uS Bw Aww; split_ifs <;> rfl

/-- One slot: the sum over `(v, v')` with `v' - v = h` is the integer `v`-sum. -/
theorem slot_eq (w : ℕ → ℝ) (z : ℝ) {Y : ℝ} (hY : 10 ≤ Y) (S : Finset (Fin 4 × Bool))
    (i : Fin 4) {L L' : ℕ} (hL : L ∈ Ls8 Y) (hL' : L' ∈ Ls8 Y) (h : ℤ) (N1 : ℕ)
    (hN : 6 * Y ≤ N1) :
    ∑ p ∈ Vs4 Y ×ˢ Vs4 Y, (((if (p.2 : ℤ) - p.1 = h then 1 else 0) *
        (uS w z S (i, false) (2 * p.1 - 1) * uS w z S (i, false) (2 * L - 2 * p.1 - 1) *
         (uS w z S (i, true) (2 * p.2 - 1) * uS w z S (i, true) (2 * L' - 2 * p.2 - 1))) : ℝ) : ℂ) =
      ∑ v ∈ Icc (-(N1 : ℤ)) N1, Ti w z Y S i L L' h v := by
  set u0 := uS w z S (i, false)
  set u1 := uS w z S (i, true)
  have mV : ∀ n ∈ Vs4 Y, 1 ≤ n ∧ n ≤ N1 := by
    intro n hn
    have := rngVs4 hn
    constructor
    · have : (1:ℝ) ≤ n := by linarith
      exact_mod_cast this
    · have : (n:ℝ) ≤ N1 := by linarith
      exact_mod_cast this
  rw [sum_product]
  -- the inner sum picks `v' = v + h`
  have inner : ∀ v ∈ Vs4 Y, ∑ v' ∈ Vs4 Y, (((if (v' : ℤ) - v = h then 1 else 0) *
        (u0 (2 * v - 1) * u0 (2 * L - 2 * v - 1) * (u1 (2 * v' - 1) * u1 (2 * L' - 2 * v' - 1)))
        : ℝ) : ℂ) =
      if 1 ≤ (v : ℤ) + h ∧ ((v : ℤ) + h).toNat ∈ Vs4 Y then
        ((u0 (2 * v - 1) * u0 (2 * L - 2 * v - 1) *
          (u1 (2 * ((v:ℤ) + h).toNat - 1) * u1 (2 * L' - 2 * ((v:ℤ) + h).toNat - 1)) : ℝ) : ℂ)
      else 0 := by
    intro v _
    by_cases hc : 1 ≤ (v : ℤ) + h ∧ ((v : ℤ) + h).toNat ∈ Vs4 Y
    · rw [if_pos hc, sum_eq_single ((v : ℤ) + h).toNat]
      · rw [if_pos (by omega), one_mul]
      · intro b _ hb; rw [if_neg (by omega), zero_mul, Complex.ofReal_zero]
      · intro hn; exact absurd hc.2 hn
    · rw [if_neg hc]
      refine sum_eq_zero fun b hb => ?_
      rw [if_neg, zero_mul, Complex.ofReal_zero]
      intro he
      apply hc
      have : ((v : ℤ) + h).toNat = b := by omega
      exact ⟨by have := (mV b hb).1; omega, this ▸ hb⟩
  rw [sum_congr rfl inner, sum_nat_int (Vs4 Y) N1 mV]
  refine sum_congr rfl fun v _ => ?_
  unfold Ti
  rw [Wv_two, show 2 * (v + h) - 1 = 2 * (v + h) - 1 from rfl, Wv_two]
  by_cases h1 : 1 ≤ v ∧ v.toNat ∈ Vs4 Y
  · rw [if_pos h1, if_pos h1]
    have hv : (v.toNat : ℤ) = v := by omega
    simp only [hv]
    by_cases h2 : 1 ≤ v + h ∧ (v + h).toNat ∈ Vs4 Y
    · rw [if_pos h2, if_pos h2]
      have d1 := Wd_val u0 hY hL h1.2
      have d2 := Wd_val u1 hY hL' h2.2
      have hv2 : ((v + h).toNat : ℤ) = v + h := by omega
      rw [hv] at d1; rw [hv2] at d2
      rw [d1, d2]
      push_cast
      have e1 : (2 * v.toNat - 1 : ℕ) = 2 * v.toNat - 1 := rfl
      ring
    · rw [if_neg h2, if_neg h2]; simp
  · rw [if_neg h1, if_neg h1]; simp

theorem inner_eq (w : ℕ → ℝ) (z : ℝ) {Y : ℝ} (hY : 10 ≤ Y) (S : Finset (Fin 4 × Bool))
    {L L' : ℕ} (hL : L ∈ Ls8 Y) (hL' : L' ∈ Ls8 Y) (h : ℤ) (N1 : ℕ) (hN : 6 * Y ≤ N1) :
    ((∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y),
        Young.FM.ind h q * ∏ k, selw w z S L L' q k : ℝ) : ℂ) =
      ∏ i : Fin 4, ∑ v ∈ Icc (-(N1 : ℤ)) N1, Ti w z Y S i L L' h v := by
  have e : ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y),
        Young.FM.ind h q * ∏ k, selw w z S L L' q k =
      ∏ i : Fin 4, ∑ p ∈ Vs4 Y ×ˢ Vs4 Y, ((if (p.2 : ℤ) - p.1 = h then 1 else 0) *
        (uS w z S (i, false) (2 * p.1 - 1) * uS w z S (i, false) (2 * L - 2 * p.1 - 1) *
         (uS w z S (i, true) (2 * p.2 - 1) * uS w z S (i, true) (2 * L' - 2 * p.2 - 1)))) := by
    rw [prod_univ_sum]
    refine sum_congr rfl fun q _ => ?_
    unfold Young.FM.ind
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, selw_false, selw_true]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    ring
  rw [e, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  exact slot_eq w z hY S i hL hL' h N1 hN

theorem Ti_zero (w : ℕ → ℝ) (z : ℝ) {Y : ℝ} (hY : 1 ≤ Y) (S : Finset (Fin 4 × Bool))
    (i : Fin 4) (L L' h v : ℤ) (hh : h ∉ Hs Y) : Ti w z Y S i L L' h v = 0 := by
  unfold Ti
  rw [Wv_two, Wv_two]
  by_cases h1 : 1 ≤ v ∧ v.toNat ∈ Vs4 Y
  · by_cases h2 : 1 ≤ v + h ∧ (v + h).toNat ∈ Vs4 Y
    · exfalso; apply hh
      have := v_mem_Hs hY h1.2 h2.2
      have e1 : ((v + h).toNat : ℤ) = v + h := by omega
      have e2 : (v.toNat : ℤ) = v := by omega
      rw [e1, e2] at this; simpa using this
    · rw [if_neg h2]; simp
  · rw [if_neg h1]; simp

/-- The pattern sum `Pw` is the box sum of the eighteen weights. -/
theorem Pw_box (w : ℕ → ℝ) (z : ℝ) {Y : ℝ} (hY : 10 ≤ Y) (S : Finset (Fin 4 × Bool))
    (N1 : ℕ) (hN : 8 * Y ≤ N1) :
    ((Young.FM.Pw w z Y S : ℝ) : ℂ) = ∑ x ∈ boxZ 7 N1, ∏ j, Wfd w z Y S j (psiZ coef x j) := by
  rw [box_form]
  have mL : ∀ n ∈ Ls8 Y, 1 ≤ n ∧ n ≤ N1 := by
    intro n hn
    have := rngLs8 hn
    constructor
    · have : (1:ℝ) ≤ n := by linarith
      exact_mod_cast this
    · have : (n:ℝ) ≤ N1 := by linarith
      exact_mod_cast this
  unfold Young.FM.Pw
  rw [Complex.ofReal_sum, sum_nat_int (Ls8 Y) N1 mL]
  refine sum_congr rfl fun Lz _ => ?_
  rw [Wl_val]
  by_cases hc : 1 ≤ Lz ∧ Lz.toNat ∈ Ls8 Y
  · rw [if_pos hc, if_pos hc]
    have eL : ((Lz.toNat : ℕ) : ℤ) = Lz := by omega
    rw [Complex.ofReal_sum, sum_nat_int (Ls8 Y) N1 mL]
    refine sum_congr rfl fun L'z _ => ?_
    rw [Wl_val]
    by_cases hc' : 1 ≤ L'z ∧ L'z.toNat ∈ Ls8 Y
    · rw [if_pos hc', if_pos hc']
      have eL' : ((L'z.toNat : ℕ) : ℤ) = L'z := by omega
      rw [Complex.ofReal_sum]
      symm
      rw [← sum_subset (show Hs Y ⊆ Icc (-(N1 : ℤ)) N1 from ?_)]
      · refine sum_congr rfl fun h _ => ?_
        rw [Complex.ofReal_mul, inner_eq w z hY S hc.2 hc'.2 h N1 (by linarith), eL, eL']
        push_cast; ring
      · intro h _ hh
        rw [prod_eq_zero (mem_univ (0 : Fin 4)) (sum_eq_zero fun v _ =>
          Ti_zero w z (by linarith) S 0 _ _ h v hh), mul_zero]
      · intro h hh
        unfold Hs at hh
        have := Int.floor_le Y
        have : (⌊Y⌋ : ℝ) ≤ N1 := by linarith
        have : ⌊Y⌋ ≤ (N1 : ℤ) := by exact_mod_cast this
        rw [mem_Icc] at hh ⊢; omega
    · rw [if_neg hc', if_neg hc']; simp
  · rw [if_neg hc, if_neg hc]; simp

end Young.FD
