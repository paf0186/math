/- Source: claude-review-four, Young/FD/Weights.lean. -/
import WithBV.FD.SlotTotal

/-!
# Support, bounds and slot differences of the eighteen weights
-/

open Finset Real

namespace Young.FD
open Young.Review Young.FM Review.Lemma1
open scoped Classical

/-- The three interval types: `L - 1`, `2v - 1`, `2L - 2v - 1`. -/
noncomputable def XL (Y : ℝ) : ℝ := (⌈7 * Y⌉ : ℝ) - 2
noncomputable def HL (Y : ℝ) : ℝ := 7.01 * Y - 1 - XL Y
noncomputable def XV (Y : ℝ) : ℝ := (⌈10 * Y⌉ : ℝ) - 2
noncomputable def HV (Y : ℝ) : ℝ := 10.4 * Y - 1 - XV Y

theorem iota_odd {X' H : ℝ} {m : ℕ} (hm : m = 8 ∨ m = 2) {n : ℤ} (h : iota X' H m n ≠ 0) :
    Odd n := by
  unfold iota at h
  by_contra ho
  apply h
  have : ¬ (m:ℤ) ∣ n - 1 := by
    rintro ⟨k, hk⟩
    apply ho
    rcases hm with rfl | rfl
    · exact ⟨4 * k, by push_cast at hk; omega⟩
    · exact ⟨k, by push_cast at hk; omega⟩
  rw [if_neg this, mul_zero]

/-- A weight of one of the three types. -/
def IsWt (Y : ℝ) (N : ℕ) (u : ℕ → ℝ) (F : ℤ → ℂ) : Prop :=
  F = Wl u Y ∨ F = Wv u Y ∨ F = Wd u Y

theorem Wfd_shape (z Y : ℝ) (S : Finset (Fin 4 × Bool)) (j : Fin 18) :
    (∀ w, Wfd w z Y S j = Wl w Y) ∨ ∃ k : Fin 4 × Bool,
      (∀ w, Wfd w z Y S j = Wv (uS w z S k) Y) ∨ (∀ w, Wfd w z Y S j = Wd (uS w z S k) Y) := by
  fin_cases j
  all_goals first
    | exact Or.inl fun _ => rfl
    | exact Or.inr ⟨_, Or.inl fun _ => rfl⟩
    | exact Or.inr ⟨_, Or.inr fun _ => rfl⟩

theorem Wfd_types (w : ℕ → ℝ) (z Y : ℝ) (S : Finset (Fin 4 × Bool)) (j : Fin 18) :
    Wfd w z Y S j = Wl w Y ∨ ∃ k : Fin 4 × Bool,
      (Wfd w z Y S j = Wv (uS w z S k) Y ∨ Wfd w z Y S j = Wd (uS w z S k) Y) := by
  rcases Wfd_shape z Y S j with h | ⟨k, h | h⟩
  · exact Or.inl (h w)
  · exact Or.inr ⟨k, Or.inl (h w)⟩
  · exact Or.inr ⟨k, Or.inr (h w)⟩

theorem wt_props {Y : ℝ} (hY : 10 ≤ Y) (N : ℕ) (hN : 11 * Y < N) (u : ℕ → ℝ) (B : ℝ)
    (hu : ∀ m : ℕ, (m:ℝ) ≤ 11 * Y → |u m| ≤ B) (F : ℤ → ℂ)
    (hF : F = Wl u Y ∨ F = Wv u Y ∨ F = Wd u Y) :
    (∀ n, F n ≠ 0 → 0 ≤ n ∧ n < N ∧ Odd n) ∧ ∀ n, ‖F n‖ ≤ B := by
  have c7 := Int.ceil_lt_add_one (7 * Y)
  have c10 := Int.ceil_lt_add_one (10 * Y)
  have c7' := Int.le_ceil (7 * Y)
  have c10' := Int.le_ceil (10 * Y)
  -- each type is `iota * u` with an interval inside `[0, 11Y]`
  obtain ⟨X', H, m, hm, hX, hXH, hFe⟩ : ∃ X' H : ℝ, ∃ m : ℕ, (m = 8 ∨ m = 2) ∧ 0 ≤ X' ∧
      X' + H ≤ 11 * Y ∧ ∀ n, F n = iota X' H m n * (u n.toNat : ℂ) := by
    rcases hF with rfl | rfl | rfl
    · refine ⟨(⌈7 * Y⌉ : ℝ) - 2, 7.01 * Y - 1 - ((⌈7 * Y⌉ : ℝ) - 2), 8, Or.inl rfl, ?_, ?_,
        Wl_iota u hY⟩ <;> linarith
    · refine ⟨(⌈10 * Y⌉ : ℝ) - 2, 10.4 * Y - 1 - ((⌈10 * Y⌉ : ℝ) - 2), 8, Or.inl rfl, ?_, ?_,
        Wv_iota u hY⟩ <;> linarith
    · exact ⟨3 * Y, 2 * Y, 2, Or.inr rfl, by linarith, by linarith, Wd_iota u hY⟩
  constructor
  · intro n hn
    rw [hFe] at hn
    have hi := left_ne_zero_of_mul hn
    obtain ⟨a1, a2⟩ := iota_supp hi
    have n0 : 0 ≤ n := by
      have : (0:ℝ) ≤ n := by linarith
      exact_mod_cast this
    refine ⟨n0, ?_, iota_odd hm hi⟩
    have : (n:ℝ) < N := by linarith
    exact_mod_cast this
  · intro n
    rw [hFe, norm_mul]
    by_cases hi : iota X' H m n = 0
    · rw [hi, norm_zero, zero_mul]
      have := hu 0 (by rw [Nat.cast_zero]; linarith)
      exact le_trans (abs_nonneg _) this
    · obtain ⟨a1, a2⟩ := iota_supp hi
      have n0 : 0 ≤ n := by
        have : (0:ℝ) ≤ n := by linarith
        exact_mod_cast this
      have hb := hu n.toNat (by
        have : ((n.toNat : ℕ) : ℝ) = n := by
          have : ((n.toNat : ℕ) : ℤ) = n := by omega
          exact_mod_cast this
        rw [this]; linarith)
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc ‖iota X' H m n‖ * |u n.toNat| ≤ 1 * B :=
            mul_le_mul (iota_le _ _ _ _) hb (abs_nonneg _) zero_le_one
        _ = B := one_mul B

/-- Support and bounds for all eighteen weights. -/
theorem Wfd_props {Y : ℝ} (hY : 10 ≤ Y) (N : ℕ) (hN : 11 * Y < N) (w : ℕ → ℝ) (z : ℝ)
    (S : Finset (Fin 4 × Bool)) (B : ℝ)
    (hw : ∀ m : ℕ, (m:ℝ) ≤ 11 * Y → |w m| ≤ B) (hz : ∀ m : ℕ, |Cz z m| ≤ B) :
    (∀ i n, Wfd w z Y S i n ≠ 0 → 0 ≤ n ∧ n < N ∧ Odd n) ∧ ∀ i n, ‖Wfd w z Y S i n‖ ≤ B := by
  have each : ∀ i, (∀ n, Wfd w z Y S i n ≠ 0 → 0 ≤ n ∧ n < N ∧ Odd n) ∧
      ∀ n, ‖Wfd w z Y S i n‖ ≤ B := by
    intro i
    rcases Wfd_types w z Y S i with h | ⟨k, h | h⟩
    · exact wt_props hY N hN w B hw _ (Or.inl h)
    · have hu : ∀ m : ℕ, (m:ℝ) ≤ 11 * Y → |uS w z S k m| ≤ B := by
        intro m hm; unfold uS; split_ifs
        · exact hz m
        · exact hw m hm
      exact wt_props hY N hN _ B hu _ (Or.inr (Or.inl h))
    · have hu : ∀ m : ℕ, (m:ℝ) ≤ 11 * Y → |uS w z S k m| ≤ B := by
        intro m hm; unfold uS; split_ifs
        · exact hz m
        · exact hw m hm
      exact wt_props hY N hN _ B hu _ (Or.inr (Or.inr h))
  exact ⟨fun i => (each i).1, fun i => (each i).2⟩

/-- Each slot difference is zero or `iota (lambda - C_R)` of one of the three types. -/
theorem slot_diff {Y : ℝ} (hY : 10 ≤ Y) (z R : ℝ) (S : Finset (Fin 4 × Bool)) (j : Fin 18) :
    (∀ n, Wfd lam z Y S j n - Wfd (Cz R) z Y S j n = 0) ∨
    ∃ X' H : ℝ, ∃ m : ℕ, ((X' = XL Y ∧ H = HL Y ∧ m = 8) ∨ (X' = XV Y ∧ H = HV Y ∧ m = 8) ∨
        (X' = 3 * Y ∧ H = 2 * Y ∧ m = 2)) ∧
      ∀ n, Wfd lam z Y S j n - Wfd (Cz R) z Y S j n =
        iota X' H m n * ((lam n.toNat : ℂ) - Cz R n.toNat) := by
  rcases Wfd_shape z Y S j with h | ⟨k, h | h⟩
  · right
    refine ⟨XL Y, HL Y, 8, Or.inl ⟨rfl, rfl, rfl⟩, fun n => ?_⟩
    rw [h, h, Wl_iota _ hY, Wl_iota _ hY,
      show ((⌈7 * Y⌉ : ℝ) - 2) = XL Y from rfl, show 7.01 * Y - 1 - XL Y = HL Y from rfl]
    ring
  · by_cases hk : k ∈ S
    · left; intro n; rw [h, h]; simp only [uS, if_pos hk, sub_self]
    · right
      refine ⟨XV Y, HV Y, 8, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), fun n => ?_⟩
      rw [h, h]; simp only [uS, if_neg hk]
      rw [Wv_iota _ hY, Wv_iota _ hY,
        show ((⌈10 * Y⌉ : ℝ) - 2) = XV Y from rfl, show 10.4 * Y - 1 - XV Y = HV Y from rfl]
      ring
  · by_cases hk : k ∈ S
    · left; intro n; rw [h, h]; simp only [uS, if_pos hk, sub_self]
    · right
      refine ⟨3 * Y, 2 * Y, 2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), fun n => ?_⟩
      rw [h, h]; simp only [uS, if_neg hk]
      rw [Wd_iota _ hY, Wd_iota _ hY]; ring

end Young.FD
