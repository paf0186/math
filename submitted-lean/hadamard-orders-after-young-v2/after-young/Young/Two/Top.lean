/- Source: claude-six-products and codex-young-two, Young/Two/Top.lean. -/
import Young.Two.PrimeSet

/-! The three representation levels and the resulting Golay bounds. -/

open Real Finset ButsonTowers.ShortIntervalBound
open Young.Explicit.GolayLevels

namespace Young.Window

set_option exponentiation.threshold 2000

/-- Same statement as ReviewMoments.BMOR12, so the count can share this input. -/
noncomputable def x0 (q : ℕ) : ℝ :=
  if q ≤ 100000 then 8 * 10 ^ 9 else Real.exp (0.03 * Real.sqrt q * Real.log q ^ 3)

def BMOR12 : Prop :=
  ∀ (q a : ℕ), 3 ≤ q → a.Coprime q → ∀ x : ℝ, x0 q ≤ x →
    |thetaAP x q a - x / (Nat.totient q : ℝ)| < (1 / 160) * x / Real.log x

theorem thetaFour_of_BMOR12 (h : BMOR12) : ThetaFour := by
  intro a ha x hx
  have hc : a.Coprime 4 := by
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide
  have ht : Nat.totient 4 = 2 := by decide
  have he : x0 4 = 8 * 10 ^ 9 := if_pos (by norm_num)
  simpa only [ht, Nat.cast_ofNat] using h 4 a (by decide) hc x (he.symm ▸ hx)

theorem first_range {B : ℕ} (hB : B ≤ 2 ^ 22) (supply : 2 ^ 18 < B → PrimeSupply) :
    TwoProducts 1391 B := by
  intro G _ small s hs hbc
  apply Filler.cover_two hs
  intro n hn hn' _ hN M hM
  have big := hs.trans_le hn
  have h3 : (3 : ℕ) = 3 ∨ 3 = 6 := Or.inl rfl
  have hnB : 2 * Filler.t 3 n < B := by
    rw [Filler.N_eq' h3 big, Filler.X_eq' h3 big, ← rpow_natCast _ 2,
      ← rpow_mul (by norm_num), ← rpow_natCast _ s] at hN
    have hh := (rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hN
    have hi : (s : ℝ) ≤ B := by exact_mod_cast hbc
    push_cast at hh
    linarith
  have hu : Filler.t 3 n ≤ 2 ^ 21 := by
    have hB' : (B : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hB
    linarith
  obtain ⟨σ,h,hm,hf,hd⟩ := first_setup n big hu fun ht => supply (by
    exact_mod_cast (show (2 : ℝ) ^ 18 < B by linarith))
  have he : σ.Eligible G 1391 := by
    with_reducible_and_instances refine first_eligible σ hd G ?_
    simpa using small
  obtain ⟨few,loss⟩ := full_loss σ hf
  subst n
  rw [← h] at hM ⊢
  exact σ.count_good_window hs hn hn' few loss he M hM

theorem twoProducts_elementary : TwoProducts 1391 (2 ^ 18) :=
  first_range (by norm_num) fun h => (lt_irrefl _ h).elim

theorem twoProducts_of_supply (supply : PrimeSupply) : TwoProducts 1391 (2 ^ 22) :=
  first_range le_rfl fun _ => supply

theorem twoProducts_of_thetaFour (h : ThetaFour) : TwoProducts 1391 (2 ^ 22) :=
  twoProducts_of_supply (supply_of_theta h)

end Young.Window

namespace Young.Filler

theorem twoProducts_first (h : Window.BMOR12) : TwoProducts 1391 (2 ^ 22) :=
  Window.twoProducts_of_thetaFour (Window.thetaFour_of_BMOR12 h)

end Young.Filler

namespace Young.Explicit.GolayLevels

theorem golay_of_BMOR12 (h : Window.BMOR12)
    (base1391 : ∀ n, 0 < n → n < 2 ^ 1391 → PacketAt 141 n)
    (base3900 : ∀ n, 0 < n → n < 2 ^ 3900 → PacketAt 277 n) :
    Golay.Few ∧ Golay.Weak :=
  ⟨golay_few base1391 base3900 (Filler.twoProducts_first h) Filler.twoProducts_middle Filler.twoProducts_cap,
   golay_weak_of_two base1391 base3900 (Filler.twoProducts_first h)
     Filler.twoProducts_middle Filler.twoProducts_cap⟩

end Young.Explicit.GolayLevels
