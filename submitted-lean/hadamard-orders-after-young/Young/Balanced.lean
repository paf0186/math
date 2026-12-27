import Young.BalancedResidues
import Young.BalancedLift
import Young.BalancedStep
import Young.BalancedFinish

open ButsonTowers.ShortIntervalBound Real
namespace Young.Explicit.Balanced

theorem exactPackets (input : BalancedProducts) (res : Residues) : Exact :=
  finish (stages input) (short res)

theorem below_cap {x : ℝ} {m : ℕ} (hx : x ≤ tower m) (hm : m < topIndex) : x < (2:ℝ)^cap := by
  apply lt_of_le_of_lt hx
  rw [tower_eq]
  apply pow_lt_pow_right₀ (by norm_num)
  apply Nat.pow_lt_pow_right (by decide)
  apply Nat.pow_lt_pow_right (by decide)
  exact hm

theorem widths (input : BalancedProducts) (res : Residues) (x y : ℝ)
    (hx : tower 8500 ≤ x) (upper : x ≤ tower 31000) (hy : x/2000 ≤ y) (yx : y ≤ x) :
    WidthsThrough ⌊y⌋₊ 8292 ∧ (8292:ℝ)+1 ≤ 0.98 * logb 2 (log (log y)) := by
  constructor
  · intro n hn h
    have xp : 0 < x := lt_of_lt_of_le (by unfold tower; positivity) hx
    have le := (Nat.cast_le.mpr h).trans (Nat.floor_le (show 0 ≤ y by linarith))
    have lim : n < 2^cap := by exact_mod_cast le.trans_lt (below_cap (yx.trans upper) (by rw [topIndex_eq]; decide))
    obtain ⟨v,pos,eq,s,col⟩ := exactPackets input res n hn lim
    exact ⟨v,by omega,certificateWidth s col⟩
  · have bound := triple_log_lower 8500 (by decide) y (by rw [← tower_eq]; linarith)
    push_cast at bound
    linarith

theorem cutoff (input : BalancedProducts) (res : Residues) (upperInput : Products 3)
    (x : ℝ) (hx : tower 8500 ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card := by
  rcases le_total (tower 31000) x with hi|hi
  · exact Three.cutoff upperInput x hi est
  apply cutoff_pos_of_estimates x (lt_of_lt_of_le (by unfold tower; positivity) hx)
  intro y lo up
  obtain ⟨w,cost⟩ := widths input res x y hx hi lo up
  obtain ⟨P,re,sz,pr⟩ := est y lo up 8292 cost
  exact ⟨8292,P,w,re,sz,pr⟩

theorem uniform (input : BalancedProducts) (res : Residues) (upperInput : Products 3)
    (est : ∀ x : ℝ, tower 8500 ≤ x →
      ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^8293 ≤ (orders ⌊x⌋₊).card := by
  by_cases hi : tower 8500 ≤ x
  · apply le_trans _ (cutoff input res upperInput x hi (est x hi)).le
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    exact (show (3264000000:ℝ) ≤ 2^32 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have bound := below_cap (lt_of_not_ge hi).le (by rw [topIndex_eq]; decide)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
  apply count_multiples hx (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by decide))
  intro n hn le
  have l := (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^8293)).trans le
  have lim : n < 2^cap := by
    have e := (Nat.cast_le.mpr l).trans (Nat.floor_le (show 0 ≤ x by linarith))
    exact_mod_cast e.trans_lt bound
  obtain ⟨v,pos,eq,s,col⟩ := exactPackets input res n hn lim
  exact largePower (certificateWidth s col) eq.ge

theorem residues (input : BalancedProducts) (reps : ResidueProducts (2^32000)) :
    Residues :=
  residues_of_products (stage_two input rfl) reps

theorem cutoff_of_products (input : BalancedProducts) (reps : ResidueProducts (2^32000))
    (upperInput : Products 3) (x : ℝ) (hx : tower 8500 ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card :=
  cutoff input (residues input reps) upperInput x hx est

theorem uniform_of_products (input : BalancedProducts) (reps : ResidueProducts (2^32000))
    (upperInput : Products 3) (est : ∀ x : ℝ, tower 8500 ≤ x →
      ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^8293 ≤ (orders ⌊x⌋₊).card :=
  uniform input (residues input reps) upperInput est x hx

end Young.Explicit.Balanced
