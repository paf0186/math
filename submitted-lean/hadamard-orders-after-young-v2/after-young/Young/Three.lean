import Young.Greedy
import Young.Uniform

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths Real
namespace Young.Explicit.Three

def W : ℕ → ℕ
  | 0 => 377
  | j+1 => 3*W j+2

def G : ℕ → ℕ
  | 0 => 377
  | j+1 => G j+2*W (j+1)+4

theorem W_pos (j : ℕ) : 1 ≤ W j := by cases j <;> rw [W] <;> omega

theorem growth (j : ℕ) : G (j+4) ≤ 4644945*7^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have room : 2*W (j+4)+4 ≤ G (j+4) := by
      change 2*W (j+4)+4 ≤ G (j+3)+2*W (j+4)+4
      omega
    have step : G (j+4+1) ≤ 7*G (j+4) := by
      rw [G,W]; omega
    rw [pow_succ,← mul_assoc]
    exact step.trans (by omega)

theorem comparison (x y : ℝ) (hx : tower 31000 ≤ x) (hy : x/2000 ≤ y) :
    ∃ j : ℕ, 100*y < (2:ℝ)^(bits j) ∧ (G j:ℝ) ≤ 0.98 * logb 2 (log (log y)) :=
  costComparisonAt G 31000 (by decide) (by norm_num [G,W]) growth x y hx hy


set_option exponentiation.threshold 4000 in
theorem allWeak (input : Products 3) (j : ℕ) : WeakAt (W j) j := by
  induction j with
  | zero =>
    intro n hn h
    exact ⟨0,by simp; exact mul_nonneg (by norm_num [delta]) (by positivity),
      by rw [pow_zero,one_mul]; exact greedyBase hn h⟩
  | succ j ih =>
    exact weakStepAt (W_pos j) ih input (by rw [W]; omega) (by rw [W]; omega)
      (by decide) (numericalStep j)

set_option exponentiation.threshold 4000 in
theorem allExact (input : Products 3) (j : ℕ) :
    ∀ n : ℕ, 0 < n → n < 2^(bits j) → PacketAt (G j) n := by
  induction j with
  | zero => exact fun _ hn h => greedyBase hn h
  | succ j ih =>
    rw [G]
    apply exactPacket (W_pos (j+1)) (min_bits j) (next_bits j) _ ih
    intro n hn h
    obtain ⟨e,he,pa⟩ := allWeak input (j+1) n hn h
    refine ⟨e,?_,pa⟩
    have bound : (e:ℝ)*50 ≤ n.log2+1 := by
      linarith only [he,mul_le_mul_of_nonneg_right (delta_bounds (j+1)).2.le
        (by positivity : (0:ℝ) ≤ n.log2+1)]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 50)).mpr (by exact_mod_cast bound)

theorem widths (input : Products 3) (x y : ℝ) (hx : tower 31000 ≤ x)
    (hy : x/2000 ≤ y) :
    ∃ k : ℕ, WidthsThrough ⌊y⌋₊ k ∧ (k:ℝ)+1 ≤ 0.98 * logb 2 (log (log y)) := by
  obtain ⟨j,cover,cost⟩ := comparison x y hx hy
  have gp : 1 ≤ G j := by cases j <;> rw [G] <;> omega
  refine ⟨G j-1,?_,by rw [Nat.cast_sub gp,Nat.cast_one]; linarith⟩
  intro n hn h
  have yp : 0 ≤ y := by
    have xp : 0 < x := lt_of_lt_of_le (by unfold tower; positivity) hx
    linarith
  have le := (Nat.cast_le.mpr h).trans (Nat.floor_le yp)
  have lim : n < 2^(bits j) := by
    exact_mod_cast (show (n:ℝ) < 2^(bits j) by linarith)
  obtain ⟨v,pos,eq,s,col⟩ := allExact input j n hn lim
  exact ⟨v,by omega,certificateWidth s col⟩

theorem cutoff (input : Products 3) (x : ℝ) (hx : tower 31000 ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card := by
  apply cutoff_pos_of_estimates x (lt_of_lt_of_le (by unfold tower; positivity) hx)
  intro y lo hi
  obtain ⟨k,w,cost⟩ := widths input x y hx lo
  obtain ⟨P,re,sz,pr⟩ := est y lo hi k cost
  exact ⟨k,P,w,re,sz,pr⟩

theorem uniform (input : Products 3)
    (est : ∀ x : ℝ, tower 31000 ≤ x →
      ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^29867 ≤ (orders ⌊x⌋₊).card := by
  by_cases hi : tower 31000 ≤ x
  · apply le_trans _ (cutoff input x hi (est x hi)).le
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    exact (show (3264000000:ℝ) ≤ 2^32 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have bound : x < (2:ℝ)^(bits 3) := by
    apply lt_of_lt_of_le (lt_of_not_ge hi)
    rw [show bits 3 = 2^(2^towerIndex : ℕ) by rfl,← tower_eq]
    have h : 31000 ≤ towerIndex := by rw [towerIndex_eq]; decide
    unfold tower
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (pow_le_pow_right₀ (by norm_num) h))
  have g3 : G 3 = 29867 := by decide
  rw [← g3,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
  apply count_multiples hx (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by rw [g3]; decide))
  intro n hn le
  have l := (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^(G 3))).trans le
  have lim : n < 2^(bits 3) := by
    have e := (Nat.cast_le.mpr l).trans (Nat.floor_le (show 0 ≤ x by linarith))
    exact_mod_cast e.trans_lt bound
  obtain ⟨v,pos,eq,s,col⟩ := allExact input 3 n hn lim
  exact largePower (certificateWidth s col) eq.ge

theorem cutoff_of_fourier (input : FourierPower 3) (x : ℝ) (hx : tower 31000 ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card :=
  cutoff (products_of_fourier input) x hx est

theorem uniform_of_fourier (input : FourierPower 3)
    (est : ∀ x : ℝ, tower 31000 ≤ x →
      ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^29867 ≤ (orders ⌊x⌋₊).card :=
  uniform (products_of_fourier input) est x hx

end Young.Explicit.Three
