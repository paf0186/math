import Young.FiniteInput
import Young.Comparison
import Young.PacketStep
import Young.ExactPacket

open ButsonTowers.ShortIntervalBound Real
namespace Young.Explicit

theorem next_bits (j : ℕ) : bits (j+1) ≤ 2^(bits j/130) := by
  match j with
  | 0 => exact le_rfl
  | 1 =>
    exact Nat.pow_le_pow_right (n := 2) (i := secondIndex) (j := bits 1/130) (by decide) (by rw [secondIndex_eq]; decide)
  | 2 =>
    rw [show bits (2+1) = 2^(2^towerIndex : ℕ) by rfl, show bits 2 = 2^secondIndex by rfl]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 130)).mpr
    calc
      _ ≤ 2^towerIndex*2^8 := Nat.mul_le_mul_left _ (by decide)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by rw [towerIndex_eq,secondIndex_eq]; decide)
  | _+3 => exact le_rfl

theorem lower_bits (j : ℕ) : 2^(10*2^j+1) ≤ bits j := by
  match j with
  | 0 => change 2048 ≤ 3900; decide
  | 1 => change 2^21 ≤ (2:ℕ)^30; decide
  | 2 =>
    change 2^41 ≤ (2:ℕ)^secondIndex
    exact Nat.pow_le_pow_right (by decide)  (by rw [secondIndex_eq]; decide)
  | i+3 =>
    obtain ⟨u,hu⟩ : ∃ u : ℕ, u = 5000000 := ⟨_,rfl⟩
    apply le_trans _ (bits_growth u hu i)
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ Nat.lt_two_pow_self.le
    rw [hu,pow_add]
    have h := Nat.pow_le_pow_left (by decide : 2 ≤ 7) i
    have := Nat.one_le_pow i 2 (by decide)
    omega

theorem room_bits (j : ℕ) : 1000*2^j ≤ bits j := by
  apply le_trans _ (lower_bits j)
  calc
    _ ≤ 2^10*2^j := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.lt_two_pow_self (n := j)
      omega

theorem min_bits (j : ℕ) : 3900 ≤ bits j := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    apply le_trans _ (lower_bits (j+1))
    apply le_trans (by decide : 3900 ≤ 2^12)
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_succ]
    have := Nat.one_le_pow j 2 (by decide)
    omega

theorem numericalStep (j s k : ℕ) (t r : ℝ) (hs : bits j < s)
    (ht : ((s:ℝ)-3)/2 < t) (ht2 : 2*t < s) (hr : 64*logb 2 t ≤ r)
    (hk : (k:ℝ)*r ≤ t) :
    delta j * ((s:ℝ)+(2*k+2)) + (2*k+2) ≤ delta (j+1)*s := by
  have h : 2^(7*2^j+2) ≤ s := by
    apply le_trans _ ((lower_bits j).trans hs.le)
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.one_le_pow j 2 (by decide); omega)
  have hs' : (2:ℝ)^(7*2^j:ℕ)*4 ≤ s := by
    rw [pow_add] at h
    exact_mod_cast h
  have tl : (2:ℝ)^(7*2^j:ℕ) ≤ t := by
    have lo : (2:ℝ)^1 ≤ 2^(7*2^j:ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by have := Nat.one_le_pow j 2 (by decide); omega)
    norm_num at lo
    linarith
  have lg := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) tl
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at lg
  push_cast at lg
  have rr : 448*(2:ℝ)^j ≤ r := by linarith
  have sk : (2*k:ℝ)*(448*2^j) ≤ s := by
    linarith [mul_le_mul_of_nonneg_left rr (Nat.cast_nonneg k)]
  have ss : 1000*(2:ℝ)^j ≤ s := by exact_mod_cast (room_bits j).trans hs.le
  have increment : (1.02:ℝ)*(2*k+2) ≤ (s:ℝ)/(200*2^j) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [sk,ss,Nat.cast_nonneg (α := ℝ) s]
  have dif : delta (j+1)*(s:ℝ) = delta j*s + (s:ℝ)/(200*2^j) := by
    unfold delta
    rw [pow_succ]
    field_simp
    ring
  rw [dif]
  linarith only [increment,mul_le_mul_of_nonneg_right (delta_bounds j).2.le
    (by positivity : (0:ℝ) ≤ 2*k+2)]

theorem allWeak (input : SixProducts) (j : ℕ) : Weak j := by
  induction j with
  | zero => exact weak_zero
  | succ j ih => exact weakStep ih input (numericalStep j)

set_option exponentiation.threshold 4000 in
theorem allExact (input : SixProducts) (j : ℕ) :
    ∀ n : ℕ, 0 < n → n < 2^(bits j) → PacketAt (G j) n := by
  induction j with
  | zero =>
    intro n hn h
    have le : onesCount n ≤ 3900 := ones_le (s := 3900) h
    exact packetAt_widen (by change 2*onesCount n-1 ≤ 7801; omega) (binaryPacket hn).2
  | succ j ih =>
    rw [G]
    apply exactPacket (w := W (j+1)) (by have := W_lower (j+1); omega) (min_bits j) (next_bits j) _ ih
    intro n hn h
    obtain ⟨e,he,pa⟩ := allWeak input (j+1) n hn h
    refine ⟨e,?_,pa⟩
    have bound : (e:ℝ)*50 ≤ n.log2+1 := by
      linarith only [he,mul_le_mul_of_nonneg_right (delta_bounds (j+1)).2.le
        (by positivity : (0:ℝ) ≤ n.log2+1)]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 50)).mpr (by exact_mod_cast bound)

theorem smallerWidths (input : SixProducts) (x y : ℝ) (hx : tower 800000 ≤ x)
    (hy : x/2000 ≤ y) :
    ∃ k : ℕ, WidthsThrough ⌊y⌋₊ k ∧ (k:ℝ)+1 ≤ 0.98 * logb 2 (log (log y)) := by
  obtain ⟨j,cover,cost⟩ := costComparison x y hx hy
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

def MomentEstimates (y : ℝ) : Prop :=
  ∀ k : ℕ, (k:ℝ)+1 ≤ 0.98 * logb 2 (log (log y)) →
    ∃ P : Finset ℕ, 10^26 ≤ recip P ∧ (⌊y/64⌋₊:ℝ) + 2*P.card ≤ y ∧
      ∀ p ∈ P, AtPrime y k p

theorem smallerCutoff (input : SixProducts) (x : ℝ) (hx : tower 800000 ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card := by
  apply cutoff_pos_of_estimates x (lt_of_lt_of_le (by unfold tower; positivity) hx)
  intro y lo hi
  obtain ⟨k,w,cost⟩ := smallerWidths input x y hx lo
  obtain ⟨P,re,sz,pr⟩ := est y lo hi k cost
  exact ⟨k,P,w,re,sz,pr⟩

end Young.Explicit
