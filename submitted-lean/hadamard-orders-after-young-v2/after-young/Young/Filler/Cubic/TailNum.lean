/- Source: claude-six-products, Young/Three/TailNum.lean. -/
import Young.Filler.Cubic.Tail

/-!
# three.tex Section 2: the numbers for the box sum

For box `(i,j)` choose the least `l` with `2^(j+1) 4^i ≤ D0^2 b^l` and `J = (i+1)/r`.
Then (6) gives `boxE ≤ 2^((i+1)/16) 8930 r 2^(.064(i+j))`, so each term is at most
`r 2^(26 - (i+j)/4)`, and the sum over `i + j ≥ τ - 1` is below `2^-13`.
-/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

theorem r_le_t (hb : σ.Basic) : (σ.r' : ℝ) ≤ t σ.h σ.m := by
  have hk : (1 : ℝ) ≤ σ.k := by exact_mod_cast hb.k_pos
  nlinarith [hb.kr_le, σ.r_pos hb]

theorem two_pow_i_le (hb : σ.Basic) {i : ℕ} (hi : i ≤ σ.I0) : (i : ℝ) ≤ 0.4 * t σ.h σ.m := by
  have h1 : 2 ^ i ≤ σ.Q₀ := by
    have hQ : 0 < σ.Q₀ := by exact_mod_cast σ.Q₀_pos hb
    exact (Nat.pow_le_pow_right (by norm_num) hi).trans (Nat.pow_log_le_self 2 hQ.ne')
  have h2 : (2 : ℝ) ^ (i : ℝ) ≤ 2 ^ (0.4 * t σ.h σ.m) := by
    rw [rpow_natCast]
    calc (2 : ℝ) ^ i ≤ σ.Q₀ := by exact_mod_cast h1
      _ ≤ Q σ.h σ.m := σ.Q₀_le hb
      _ = 2 ^ (0.4 * t σ.h σ.m) := by
          unfold Q; rw [hb.X_eq, ← rpow_mul (by norm_num), mul_comm]
  exact (rpow_le_rpow_left_iff (by norm_num)).mp h2

theorem log_D0_le (hb : σ.Basic) : 1 + Real.log σ.D0 ≤ 2 * σ.r' := by
  have hD0 := σ.atoms_D0_pos hb
  have hr := hb.r_ge
  have hb2 : (σ.b : ℝ) ≤ 2 ^ (σ.r' + 1) := by
    have : (σ.b : ℝ) ≤ 2 * P0 σ.h σ.m := by exact_mod_cast σ.b_le
    rw [σ.P0_cast] at this; rw [pow_succ]; linarith
  have h1 : σ.D0 < 2 ^ (2 * σ.r' + 2) := by
    calc σ.D0 < (σ.b : ℝ) ^ 2 := hb.D0_lt
      _ ≤ (2 ^ (σ.r' + 1)) ^ 2 := by gcongr
      _ = 2 ^ (2 * σ.r' + 2) := by rw [← pow_mul]; ring_nf
  have h2 : Real.log σ.D0 < (2 * σ.r' + 2 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_lt_log hD0 h1
  have h3 := Real.log_two_lt_d9
  have h4 : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hr
  push_cast at h2
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

theorem Z_le (hb : σ.Basic) : 808 * t σ.h σ.m ^ 2 / σ.r' ≤ (2 : ℝ) ^ (0.032 * (σ.r' : ℝ)) := by
  have ht := σ.t_le_rpow hb
  have htp := σ.atoms_t_pos hb
  have hr : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
  have hrp : (0 : ℝ) < σ.r' := by linarith
  have hsq : (1.4 : ℝ) ≤ 2 ^ (0.5 : ℝ) := by
    rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have h808 : 808 / (σ.r' : ℝ) ≤ (2 : ℝ) ^ (0.00075 * (σ.r' : ℝ)) := by
    calc 808 / (σ.r' : ℝ) ≤ 808 / 690 := by gcongr
      _ ≤ 1.4 := by norm_num
      _ ≤ 2 ^ (0.5 : ℝ) := hsq
      _ ≤ (2 : ℝ) ^ (0.00075 * (σ.r' : ℝ)) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht2 : t σ.h σ.m ^ 2 ≤ (2 : ℝ) ^ ((σ.r' : ℝ) / 32) := by
    calc t σ.h σ.m ^ 2 ≤ ((2 : ℝ) ^ ((σ.r' : ℝ) / 64)) ^ 2 := by gcongr
      _ = 2 ^ ((σ.r' : ℝ) / 32) := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf
  calc 808 * t σ.h σ.m ^ 2 / σ.r' = (808 / σ.r') * t σ.h σ.m ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ (0.00075 * (σ.r' : ℝ)) * 2 ^ ((σ.r' : ℝ) / 32) := by gcongr
    _ = (2 : ℝ) ^ (0.032 * (σ.r' : ℝ)) := by rw [← rpow_add (by norm_num)]; ring_nf

set_option maxHeartbeats 1000000 in
/-- The bound for one box. -/
theorem box_term (hb : σ.Basic) {i j : ℕ} (hi : i ≤ σ.I0) (hj : j ≤ σ.J0) :
    σ.wt3 i j * σ.boxE i j ≤
      σ.r' * (2 : ℝ) ^ (26 - (3 / 16 : ℝ) * ((σ.τ : ℝ) - 1) - ((i + j : ℕ) : ℝ) / 16) := by
  classical
  have hr690 : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
  have hrp : (0 : ℝ) < σ.r' := by linarith
  have htp := σ.atoms_t_pos hb
  have ht1900 := hb.t_gt
  have hD0 := σ.atoms_D0_pos hb
  have hbpos : (0 : ℝ) < σ.b := by exact_mod_cast σ.atoms_b_pos hb
  unfold wt3
  split_ifs with hτ
  swap
  · rw [zero_mul]; positivity
  -- the choice of `l`
  have hQ := σ.Q_ge hb
  have hQp := σ.Q_pos hb
  have hNQ := σ.N_eq_Q hb
  have hD2 : ((2 ^ i : ℕ) : ℝ) ≤ Q σ.h σ.m := by
    have hQ0 : 0 < σ.Q₀ := by exact_mod_cast σ.Q₀_pos hb
    have : 2 ^ i ≤ σ.Q₀ :=
      (Nat.pow_le_pow_right (by norm_num) hi).trans (Nat.pow_log_le_self 2 hQ0.ne')
    exact (show ((2 ^ i : ℕ) : ℝ) ≤ σ.Q₀ by exact_mod_cast this).trans (σ.Q₀_le hb)
  have hL2 : (2 : ℝ) ^ j ≤ 1 + 2 * Q σ.h σ.m := by
    have h0 : 0 < ⌊1 + 2 * Q σ.h σ.m⌋₊ := Nat.floor_pos.mpr (by linarith)
    have : 2 ^ j ≤ ⌊1 + 2 * Q σ.h σ.m⌋₊ :=
      (Nat.pow_le_pow_right (by norm_num) hj).trans (Nat.pow_log_le_self 2 h0.ne')
    exact (show (2 : ℝ) ^ j ≤ ⌊1 + 2 * Q σ.h σ.m⌋₊ by exact_mod_cast this).trans
      (Nat.floor_le (by linarith))
  have hNs := σ.N_split hb (l := σ.k + σ.k) (m := 0) (by omega)
  rw [pow_zero, mul_one] at hNs
  have hcube : (2 : ℝ) ^ (j + 1) * ((2 ^ i : ℕ) : ℝ) ^ 2 ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ (σ.k + σ.k) := by
    rw [← hNs, hNQ]
    have hQ1 : (16 : ℝ) ≤ Q σ.h σ.m := le_trans (by norm_num) hQ
    have hQQ : (256 : ℝ) ≤ Q σ.h σ.m * Q σ.h σ.m := by nlinarith only [hQ1]
    have h3 : 2 * (1 + 2 * Q σ.h σ.m) ≤ Q σ.h σ.m ^ 3 := by nlinarith only [hQ1, hQQ]
    have h4 := mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num : (0 : ℝ) ≤ 2))
      (pow_le_pow_left₀ (by positivity) hD2 2) (by positivity) (by positivity)
    calc (2 : ℝ) ^ (j + 1) * ((2 ^ i : ℕ) : ℝ) ^ 2 = 2 * 2 ^ j * ((2 ^ i : ℕ) : ℝ) ^ 2 := by
          rw [pow_succ]; ring
      _ ≤ 2 * (1 + 2 * Q σ.h σ.m) * Q σ.h σ.m ^ 2 := h4
      _ ≤ Q σ.h σ.m ^ 3 * Q σ.h σ.m ^ 2 := by gcongr
      _ = Q σ.h σ.m ^ 5 := by ring
  have hex : ∃ l, (2 : ℝ) ^ (j + 1) * ((2 ^ i : ℕ) : ℝ) ^ 2 ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ l :=
    ⟨σ.k + σ.k, hcube⟩
  set l := Nat.find hex
  have hlspec : (2 : ℝ) ^ (j + 1) * ((2 ^ i : ℕ) : ℝ) ^ 2 ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ l :=
    Nat.find_spec hex
  have hl2k : l ≤ σ.k + σ.k := Nat.find_min' hex hcube
  set m := σ.k + σ.k - l
  have hlm : l + m = σ.k + σ.k := by omega
  -- `r l ≤ 2(i+j)`
  have hrl : σ.r' * l ≤ 2 * (i + j) := by
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · rw [h0, mul_zero]; exact Nat.zero_le _
    · have hmin := Nat.find_min hex (show l - 1 < l by omega)
      rw [not_le] at hmin
      have hP : (2 : ℝ) ^ σ.r' ≤ σ.b := by
        rw [← σ.P0_cast]; exact_mod_cast hb.P0_lt_b.le
      have hP' := σ.P0_ge_two_pow hb
      have h1 : (2 : ℝ) ^ (σ.r' * (l + 1)) ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ (l - 1) := by
        calc (2 : ℝ) ^ (σ.r' * (l + 1)) = (2 ^ σ.r') ^ 2 * (2 ^ σ.r') ^ (l - 1) := by
              rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
              rw [show l + 1 = 2 + (l - 1) by omega, Nat.mul_add, Nat.mul_comm σ.r' 2]
          _ ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ (l - 1) := by gcongr
      have h2 : (2 : ℝ) ^ (j + 1) * ((2 ^ i : ℕ) : ℝ) ^ 2 = 2 ^ (j + 1 + 2 * i) := by
        push_cast; rw [← pow_mul, ← pow_add]; ring_nf
      have h3 : (2 : ℝ) ^ (σ.r' * (l + 1)) < 2 ^ (j + 1 + 2 * i) := by
        rw [← h2]; linarith
      have h4 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h3
      have := hb.r_ge
      rw [Nat.mul_add, Nat.mul_one] at h4; omega
  -- `J`
  set J := (i + 1) / σ.r'
  have hDJ : 2 * 2 ^ i ≤ P0 σ.h σ.m ^ (J + 1) := by
    unfold P0
    rw [← pow_succ', ← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have := hb.r_ge
    have := Nat.lt_mul_div_succ (i + 1) (show 0 < σ.r' by omega)
    exact this.le
  have hrJ : σ.r' * J ≤ i + 1 := Nat.mul_div_le (i + 1) σ.r'
  -- (6)
  have hbox := σ.box hb (l := l) (m := m) (J := J) (D := 2 ^ i) hlm Nat.one_le_two_pow hDJ
    (L := 2 ^ (j + 1)) (by positivity) hlspec
  have hboxE : σ.boxE i j ≤ ((m + 1) * (404 * t σ.h σ.m * (J + 1))) ^ J *
      (27 * (m + 1) ^ J / 0.98) *
        (162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ l) := by
    unfold boxE; exact hbox
  -- the factors
  have hi4 := σ.two_pow_i_le hb hi
  have hm1 : (m : ℝ) + 1 ≤ t σ.h σ.m := by
    have hkr := hb.kr_le
    have : (m : ℝ) ≤ 2 * σ.k := by exact_mod_cast (show m ≤ 2 * σ.k by omega)
    have hk : (σ.k : ℝ) * 690 ≤ t σ.h σ.m := le_trans (by gcongr) hkr
    linarith only [this, hk, ht1900]
  have hJr : (J : ℝ) * 690 ≤ i + 1 := by
    have : ((σ.r' * J : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hrJ
    push_cast at this
    nlinarith only [hr690, this, (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hJ1 : 404 * ((J : ℝ) + 1) ≤ t σ.h σ.m := by linarith only [ht1900, hJr, hi4]
  have hA : ((m + 1) * (404 * t σ.h σ.m * (J + 1))) ^ J * (m + 1) ^ J ≤
      (2 : ℝ) ^ ((((i + 1 : ℕ) : ℝ)) / 16) := by
    have hbase : ((m : ℝ) + 1) * (404 * t σ.h σ.m * (J + 1)) * ((m : ℝ) + 1) ≤
        (2 : ℝ) ^ ((σ.r' : ℝ) / 16) := by
      have ht4 : t σ.h σ.m ^ 4 ≤ (2 : ℝ) ^ ((σ.r' : ℝ) / 16) := by
        calc t σ.h σ.m ^ 4 ≤ ((2 : ℝ) ^ ((σ.r' : ℝ) / 64)) ^ 4 := by
              gcongr; exact σ.t_le_rpow hb
          _ = 2 ^ ((σ.r' : ℝ) / 16) := by
              rw [← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf
      have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      calc ((m : ℝ) + 1) * (404 * t σ.h σ.m * (J + 1)) * ((m : ℝ) + 1)
          = ((m : ℝ) + 1) * ((m : ℝ) + 1) * t σ.h σ.m * (404 * ((J : ℝ) + 1)) := by ring
        _ ≤ t σ.h σ.m * t σ.h σ.m * t σ.h σ.m * t σ.h σ.m := by gcongr
        _ = t σ.h σ.m ^ 4 := by ring
        _ ≤ _ := ht4
    rw [← mul_pow]
    calc (((m : ℝ) + 1) * (404 * t σ.h σ.m * (J + 1)) * ((m : ℝ) + 1)) ^ J
        ≤ ((2 : ℝ) ^ ((σ.r' : ℝ) / 16)) ^ J := by
          gcongr
      _ = (2 : ℝ) ^ ((σ.r' : ℝ) * J / 16) := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ ((((i + 1 : ℕ) : ℝ)) / 16) := by
          apply rpow_le_rpow_of_exponent_le (by norm_num)
          have : ((σ.r' * J : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hrJ
          push_cast at this ⊢; linarith
  have hZl : (808 * t σ.h σ.m ^ 2 / σ.r') ^ l ≤ (2 : ℝ) ^ (0.064 * ((i + j : ℕ) : ℝ)) := by
    calc (808 * t σ.h σ.m ^ 2 / σ.r') ^ l ≤ ((2 : ℝ) ^ (0.032 * (σ.r' : ℝ))) ^ l := by
          gcongr; exact σ.Z_le hb
      _ = (2 : ℝ) ^ (0.032 * (σ.r' : ℝ) * l) := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (0.064 * ((i + j : ℕ) : ℝ)) := by
          apply rpow_le_rpow_of_exponent_le (by norm_num)
          have : ((σ.r' * l : ℕ) : ℝ) ≤ ((2 * (i + j) : ℕ) : ℝ) := by exact_mod_cast hrl
          push_cast at this ⊢; linarith
  have hlog := σ.log_D0_le hb
  have hB : σ.boxE i j ≤ (2 : ℝ) ^ ((((i + 1 : ℕ) : ℝ)) / 16) * (27 / 0.98 * 324) * σ.r' *
      (2 : ℝ) ^ (0.064 * ((i + j : ℕ) : ℝ)) := by
    refine hboxE.trans ?_
    have e : ((m + 1) * (404 * t σ.h σ.m * (J + 1))) ^ J * (27 * (m + 1) ^ J / 0.98) *
        (162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ l) =
        (((m + 1) * (404 * t σ.h σ.m * (J + 1))) ^ J * (m + 1) ^ J) * (27 / 0.98) *
          (162 * (1 + Real.log σ.D0)) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ l := by ring
    rw [e]
    have hlog0 : 0 ≤ 162 * (1 + Real.log σ.D0) := by
      have h690 : (1 : ℝ) ≤ 2 ^ 690 := one_le_pow₀ (by norm_num)
      have := Real.log_nonneg (show (1 : ℝ) ≤ σ.D0 by linarith [σ.D0_ge hb])
      linarith
    calc _ ≤ (2 : ℝ) ^ ((((i + 1 : ℕ) : ℝ)) / 16) * (27 / 0.98) * (162 * (2 * σ.r')) *
          (2 : ℝ) ^ (0.064 * ((i + j : ℕ) : ℝ)) := by
          gcongr
      _ = _ := by ring
  -- combine the exponents
  have hn : (σ.τ : ℝ) - 1 ≤ ((i + j : ℕ) : ℝ) := by
    have : σ.τ ≤ i + j + 1 := by omega
    have : (σ.τ : ℝ) ≤ ((i + j + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have hi' : ((i + 1 : ℕ) : ℝ) ≤ ((i + j : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hw : ((2 : ℝ) ^ (i + j)) ^ (-0.39 : ℝ) = (2 : ℝ) ^ (-0.39 * ((i + j : ℕ) : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf
  rw [hw]
  have hc : (27 / 0.98 * 324 : ℝ) ≤ 2 ^ (13.13 : ℝ) := by
    have : (2 : ℝ) ^ (13 : ℝ) * 2 ^ (0.13 : ℝ) = 2 ^ (13.13 : ℝ) := by
      rw [← rpow_add (by norm_num)]; norm_num
    rw [← this]
    have h13 : (2 : ℝ) ^ (13 : ℝ) = 8192 := by norm_num
    have h013 : (1.09 : ℝ) ≤ 2 ^ (0.13 : ℝ) := by
      have h1 : (1.09 : ℝ) ^ (100 : ℕ) ≤ 2 ^ (13 : ℕ) := by norm_num
      have h2 : ((2 : ℝ) ^ (0.13 : ℝ)) ^ (100 : ℕ) = 2 ^ (13 : ℕ) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      refine le_of_pow_le_pow_left₀ (n := 100) (by decide) (by positivity) ?_
      rw [h2]; exact h1
    rw [h13]; linarith only [h013]
  calc 2 ^ 12 * (2 : ℝ) ^ (-0.39 * ((i + j : ℕ) : ℝ)) * σ.boxE i j
      ≤ 2 ^ 12 * (2 : ℝ) ^ (-0.39 * ((i + j : ℕ) : ℝ)) *
          ((2 : ℝ) ^ ((((i + 1 : ℕ) : ℝ)) / 16) * (2 : ℝ) ^ (13.13 : ℝ) * σ.r' *
            (2 : ℝ) ^ (0.064 * ((i + j : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hB.trans ?_) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = σ.r' * (2 : ℝ) ^ (12 + -0.39 * ((i + j : ℕ) : ℝ) + (((i + 1 : ℕ) : ℝ)) / 16 + 13.13 +
          0.064 * ((i + j : ℕ) : ℝ)) := by
        rw [rpow_add (by norm_num), rpow_add (by norm_num), rpow_add (by norm_num),
          rpow_add (by norm_num), show (2 : ℝ) ^ (12 : ℝ) = 2 ^ 12 by norm_num]
        ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hrp.le
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith only [hi', hn, Nat.cast_nonneg (α := ℝ) (i + j)]

/-- The sum over boxes. -/
theorem tail_sum (hb : σ.Basic) :
    ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j * σ.boxE i j ≤ 2 ^ (-13 : ℝ) := by
  have hr690 : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
  set y : ℝ := (2 : ℝ) ^ (-(1 / 16 : ℝ))
  have hy0 : 0 ≤ y := by positivity
  have hy16 : y ^ (16 : ℕ) = 1 / 2 := by
    simp only [y]; rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have hy1 : y ≤ 23 / 24 := by
    by_contra h; rw [not_le] at h
    have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (16 : ℕ) ≠ 0)
    rw [hy16] at this; norm_num at this
  have hgeo : ∀ K : ℕ, ∑ i ∈ range K, y ^ i ≤ 24 := by
    intro K
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hy0 (by linarith)
    rw [Finset.range_eq_Ico]
    refine this.trans ?_
    rw [pow_zero, div_le_iff₀ (by linarith)]; linarith
  set C := σ.r' * (2 : ℝ) ^ (26 - (3 / 16 : ℝ) * ((σ.τ : ℝ) - 1))
  have hC0 : 0 ≤ C := by positivity
  have hterm : ∀ i j : ℕ, i ≤ σ.I0 → j ≤ σ.J0 → σ.wt3 i j * σ.boxE i j ≤ C * (y ^ i * y ^ j) := by
    intro i j hi hj
    refine (σ.box_term hb hi hj).trans (le_of_eq ?_)
    simp only [C, y]
    rw [← pow_add, ← rpow_natCast, ← rpow_mul (by norm_num), mul_assoc, ← rpow_add (by norm_num)]
    congr 2; push_cast; ring
  calc ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j * σ.boxE i j
      ≤ ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), C * (y ^ i * y ^ j) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj =>
          hterm i j (by rw [mem_range] at hi; omega) (by rw [mem_range] at hj; omega)
    _ = C * ((∑ i ∈ range (σ.I0 + 1), y ^ i) * ∑ j ∈ range (σ.J0 + 1), y ^ j) := by
        rw [sum_mul_sum, mul_sum]; simp_rw [mul_sum]
    _ ≤ C * (24 * 24) := by
        gcongr <;> exact hgeo _
    _ ≤ 2 ^ (-13 : ℝ) := by
        simp only [C]
        -- `r ≤ 2^(r/64)` and `τ ≥ r/2 - 41/2`
        have hlr : logb 2 (σ.r' : ℝ) ≤ (σ.r' : ℝ) / 64 := by
          have := logb_le_lin (show (0 : ℝ) < σ.r' by linarith); linarith
        have hrl2 : (2 : ℝ) ^ (logb 2 (σ.r' : ℝ)) = σ.r' :=
          rpow_logb (by norm_num) (by norm_num) (by linarith)
        have hrr : (σ.r' : ℝ) ≤ 2 ^ ((σ.r' : ℝ) / 64) :=
          calc (σ.r' : ℝ) = 2 ^ (logb 2 (σ.r' : ℝ)) := hrl2.symm
            _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) hlr
        have hτ : (σ.r' : ℝ) / 2 - 41 / 2 ≤ σ.τ := by
          have h1 : σ.r' ≤ 2 * (σ.r' / 2) + 1 := by omega
          have h2 : σ.τ + 20 = σ.r' / 2 := by unfold τ; have := hb.r_ge; omega
          have : (σ.r' : ℝ) ≤ 2 * ((σ.τ : ℝ) + 20) + 1 := by
            have : σ.r' ≤ 2 * (σ.τ + 20) + 1 := by omega
            exact_mod_cast this
          linarith
        have h576 : (24 * 24 : ℝ) ≤ 2 ^ (10 : ℝ) := by norm_num
        calc σ.r' * (2 : ℝ) ^ (26 - (3 / 16 : ℝ) * ((σ.τ : ℝ) - 1)) * (24 * 24)
            ≤ 2 ^ ((σ.r' : ℝ) / 64) * (2 : ℝ) ^ (26 - (3 / 16 : ℝ) * ((σ.τ : ℝ) - 1)) *
                2 ^ (10 : ℝ) := by gcongr
          _ = 2 ^ ((σ.r' : ℝ) / 64 + (26 - (3 / 16 : ℝ) * ((σ.τ : ℝ) - 1)) + 10) := by
              rw [rpow_add (by norm_num), rpow_add (by norm_num)]
          _ ≤ 2 ^ (-13 : ℝ) := by
              apply rpow_le_rpow_of_exponent_le (by norm_num)
              nlinarith

end Setup
end Young.Filler
