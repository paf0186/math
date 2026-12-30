/- Source: claude-six-products and codex-young-two, Young/Two/Tail4.lean. -/
import Young.Filler.Cubic.TailNum
import Young.Filler.Cubic.Tail

/-!
# two.tex (11): the fourth moment of `U` on the arcs beyond `d(1+|u|) ≤ T`

`|U|^4 ≤ w(i,j)^2 |U|^2` on box `(i,j)`, `w(i,j) ≤ 2^12 2^(-.39(i+j))`, and
`w · boxE ≤ r 2^(25.3 - .26(i+j))`, so each box contributes `r 2^(37.3 - .65(i+j))`.
-/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

set_option maxHeartbeats 1000000 in
/-- The bound for one box, without the split of the exponent. -/
theorem box_term' (hb : σ.Basic) {i j : ℕ} (hi : i ≤ σ.I0) (hj : j ≤ σ.J0) :
    σ.wt3 i j * σ.boxE i j ≤ σ.r' * (2 : ℝ) ^ (25.3 - 0.26 * ((i + j : ℕ) : ℝ)) := by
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


/-- Pointwise bound on the fourth power on the tail of an arc. -/
theorem tail_point4 (hb : σ.Basic) (hd3 : σ.ArcDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hdQ : d ≤ σ.Q₀) (hg : Int.gcd a d = 1) (u : ℝ) (hu : |u| ≤ 2 * Q σ.h σ.m)
    (hT : σ.Tc ≤ d * (1 + |u|)) :
    ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 4 ≤ ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 d) j ^ 2 *
      (Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1))).indicator
        (fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2) u := by
  set i := Nat.log 2 d
  set n := ⌊1 + |u|⌋₊
  set j := Nat.log 2 n
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; linarith [abs_nonneg u])
  have hjn : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnj : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hj1 : (2 : ℝ) ^ j ≤ 1 + |u| :=
    le_trans (by exact_mod_cast hjn) (Nat.floor_le (by positivity))
  have hj2 : 1 + |u| < (2 : ℝ) ^ (j + 1) := by
    have := Nat.lt_floor_add_one (1 + |u|)
    have h2 : ((n : ℕ) : ℝ) + 1 ≤ 2 ^ (j + 1) := by exact_mod_cast hnj
    linarith
  have hid : 2 ^ i ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hdi : d < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hi1 : (2 : ℝ) ^ i ≤ d := by exact_mod_cast hid
  have hi2 : (d : ℝ) < 2 ^ (i + 1) := by exact_mod_cast hdi
  have hJ : j ≤ σ.J0 := by
    unfold J0
    exact Nat.log_mono_right (Nat.floor_le_floor (by linarith))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdQ' : (d : ℝ) ≤ Q σ.h σ.m := (show (d : ℝ) ≤ σ.Q₀ by exact_mod_cast hdQ).trans (σ.Q₀_le hb)
  -- the box meets `d(1+|u|) ≥ T`
  have hτ : σ.τ < i + j + 2 := by
    have h1 : (2 : ℝ) ^ σ.τ < 2 ^ (i + j + 2) := by
      calc (2 : ℝ) ^ σ.τ = σ.Tc := rfl
        _ ≤ d * (1 + |u|) := hT
        _ < 2 ^ (i + 1) * 2 ^ (j + 1) := mul_lt_mul'' hi2 hj2 hd0.le (by positivity)
        _ = 2 ^ (i + j + 2) := by rw [← pow_add]; ring_nf
    exact (pow_lt_pow_iff_right₀ (by norm_num)).mp h1
  -- the decay (3)
  have hU : ‖σ.U (a / d + u / N σ.h σ.m)‖ ≤ σ.wt3 i j := by
    unfold wt3; rw [if_pos hτ]
    have hle : (2 : ℝ) ^ (i + j) ≤ d * (1 + |u|) := by
      rw [pow_add]; exact mul_le_mul hi1 hj1 (by positivity) hd0.le
    exact (hd3 a d u hd hdQ' hg hu).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)) (by norm_num))
  have hin : u ∈ Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1)) := by
    rw [Set.mem_Icc]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
  have hterm : ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 4 ≤ σ.wt3 i j ^ 2 *
      (Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1))).indicator
      (fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2) u := by
    rw [Set.indicator_of_mem hin]
    have h2 : ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 ≤ σ.wt3 i j ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hU 2
    calc ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 4 =
        ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 * ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 := by ring
      _ ≤ σ.wt3 i j ^ 2 * ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 := by gcongr
  refine hterm.trans (single_le_sum (f := fun j => σ.wt3 i j ^ 2 *
      (Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1))).indicator
        (fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2) u) (fun j _ => ?_) (mem_range.mpr (by omega)))
  exact mul_nonneg (pow_nonneg (σ.wt3_nonneg _ _) 2)
    (Set.indicator_nonneg (fun v _ => by positivity) u)


/-- The fourth power on the tail of one arc, bounded by the energies of its boxes. -/
theorem tail_center4 (hb : σ.Basic) (hd3 : σ.ArcDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hdQ : d ≤ σ.Q₀) (hg : Int.gcd a d = 1) :
    (∫ u in -(2 * Q σ.h σ.m)..-σ.ℓc d, ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 4) +
        ∫ u in σ.ℓc d..(2 * Q σ.h σ.m), ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 4 ≤
      ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 d) j ^ 2 *
        ∫ u in -(2 ^ (j + 1) : ℝ)..(2 ^ (j + 1) : ℝ), ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 := by
  set A := 2 * Q σ.h σ.m
  set ℓ := σ.ℓc d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ := σ.Q_pos hb
  have hℓ0 : 0 ≤ ℓ := by
    simp only [ℓ, ℓc]; split_ifs with h
    · rw [sub_nonneg, le_div_iff₀ hd0, one_mul, σ.Tc_eq]; exact_mod_cast h
    · exact le_rfl
  have hℓA : ℓ ≤ A := by
    simp only [ℓ, ℓc, A]; split_ifs with h
    · have : σ.Tc / d ≤ σ.Tc := div_le_self σ.Tc_pos.le (by exact_mod_cast hd)
      have h2 : σ.Tc ≤ Q σ.h σ.m := by rw [σ.Tc_eq]; exact σ.Tn_le_Q hb
      linarith
    · linarith
  have hreg : ∀ u, ℓ ≤ |u| → σ.Tc ≤ d * (1 + |u|) := by
    intro u hu
    simp only [ℓ, ℓc] at hu
    split_ifs at hu with h
    · have : σ.Tc / d ≤ 1 + |u| := by linarith
      rwa [div_le_iff₀ hd0, mul_comm] at this
    · have h1 : σ.Tc < d := by rw [σ.Tc_eq]; exact_mod_cast (not_le.mp h)
      nlinarith [abs_nonneg u]
  set g : ℝ → ℝ := fun u => ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 d) j ^ 2 *
      (Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1))).indicator
        (fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2) u
  have hcU : Continuous fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2 :=
    (σ.continuous_U.comp (by fun_prop)).norm.pow 2
  have hc4 : Continuous fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 4 :=
    (σ.continuous_U.comp (by fun_prop)).norm.pow 4
  have hgi : Integrable g := integrable_finsetSum _ fun j _ =>
    ((hcU.integrableOn_Icc).integrable_indicator measurableSet_Icc).const_mul _
  have hg0 : ∀ u, 0 ≤ g u := fun u => sum_nonneg fun j _ =>
    mul_nonneg (pow_nonneg (σ.wt3_nonneg _ _) 2) (Set.indicator_nonneg (fun v _ => by positivity) u)
  have gi : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y => hgi.intervalIntegrable
  have b1 : ∫ u in -A..-ℓ, ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 4 ≤ ∫ u in -A..-ℓ, g u := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc4.intervalIntegrable _ _) (gi _ _)
      fun u hu => ?_
    have h1 : ℓ ≤ |u| := by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
    have h2 : |u| ≤ A := by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
    exact σ.tail_point4 hb hd3 a d hd hdQ hg u h2 (hreg u h1)
  have b2 : ∫ u in ℓ..A, ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 4 ≤ ∫ u in ℓ..A, g u := by
    refine intervalIntegral.integral_mono_on hℓA (hc4.intervalIntegrable _ _) (gi _ _)
      fun u hu => ?_
    have h1 : ℓ ≤ |u| := by rw [abs_of_nonneg (by linarith [hu.1])]; exact hu.1
    have h2 : |u| ≤ A := by rw [abs_of_nonneg (by linarith [hu.1])]; exact hu.2
    exact σ.tail_point4 hb hd3 a d hd hdQ hg u h2 (hreg u h1)
  have hmid : 0 ≤ ∫ u in -ℓ..ℓ, g u := intervalIntegral.integral_nonneg (by linarith) fun u _ => hg0 u
  have hall : ∫ u in -A..A, g u ≤ ∫ u, g u := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)
  have hsum : ∫ u, g u = ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 d) j ^ 2 *
      ∫ u in -(2 ^ (j + 1) : ℝ)..(2 ^ (j + 1) : ℝ), ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 := by
    rw [integral_finsetSum _ fun j _ =>
      ((hcU.integrableOn_Icc).integrable_indicator measurableSet_Icc).const_mul _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le
        (by linarith [show (0 : ℝ) < 2 ^ (j + 1) by positivity])]
  rw [← hsum]
  calc _ ≤ (∫ u in -A..-ℓ, g u) + ∫ u in ℓ..A, g u := add_le_add b1 b2
    _ ≤ (∫ u in -A..-ℓ, g u) + (∫ u in -ℓ..ℓ, g u) + ∫ u in ℓ..A, g u := by linarith
    _ = ∫ u in -A..A, g u := by
        rw [intervalIntegral.integral_add_adjacent_intervals (gi _ _) (gi _ _),
          intervalIntegral.integral_add_adjacent_intervals (gi _ _) (gi _ _)]
    _ ≤ ∫ u, g u := hall

/-- The fourth power on the tails of all arcs. -/
theorem tail_total4 (hb : σ.Basic) (hd3 : σ.ArcDecay) :
    ∑ p ∈ centers σ.Q₀,
      ((∫ u in -(2 * Q σ.h σ.m)..-σ.ℓc p.1, ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 4) +
        ∫ u in σ.ℓc p.1..(2 * Q σ.h σ.m), ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 4) ≤
      ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j ^ 2 * σ.boxE i j := by
  classical
  set F : (Σ _ : ℕ, ℕ) → ℕ → ℝ := fun p j =>
    ∫ u in -(2 ^ (j + 1) : ℝ)..(2 ^ (j + 1) : ℝ), ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2
  have hF0 : ∀ p j, 0 ≤ F p j := fun p j =>
    intervalIntegral.integral_nonneg (by linarith [show (0 : ℝ) < 2 ^ (j + 1) by positivity])
      fun u _ => by positivity
  have step1 : ∀ p ∈ centers σ.Q₀,
      (∫ u in -(2 * Q σ.h σ.m)..-σ.ℓc p.1, ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 4) +
        (∫ u in σ.ℓc p.1..(2 * Q σ.h σ.m), ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 4) ≤
      ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 p.1) j ^ 2 * F p j := by
    intro p hp
    rw [mem_centers] at hp
    obtain ⟨⟨hd1, hdQ⟩, -, hco⟩ := hp
    have hg : Int.gcd (p.2 : ℤ) p.1 = 1 := by simpa [Int.gcd] using hco
    have := σ.tail_center4 hb hd3 (p.2 : ℤ) p.1 hd1 hdQ hg
    simpa only [Int.cast_natCast] using this
  have hmaps : ∀ p ∈ centers σ.Q₀, Nat.log 2 p.1 ∈ range (σ.I0 + 1) := by
    intro p hp
    rw [mem_centers] at hp
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right hp.1.2
  calc _ ≤ ∑ p ∈ centers σ.Q₀, ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 p.1) j ^ 2 * F p j :=
        sum_le_sum step1
    _ = ∑ i ∈ range (σ.I0 + 1), ∑ p ∈ (centers σ.Q₀).filter (fun p => Nat.log 2 p.1 = i),
          ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 p.1) j ^ 2 * F p j :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j ^ 2 *
          ∑ p ∈ (centers σ.Q₀).filter (fun p => Nat.log 2 p.1 = i), F p j := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        rw [(mem_filter.mp hp).2]
    _ ≤ ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j ^ 2 * σ.boxE i j := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (σ.wt3_nonneg i j) 2)
        unfold boxE
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hF0 p j)
        rw [mem_filter, mem_centers] at hp
        obtain ⟨⟨⟨hd1, -⟩, hlt, hco⟩, hlog⟩ := hp
        simp only [Three.boxCenters, mem_sigma, mem_Ico, mem_filter, mem_range]
        refine ⟨⟨?_, ?_⟩, hlt, hco⟩
        · rw [← hlog]; exact Nat.pow_log_le_self 2 (by omega)
        · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p.1
          rw [hlog, pow_succ] at this; omega

end Setup

/-- `Σ_{i<I} Σ_{j<J} [n0 ≤ i+j] x^(i+j) ≤ x^n0 (n0 + 1 + 1/(1-x))/(1-x)`. -/
theorem geo2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n0 I J : ℕ) :
    ∑ i ∈ range I, ∑ j ∈ range J, (if n0 ≤ i + j then x ^ (i + j) else 0) ≤
      x ^ n0 * ((n0 + 1 + 1 / (1 - x)) / (1 - x)) := by
  have h1x : 0 < 1 - x := by linarith
  have inner : ∀ i, ∑ j ∈ range J, (if n0 ≤ i + j then x ^ (i + j) else 0) ≤
      x ^ (max i n0) / (1 - x) := by
    intro i
    calc ∑ j ∈ range J, (if n0 ≤ i + j then x ^ (i + j) else 0)
        ≤ ∑ j ∈ Ico (n0 - i) J, x ^ (i + j) := by
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
          rw [mem_filter, mem_range] at hj; rw [mem_Ico]; omega
      _ = x ^ i * ∑ j ∈ Ico (n0 - i) J, x ^ j := by rw [mul_sum]; simp_rw [pow_add]
      _ ≤ x ^ i * (x ^ (n0 - i) / (1 - x)) := by
          gcongr; exact geom_sum_Ico_le_of_lt_one hx0 hx1
      _ = x ^ (i + (n0 - i)) / (1 - x) := by rw [pow_add]; ring
      _ ≤ x ^ (max i n0) / (1 - x) := by
          rw [show i + (n0 - i) = max i n0 by omega]
  calc ∑ i ∈ range I, ∑ j ∈ range J, (if n0 ≤ i + j then x ^ (i + j) else 0)
      ≤ ∑ i ∈ range I, x ^ (max i n0) / (1 - x) := sum_le_sum fun i _ => inner i
    _ = (∑ i ∈ range I, x ^ (max i n0)) / (1 - x) := by rw [sum_div]
    _ ≤ (x ^ n0 * (n0 + 1 + 1 / (1 - x))) / (1 - x) := by
        gcongr
        calc ∑ i ∈ range I, x ^ (max i n0)
            ≤ ∑ i ∈ range (max I (n0 + 1)), x ^ (max i n0) :=
              sum_le_sum_of_subset_of_nonneg (fun i hi => by
                rw [mem_range] at hi ⊢; omega) (fun _ _ _ => by positivity)
          _ = ∑ i ∈ range (n0 + 1), x ^ (max i n0) +
                ∑ i ∈ Ico (n0 + 1) (max I (n0 + 1)), x ^ (max i n0) :=
              (sum_range_add_sum_Ico _ (le_max_right _ _)).symm
          _ = ∑ _i ∈ range (n0 + 1), x ^ n0 + ∑ i ∈ Ico (n0 + 1) (max I (n0 + 1)), x ^ i := by
              congr 1
              · exact sum_congr rfl fun i hi => by rw [mem_range] at hi; rw [max_eq_right (by omega)]
              · exact sum_congr rfl fun i hi => by rw [mem_Ico] at hi; rw [max_eq_left (by omega)]
          _ ≤ (n0 + 1) * x ^ n0 + x ^ (n0 + 1) / (1 - x) := by
              rw [sum_const, card_range, nsmul_eq_mul]; push_cast
              gcongr; exact geom_sum_Ico_le_of_lt_one hx0 hx1
          _ ≤ x ^ n0 * (n0 + 1 + 1 / (1 - x)) := by
              rw [pow_succ]
              have : x ^ n0 * x / (1 - x) ≤ x ^ n0 * (1 / (1 - x)) := by
                rw [mul_div_assoc]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hx1.le h1x.le) (by positivity)
              nlinarith [pow_nonneg hx0 n0]
    _ = x ^ n0 * ((n0 + 1 + 1 / (1 - x)) / (1 - x)) := by ring

namespace Setup
variable (σ : Setup)

/-- The fourth moment on the arc tails: at most `r^2 2^(53 - .325 r)`. -/
theorem tail_sum4 (hb : σ.Basic) :
    ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j ^ 2 * σ.boxE i j ≤
      (σ.r' : ℝ) ^ 2 * (2 : ℝ) ^ (53 - 0.325 * (σ.r' : ℝ)) := by
  have hr690 : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
  have hr0 : (0 : ℝ) ≤ σ.r' := by linarith
  set x : ℝ := (2 : ℝ) ^ (-0.65 : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx20 : x ^ (20 : ℕ) = 1 / 8192 := by
    simp only [x]; rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have hx : x ≤ 0.643 := by
    by_contra h; rw [not_le] at h
    have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (20 : ℕ) ≠ 0)
    rw [hx20] at this; norm_num at this
  have hx1 : x < 1 := by linarith
  set n0 := σ.τ - 1
  have hterm : ∀ i ∈ range (σ.I0 + 1), ∀ j ∈ range (σ.J0 + 1),
      σ.wt3 i j ^ 2 * σ.boxE i j ≤
        σ.r' * (2 : ℝ) ^ (37.3 : ℝ) * (if n0 ≤ i + j then x ^ (i + j) else 0) := by
    intro i hi j hj
    have hi' : i ≤ σ.I0 := by rw [mem_range] at hi; omega
    have hj' : j ≤ σ.J0 := by rw [mem_range] at hj; omega
    have hbt := σ.box_term' hb hi' hj'
    have hw0 := σ.wt3_nonneg i j
    by_cases hτ : σ.τ < i + j + 2
    · have e0 : ((2 : ℝ) ^ (i + j)) ^ (-0.39 : ℝ) = (2 : ℝ) ^ (-0.39 * ((i + j : ℕ) : ℝ)) := by
        rw [← rpow_natCast 2 (i + j), ← rpow_mul (by norm_num)]; ring_nf
      have hw : σ.wt3 i j = 2 ^ 12 * (2 : ℝ) ^ (-0.39 * ((i + j : ℕ) : ℝ)) := by
        unfold wt3; rw [if_pos hτ, e0]
      rw [if_pos (by omega)]
      calc σ.wt3 i j ^ 2 * σ.boxE i j = σ.wt3 i j * (σ.wt3 i j * σ.boxE i j) := by ring
        _ ≤ (2 ^ 12 * (2 : ℝ) ^ (-0.39 * ((i + j : ℕ) : ℝ))) *
              (σ.r' * (2 : ℝ) ^ (25.3 - 0.26 * ((i + j : ℕ) : ℝ))) := by
            rw [← hw]; exact mul_le_mul_of_nonneg_left hbt hw0
        _ = σ.r' * (2 : ℝ) ^ (37.3 : ℝ) * x ^ (i + j) := by
            have ex : x ^ (i + j) = (2 : ℝ) ^ (-0.65 * ((i + j : ℕ) : ℝ)) := by
              simp only [x]; rw [← rpow_natCast, ← rpow_mul (by norm_num)]
            rw [ex, show (2 : ℝ) ^ 12 = (2 : ℝ) ^ (12 : ℝ) by norm_num]
            calc (2 : ℝ) ^ (12 : ℝ) * (2 : ℝ) ^ (-0.39 * ((i + j : ℕ) : ℝ)) *
                  (σ.r' * (2 : ℝ) ^ (25.3 - 0.26 * ((i + j : ℕ) : ℝ)))
                = σ.r' * ((2 : ℝ) ^ (12 : ℝ) * (2 : ℝ) ^ (-0.39 * ((i + j : ℕ) : ℝ)) *
                    (2 : ℝ) ^ (25.3 - 0.26 * ((i + j : ℕ) : ℝ))) := by ring
              _ = σ.r' * (2 : ℝ) ^ ((12 : ℝ) + -0.39 * ((i + j : ℕ) : ℝ) +
                    (25.3 - 0.26 * ((i + j : ℕ) : ℝ))) := by
                  rw [rpow_add (by norm_num), rpow_add (by norm_num)]
              _ = σ.r' * (2 : ℝ) ^ ((37.3 : ℝ) + -0.65 * ((i + j : ℕ) : ℝ)) := by
                  congr 2; ring
              _ = σ.r' * (2 : ℝ) ^ (37.3 : ℝ) * (2 : ℝ) ^ (-0.65 * ((i + j : ℕ) : ℝ)) := by
                  rw [rpow_add (by norm_num)]; ring
    · have hw : σ.wt3 i j = 0 := by unfold wt3; rw [if_neg hτ]
      rw [hw]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      split_ifs <;> positivity
  have hgeo := geo2 hx0 hx1 n0 (σ.I0 + 1) (σ.J0 + 1)
  have hsum : ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j ^ 2 * σ.boxE i j ≤
      σ.r' * (2 : ℝ) ^ (37.3 : ℝ) * (x ^ n0 * ((n0 + 1 + 1 / (1 - x)) / (1 - x))) := by
    calc _ ≤ ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1),
          σ.r' * (2 : ℝ) ^ (37.3 : ℝ) * (if n0 ≤ i + j then x ^ (i + j) else 0) :=
          sum_le_sum fun i hi => sum_le_sum fun j hj => hterm i hi j hj
      _ = σ.r' * (2 : ℝ) ^ (37.3 : ℝ) *
            ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1),
              (if n0 ≤ i + j then x ^ (i + j) else 0) := by
          rw [mul_sum]; simp_rw [mul_sum]
      _ ≤ _ := by gcongr
  refine hsum.trans ?_
  -- the numbers
  have h1x : (1 : ℝ) / (1 - x) ≤ 2.81 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hn0 : (n0 : ℝ) + 1 + 1 / (1 - x) ≤ σ.r' := by
    have : n0 + 1 ≤ σ.r' / 2 := by simp only [n0, τ]; have := hb.r_ge; omega
    have : ((n0 + 1 : ℕ) : ℝ) ≤ ((σ.r' / 2 : ℕ) : ℝ) := by exact_mod_cast this
    have h2 : ((σ.r' / 2 : ℕ) : ℝ) ≤ (σ.r' : ℝ) / 2 := Nat.cast_div_le
    push_cast at this
    linarith
  have hn0' : (σ.r' : ℝ) / 2 - 21.5 ≤ n0 := by
    have h1 : σ.r' ≤ 2 * (σ.r' / 2) + 1 := by omega
    have h2 : n0 + 21 = σ.r' / 2 := by simp only [n0, τ]; have := hb.r_ge; omega
    have : (σ.r' : ℝ) ≤ 2 * ((n0 : ℝ) + 21) + 1 := by
      have : σ.r' ≤ 2 * (n0 + 21) + 1 := by omega
      exact_mod_cast this
    linarith
  have hxn : x ^ n0 ≤ (2 : ℝ) ^ (-0.65 * ((σ.r' : ℝ) / 2 - 21.5)) := by
    simp only [x]
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hq : (n0 + 1 + 1 / (1 - x)) / (1 - x) ≤ σ.r' * 2.81 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hn0 h1x (by positivity) hr0
  calc σ.r' * (2 : ℝ) ^ (37.3 : ℝ) * (x ^ n0 * ((n0 + 1 + 1 / (1 - x)) / (1 - x)))
      ≤ σ.r' * (2 : ℝ) ^ (37.3 : ℝ) *
          ((2 : ℝ) ^ (-0.65 * ((σ.r' : ℝ) / 2 - 21.5)) * (σ.r' * 2.81)) := by
        gcongr
    _ = (σ.r' : ℝ) ^ 2 * (2.81 * (2 : ℝ) ^ (37.3 + -0.65 * ((σ.r' : ℝ) / 2 - 21.5))) := by
        rw [rpow_add (by norm_num)]; ring
    _ ≤ (σ.r' : ℝ) ^ 2 * (2 : ℝ) ^ (53 - 0.325 * (σ.r' : ℝ)) := by
        gcongr
        have h281 : (2.81 : ℝ) ≤ 2 ^ (1.5 : ℝ) := by
          have : (2 : ℝ) ^ (1.5 : ℝ) = 2 * 2 ^ (0.5 : ℝ) := by
            rw [show (1.5 : ℝ) = 1 + 0.5 by norm_num, rpow_add (by norm_num), rpow_one]
          rw [this]
          have : (1.41 : ℝ) ≤ 2 ^ (0.5 : ℝ) := by
            rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
            exact Real.le_sqrt_of_sq_le (by norm_num)
          linarith
        calc 2.81 * (2 : ℝ) ^ (37.3 + -0.65 * ((σ.r' : ℝ) / 2 - 21.5))
            ≤ 2 ^ (1.5 : ℝ) * (2 : ℝ) ^ (37.3 + -0.65 * ((σ.r' : ℝ) / 2 - 21.5)) := by gcongr
          _ = (2 : ℝ) ^ (1.5 + (37.3 + -0.65 * ((σ.r' : ℝ) / 2 - 21.5))) :=
              (rpow_add (by norm_num : (0 : ℝ) < 2) 1.5 _).symm
          _ ≤ (2 : ℝ) ^ (53 - 0.325 * (σ.r' : ℝ)) :=
              rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Setup
end Young.Filler
