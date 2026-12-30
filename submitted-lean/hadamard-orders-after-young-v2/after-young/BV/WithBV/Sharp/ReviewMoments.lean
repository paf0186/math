/- Source: claude-review-cutoff, ReviewMoments.lean. -/
import WithBV.Sharp.ParameterBounds

open Real Finset Young
namespace ReviewMoments

set_option maxHeartbeats 2000000 in
/-- The reciprocal sum needs `2^(m-3) ≥ 10^1350` at the bottom scale. -/
theorem momentEstimates_from (bmor : BMOR12) (pc : PairCountHyp) (mh : MomentHyp)
    {m : ℕ} (hm : 4503 ≤ m) (y : ℝ) (hy : Young.Explicit.tower m / 2000 ≤ y) :
    Young.Explicit.MomentEstimates y := by
  have h2000 : (2 : ℝ) ^ ((2 : ℕ) ^ (2 ^ m : ℕ)) ≤ 2000 * y := by
    rw [← Young.Explicit.tower_eq]; linarith
  have N20 : 20 ≤ (2 : ℕ) ^ (2 ^ m : ℕ) := by
    have a : m < 2 ^ m := Nat.lt_two_pow_self
    have b : 2 ^ m < 2 ^ (2 ^ m) := Nat.lt_two_pow_self
    have c : 20 ≤ m := by omega
    omega
  have y524 : (524 : ℝ) ≤ y := by
    have : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ ((2 : ℕ) ^ (2 ^ m : ℕ)) :=
      pow_le_pow_right₀ (by norm_num) N20
    have : (2 : ℝ) ^ 20 = 1048576 := by norm_num
    linarith
  have y0 : 0 < y := by linarith
  set L := Real.log y with hL
  have L1 : 1 < L := by
    rw [hL, Real.lt_log_iff_exp_lt y0]
    have := Real.exp_one_lt_d9; linarith
  set H := Real.log L with hHdef
  have H0 : 0 < H := Real.log_pos L1
  have hLe : L = Real.exp H := (Real.exp_log (by linarith)).symm
  have hlogb := Young.Explicit.triple_log_lower m (by omega) y h2000
  have hm3 : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hH2 : (2 : ℝ) ^ (((m - 3 : ℕ)) : ℝ) ≤ H := by
    rw [← Real.le_logb_iff_rpow_le (by norm_num) H0, hm3]; linarith
  rw [Real.rpow_natCast] at hH2
  have hbig : (10 : ℝ) ^ (1350 : ℕ) ≤ H := by
    have : (10 : ℝ) ^ (1350 : ℕ) ≤ (2 : ℝ) ^ (m - 3 : ℕ) := by
      calc (10 : ℝ) ^ (1350 : ℕ) = ((10 : ℝ) ^ 3) ^ 450 := by rw [← pow_mul]
        _ ≤ ((2 : ℝ) ^ 10) ^ 450 := pow_le_pow_left₀ (by norm_num) (by norm_num) 450
        _ = (2 : ℝ) ^ (4500 : ℕ) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (m - 3 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h30 : (10 : ℝ) ^ 30 ≤ H := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hbig
  have hH02 : (10 : ℝ) ^ 27 ≤ H ^ (0.02 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hbig (show (0 : ℝ) ≤ 0.02 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
    norm_num at this ⊢; exact this
  clear h2000 N20 hy hbig hlogb hm3 hH2
  have sL : Real.sqrt L = Real.exp (H / 2) := by
    rw [hLe, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hsq : H ^ 2 / 8 ≤ Real.sqrt L := by
    rw [sL]; have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ H / 2 by positivity)
    have e : (H / 2) ^ 2 / 2 = H ^ 2 / 8 := by ring
    linarith
  have sL0 : 0 < Real.sqrt L := by rw [sL]; exact Real.exp_pos _
  have sLH : H ≤ Real.sqrt L := by nlinarith [hsq, h30]
  have sLbig : (10 : ℝ) ^ 30 ≤ Real.sqrt L := le_trans h30 sLH
  have l2a : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have l2b : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
  intro k hk
  -- 2^(k+1) * 10^27 ≤ H
  have hk2 : (2 : ℝ) ^ (k + 1) ≤ H ^ (0.98 : ℝ) := by
    have : ((k + 1 : ℕ) : ℝ) ≤ Real.logb 2 (H ^ (0.98 : ℝ)) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos H0]; push_cast; linarith
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast] at this
    exact this
  have hsplit : H ^ (0.98 : ℝ) * H ^ (0.02 : ℝ) = H := by
    rw [← Real.rpow_add H0]; norm_num
  have hkH : (2 : ℝ) ^ (k + 1) * 10 ^ 27 ≤ H := by
    rw [← hsplit]; exact mul_le_mul hk2 hH02 (by positivity) (by positivity)
  have hkH' : (2 : ℝ) ^ k ≤ H := by
    have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) * 10 ^ 27 := by rw [pow_succ]; nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) k]
    linarith
  -- the parameters
  set J := ⌈15 * Real.sqrt L⌉₊ with hJ
  set x := H / (2 * Real.log 2) with hx
  set R := ⌊x⌋₊ - 8 with hR
  have J1 : 15 * Real.sqrt L ≤ J := Nat.le_ceil _
  have J2 : (J : ℝ) ≤ 16 * Real.sqrt L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 15 * Real.sqrt L by positivity)
    have : (1 : ℝ) ≤ Real.sqrt L := le_trans (by norm_num) sLbig
    linarith
  have Jpos : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := by linarith [le_trans (by norm_num : (1:ℝ) ≤ 10 ^ 30) sLbig]
    exact_mod_cast this
  have hJlog : 10 * Real.sqrt L ≤ (J : ℝ) * Real.log 2 := by
    have a := mul_le_mul_of_nonneg_left l2a.le (Nat.cast_nonneg J)
    have b : 15 * Real.sqrt L * 0.6931 ≤ J * 0.6931 := mul_le_mul_of_nonneg_right J1 (by norm_num)
    linarith
  have twoR : (2 : ℝ) ^ R ≤ Real.sqrt L / 256 := by
    have h2x : (2 : ℝ) ^ x = Real.sqrt L := by
      rw [Real.rpow_def_of_pos (by norm_num), sL, hx]; congr 1; field_simp
    by_cases h8 : 8 ≤ ⌊x⌋₊
    · have : (R : ℝ) ≤ x - 8 := by
        have := Nat.floor_le (show 0 ≤ x by positivity)
        rw [hR, Nat.cast_sub h8]; push_cast; linarith
      calc (2 : ℝ) ^ R = (2 : ℝ) ^ (R : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 : ℝ) ^ (x - 8) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
        _ = Real.sqrt L / 256 := by rw [Real.rpow_sub (by norm_num), h2x]; norm_num
    · have : R = 0 := by rw [hR]; omega
      rw [this, pow_zero]; linarith
  have Rlow : 0.7 * H ≤ R := by
    have hf := Nat.lt_floor_add_one x
    have hxl : (x : ℝ) ≥ H / (2 * 0.6932) := by
      rw [hx]; apply div_le_div_of_nonneg_left H0.le (by positivity); linarith
    have h79 : H / (2 * 0.6932) ≥ 0.7 * H + 9 := by
      rw [ge_iff_le, le_div_iff₀ (by norm_num)]; linarith
    by_cases h8 : 8 ≤ ⌊x⌋₊
    · rw [hR, Nat.cast_sub h8]; push_cast
      linarith
    · exfalso
      have : (⌊x⌋₊ : ℝ) < 8 := by exact_mod_cast (show ⌊x⌋₊ < 8 by omega)
      linarith
  have JR : (J : ℝ) * 2 ^ R * Real.log 2 ≤ L / 20 := by
    have sL2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
    have : (J : ℝ) * 2 ^ R ≤ 16 * Real.sqrt L * (Real.sqrt L / 256) :=
      mul_le_mul J2 twoR (by positivity) (by positivity)
    nlinarith
  -- the prime set
  set P := (Ico J (J * 2 ^ R)).biUnion (fun j => progPrimes ((2 : ℝ) ^ j) (2 ^ (k + 2)) 1) with hP
  have memP : ∀ p ∈ P, ∃ j, J ≤ j ∧ j < J * 2 ^ R ∧ p ∈ progPrimes ((2 : ℝ) ^ j) (2 ^ (k + 2)) 1 := by
    intro p hp; simp only [hP, mem_biUnion, mem_Ico] at hp
    obtain ⟨j, ⟨a, b⟩, c⟩ := hp; exact ⟨j, a, b, c⟩
  -- log bounds for members
  have logs : ∀ p ∈ P, 10 * Real.sqrt L ≤ Real.log p ∧ Real.log p ≤ L / 20 := by
    intro p hp
    obtain ⟨j, hj1, hj2, hpj⟩ := memP p hp
    obtain ⟨plo, phi, ppr, -⟩ := mem_prog hpj
    have p0 : (0 : ℝ) < p := by exact_mod_cast ppr.pos
    constructor
    · have h1 : Real.log ((2 : ℝ) ^ j) ≤ Real.log p :=
        Real.log_le_log (by positivity) (by exact_mod_cast plo.le)
      rw [Real.log_pow] at h1
      have : (J : ℝ) ≤ j := by exact_mod_cast hj1
      nlinarith
    · have h1 : Real.log p ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
        Real.log_le_log p0 (by exact_mod_cast phi)
      rw [Real.log_pow] at h1
      have : ((j + 1 : ℕ) : ℝ) ≤ J * 2 ^ R := by exact_mod_cast hj2
      nlinarith
  refine ⟨P, ?_, ?_, ?_⟩
  · -- reciprocal sum ≥ 10^26
    unfold Young.recip
    rw [sum_biUnion]
    swap
    · intro j1 _ j2 _ hne
      rw [Function.onFun, disjoint_left]
      intro p h1 h2
      obtain ⟨a1, b1, -⟩ := mem_prog h1
      obtain ⟨a2, b2, -⟩ := mem_prog h2
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) h
        omega
      · have : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) h
        omega
    set c : ℝ := 0.495 / (2 ^ (k + 1) * Real.log 2)
    have each : ∀ j ∈ Ico J (J * 2 ^ R), c * (1 / ((j : ℝ) + 1)) ≤
        ∑ p ∈ progPrimes ((2 : ℝ) ^ j) (2 ^ (k + 2)) 1, 1 / (p : ℝ) := by
      intro j hj
      simp only [mem_Ico] at hj
      have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj.1
      have hV : Real.exp (10 ^ 12) ≤ (2 : ℝ) ^ j := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ j by positivity), Real.exp_le_exp, Real.log_pow]
        have := mul_le_mul_of_nonneg_right hjJ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
        linarith
      have hjl : 10 * Real.sqrt L ≤ (j : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hjJ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
        linarith
      have hmod : ((2 ^ (k + 2) : ℕ) : ℝ) ≤ 5 * Real.sqrt (Real.log ((2 : ℝ) ^ j)) := by
        rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
        have h2 : (2 : ℝ) ^ (k + 2) ≤ H := by
          have hp := pow_pos (show (0:ℝ) < 2 by norm_num) (k + 1)
          have := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 10 ^ 27 by norm_num) hp.le
          rw [show (2 : ℝ) ^ (k + 2) = 2 ^ (k + 1) * 2 by ring]; linarith
        have hsqk : ((2 : ℝ) ^ (k + 2)) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        have h5 : (2 : ℝ) ^ (k + 2) / 5 ≤ Real.sqrt (j * Real.log 2) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have e : ((2 : ℝ) ^ (k + 2) / 5) ^ 2 = ((2 : ℝ) ^ (k + 2)) ^ 2 / 25 := by ring
          rw [e]; linarith
        linarith
      have hd := recip_dyadic bmor k j hV hmod
      have hj0 : (0 : ℝ) < j := by
        have : (1 : ℝ) ≤ J := by exact_mod_cast Jpos
        linarith
      refine le_trans ?_ hd
      rw [show c * (1 / ((j : ℝ) + 1)) = 0.495 / (2 ^ (k + 1) * ((j + 1) * Real.log 2)) by
        simp only [c]; field_simp]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      nlinarith
    have hsum := Finset.sum_le_sum each
    rw [← Finset.mul_sum] at hsum
    have harm := Young.harmonic_doubling Jpos R
    have c0 : 0 < c := by positivity
    have hc : 0.714 / 2 ^ (k + 1) ≤ c := by
      simp only [c]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp := pow_pos (show (0:ℝ) < 2 by norm_num) (k + 1)
      have := mul_le_mul_of_nonneg_left l2b.le hp.le
      linarith
    calc (10 : ℝ) ^ 26 ≤ 0.714 / 2 ^ (k + 1) * (0.35 * H) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      _ ≤ c * ((R : ℝ) / 2) := mul_le_mul hc (by linarith) (by positivity) c0.le
      _ ≤ c * ∑ j ∈ Ico J (J * 2 ^ R), 1 / ((j : ℝ) + 1) := mul_le_mul_of_nonneg_left harm c0.le
      _ ≤ _ := hsum
  · -- ⌊y/64⌋ + 2|P| ≤ y
    have hsub : P ⊆ Icc 1 (2 ^ (J * 2 ^ R)) := by
      intro p hp
      obtain ⟨j, -, hj2, hpj⟩ := memP p hp
      obtain ⟨-, phi, ppr, -⟩ := mem_prog hpj
      simp only [mem_Icc]
      exact ⟨ppr.one_lt.le, phi.trans (Nat.pow_le_pow_right (by norm_num) hj2)⟩
    have hcard : (P.card : ℝ) ≤ 2 ^ (J * 2 ^ R) := by
      have := card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hpow : (2 : ℝ) ^ (J * 2 ^ R) ≤ Real.exp (L / 20) := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 ^ (J * 2 ^ R) by positivity), Real.exp_le_exp,
        Real.log_pow]
      push_cast; linarith
    have hfl : (⌊y / 64⌋₊ : ℝ) ≤ y / 64 := Nat.floor_le (by positivity)
    have hyL : y = Real.exp L := (Real.exp_log y0).symm
    have hexp : 2 * Real.exp (L / 20) ≤ y / 2 := by
      rw [hyL]
      have : Real.exp L = Real.exp (L / 20) * Real.exp (19 * L / 20) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      have : (4 : ℝ) ≤ Real.exp (19 * L / 20) := by
        have := Real.add_one_le_exp (19 * L / 20)
        have sL2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
        have : (10 : ℝ) ^ 30 * 10 ^ 30 ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul sLbig sLbig (by positivity) (by positivity)
        norm_num at this
        linarith
      nlinarith [Real.exp_pos (L / 20)]
    linarith
  · intro p hp
    obtain ⟨j, hj1, hj2, hpj⟩ := memP p hp
    obtain ⟨plo, phi, ppr, pmod⟩ := mem_prog hpj
    obtain ⟨lp1, lp2⟩ := logs p hp
    have hp0 : 0 < p := ppr.pos
    have hone : 1 % 2 ^ (k + 2) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [hone] at pmod
    have hdvd : 2 ^ (k + 2) ∣ p - 1 := by
      have := Nat.div_add_mod p (2 ^ (k + 2))
      exact ⟨p / 2 ^ (k + 2), by omega⟩
    have hodd : Odd p := by
      rw [Nat.odd_iff]
      have h2 : 2 ∣ 2 ^ (k + 2) := dvd_pow_self 2 (by omega)
      rw [← Nat.mod_mod_of_dvd p h2, pmod]
    refine ⟨ppr, hodd, ?_, ?_, ?_⟩
    · apply Nat.le_floor
      have : Real.log p ≤ Real.log y := by linarith
      have := Real.exp_le_exp.mpr this
      rwa [Real.exp_log (by exact_mod_cast hp0), Real.exp_log y0] at this
    · exact Dvd.dvd.trans ⟨2, by ring⟩ hdvd
    · obtain ⟨l, hl1, hl2, hkl, c1, c2, c3, c4, c4b, c5⟩ :=
        sizes y k p H h30 hLe y0 hkH' hp0 lp1 lp2
      exact primeData_of bmor pc mh y k p l _ _ rfl rfl hl1 hl2 hkl c1 c2 c3 c4 c4b c5 hp0

theorem momentEstimates_of (bmor : BMOR12) (pc : PairCountHyp) (mh : MomentHyp) (y : ℝ)
    (hy : Young.Explicit.tower 800000 / 2000 ≤ y) : Young.Explicit.MomentEstimates y :=
  momentEstimates_from bmor pc mh (by decide) y hy

end ReviewMoments


namespace ReviewMoments

/-- smaller-full.tex headline from the library's `SixProducts` (proved by
claude-six-products) and the three inputs here. -/
theorem smallerCutoff_of (six : Young.Explicit.SixProducts) (bmor : BMOR12) (pc : PairCountHyp)
    (mh : MomentHyp) (x : ℝ) (hx : Young.Explicit.tower 800000 ≤ x) :
    x / 3264000000 < (Young.orders ⌊x⌋₊).card :=
  Young.Explicit.smallerCutoff six x hx (fun y lo _ =>
    momentEstimates_of bmor pc mh y (by
      have : Young.Explicit.tower 800000 / 2000 ≤ x / 2000 := by linarith
      linarith))

end ReviewMoments
