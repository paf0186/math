import RowProducts.Decoder

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

namespace RowProducts

noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]

private theorem log_two_lower : (1 : ℝ) / 2 ≤ Real.log 2 := by
  convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
  norm_num

private theorem log_order_lower {n : ℝ} (hn : 4 ≤ n) : 1 ≤ Real.log n := by
  have h : Real.log (2 * 2) ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith [log_two_lower]

private theorem channel_powers (c : Channel) :
    c.p^4 * c.ρ^8 ≤ c.p^3 * c.ρ^6 ∧ c.p^3 * c.ρ^6 ≤ 1 := by
  have hp := c.p_pos
  have hr := c.rho_pos
  have h : c.p * c.ρ^2 ≤ 1 := calc
    _ ≤ (1 : ℝ) * 1^2 := by gcongr <;> first | exact c.p_le_one | exact c.rho_le_one
    _ = _ := by norm_num
  constructor
  · calc
      _ = (c.p^3 * c.ρ^6) * (c.p * c.ρ^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h
  · calc
      _ ≤ (1 : ℝ)^3 * 1^6 := by gcongr <;> first | exact c.p_le_one | exact c.rho_le_one
      _ = _ := by norm_num

theorem rate_order (c : Channel) {n s : ℕ} (hn : 4 ≤ n) (hs : 0 < s)
    (hrate : 65536 * (s : ℝ)^2 * Real.log n ≤ (n : ℝ) * c.p^4 * c.ρ^8) :
    32 * s ≤ n := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsR' : (s : ℝ) ≤ (s : ℝ)^2 := by nlinarith [sq_nonneg ((s : ℝ) - 1)]
  have hl := log_order_lower hnR
  have h1 : (n : ℝ) * (c.p^4 * c.ρ^8) ≤ n :=
    mul_le_of_le_one_right hn0 ((channel_powers c).1.trans (channel_powers c).2)
  have h2 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 65536 * (s : ℝ)^2)
  have h3 : 32 * (s : ℝ) ≤ n := by nlinarith
  exact_mod_cast h3

theorem full_block_count (c : Channel) {n s N : ℕ} (hn : 4 ≤ n) (hs : 0 < s)
    (hrate : 65536 * (s : ℝ)^2 * Real.log n ≤ (n : ℝ) * c.p^4 * c.ρ^8)
    (hN : (n : ℝ) / (64 * (s : ℝ)^2) ≤ N) :
    4 * Real.log (n : ℝ) / Real.log 2 ≤ ((N / blockSize c : ℕ) : ℝ) := by
  let u := c.p^3 * c.ρ^6
  let m := blockSize c
  let B := N / m
  have hp := c.p_pos
  have hr := c.rho_pos
  have hu : 0 < u := by dsimp [u]; positivity
  have hu' : u ≤ 1 := (channel_powers c).2
  have hm : 0 < m := blockSize_pos c
  have hmR : (m : ℝ) * u ≤ 81 := by
    have hceil : (m : ℝ) < 80 / u + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hceil.le hu.le
    rw [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at hmul
    linarith
  have hNB : N < (B + 1) * m :=
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hNB' : (N : ℝ) ≤ ((B : ℝ) + 1) * m := by exact_mod_cast hNB.le
  have hNu := mul_le_mul_of_nonneg_right hNB' hu.le
  have hmu := mul_le_mul_of_nonneg_left hmR
    (show 0 ≤ (B : ℝ) + 1 by positivity)
  have hfinal : (N : ℝ) * u ≤ ((B : ℝ) + 1) * 81 := by linarith
  have hu_rate : 65536 * (s : ℝ)^2 * Real.log n ≤ (n : ℝ) * u := calc
    _ ≤ (n : ℝ) * c.p^4 * c.ρ^8 := hrate
    _ = (n : ℝ) * (c.p^4 * c.ρ^8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (channel_powers c).1 (by positivity)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hrateN : 1024 * Real.log (n : ℝ) ≤ (N : ℝ) * u := by
    apply (le_of_mul_le_mul_right _ (show 0 < 64 * (s : ℝ)^2 by positivity))
    have h := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (show 0 < 64 * (s : ℝ)^2 by positivity)).mp hN) hu.le
    linarith
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_order_lower hnR
  have hB : 8 * Real.log (n : ℝ) ≤ (B : ℝ) := by linarith
  have hl2 : 0 < Real.log 2 := by linarith [log_two_lower]
  change _ ≤ (B : ℝ)
  apply (div_le_iff₀ hl2).2
  have h := mul_le_mul_of_nonneg_left log_two_lower (show 0 ≤ (B : ℝ) by positivity)
  linarith

private theorem estimate_rate {c : Channel} {n s : ℕ} (hn : 4 ≤ n) (hs : 0 < s)
    (hrate : 65536 * (s : ℝ)^2 * Real.log n ≤ (n : ℝ) * c.p^4 * c.ρ^8) :
    2 * Real.exp (-(n : ℝ) * c.p^4 * c.ρ^8 / (4096 * (s : ℝ)^2))
      ≤ 2 / (n : ℝ)^7 := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := log_order_lower hnR
  have h : -(n : ℝ) * c.p^4 * c.ρ^8 / (4096 * (s : ℝ)^2) ≤
      -(7 : ℝ) * Real.log n := by
    apply (div_le_iff₀ (by positivity)).2
    have h' := mul_nonneg (sq_nonneg (s : ℝ)) (show 0 ≤ Real.log (n : ℝ) by linarith)
    linarith
  calc
    _ ≤ 2 * Real.exp (-(7 : ℝ) * Real.log n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by norm_num)
    _ = _ := by
      rw [neg_mul, Real.exp_neg, ← Nat.cast_ofNat (R := ℝ) (n := 7),
        Real.exp_natCast_mul, Real.exp_log hn0, div_eq_mul_inv]

private theorem vote_rate {n B : ℕ} (hn : 4 ≤ n)
    (hB : 4 * Real.log (n : ℝ) / Real.log 2 ≤ (B : ℝ)) :
    (1 / 2 : ℝ≥0∞)^B ≤ ENNReal.ofReal (1 / (n : ℝ)^4) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl2 : 0 < Real.log 2 := by linarith [log_two_lower]
  have h := (div_le_iff₀ hl2).mp hB
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / (2 : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h2, ← ENNReal.ofReal_pow (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = Real.exp (-(B : ℝ) * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num),
        one_div, inv_pow]
    _ ≤ Real.exp (-(4 : ℝ) * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [neg_mul, Real.exp_neg, ← Nat.cast_ofNat (R := ℝ) (n := 4),
        Real.exp_natCast_mul, Real.exp_log hn0, one_div]

def missedEstimate (c : Channel) (H : Matrix I I ℚ) (s : ℕ) (ω : Sample I) : Prop :=
  ∃ i j, ¬ accurate H i s (fun a b k => estimate c (observed H ω) i a b k j)

theorem estimate_union (c : Channel) {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (hn : 4 ≤ Fintype.card I) (s : ℕ) (hs : 0 < s)
    (hrate : 65536 * (s : ℝ)^2 * Real.log (Fintype.card I) ≤
        (Fintype.card I : ℝ) * c.p^4 * c.ρ^8) :
    (sampleLaw c).real {ω | missedEstimate c H s ω} ≤ 2 / (Fintype.card I : ℝ)^2 := by
  classical
  let n : ℝ := Fintype.card I
  let i_ne (e : I × I × I × I × I) :=
    e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1
  let Bad (e : I × I × I × I × I) : Set (Sample I) := {ω |
    i_ne e ∧ 1 / (16 * (s : ℝ)) <
      |estimate c (observed H ω) e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 -
        realCoeff H e.1 e.2.1 e.2.2.1 e.2.2.2.1|}
  have hsub : {ω | missedEstimate c H s ω} ⊆ ⋃ e, Bad e := by
    rintro ω ⟨i, j, h⟩
    by_contra hw
    apply h
    intro a b hia hib hab k
    apply le_of_not_gt
    intro herr
    exact hw (Set.mem_iUnion.mpr ⟨(i,a,b,k,j), ⟨⟨hia,hib,hab⟩,herr⟩⟩)
  have hterm (e : I × I × I × I × I) : (sampleLaw c).real (Bad e) ≤ 2 / n^7 := by
    rcases e with ⟨i,a,b,k,j⟩
    by_cases h : i ≠ a ∧ i ≠ b ∧ a ≠ b
    · have he := estimate_error c hH i a b k j h.1 h.2.1 h.2.2 s hs
        (rate_order c hn hs hrate)
      have hsub : Bad (i,a,b,k,j) ⊆ {ω : Sample I | 1 / (16 * (s : ℝ)) <
          |estimate c (observed H ω) i a b k j - realCoeff H i a b k|} :=
        fun _ hω => hω.2
      exact (measureReal_mono hsub).trans (he.trans (estimate_rate hn hs hrate))
    · have he : Bad (i,a,b,k,j) = ∅ := by
        ext ω
        simp [Bad, i_ne, h]
      rw [he, measureReal_empty]
      positivity
  have hn0 : n ≠ 0 := by
    have h : 0 < Fintype.card I := by omega
    dsimp [n]
    exact_mod_cast h.ne'
  calc
    _ ≤ (sampleLaw c).real (⋃ e, Bad e) := measureReal_mono hsub
    _ ≤ ∑ e, (sampleLaw c).real (Bad e) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _e : I × I × I × I × I, 2 / n^7 := sum_le_sum (fun e _ => hterm e)
    _ = 2 / n^2 := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul]
      change n * (n * (n * (n * n))) * (2 / n^7) = _
      field_simp

private def offEstimate (c : Channel) (H : Matrix I I ℚ) (i j : I)
    (u : OtherColumns I j) : Estimates I :=
  fun a b k => estimate c (fun r l =>
    if h : l ≠ j then cellValue (realEntry H r l) (u ⟨l,h⟩ r) else 0) i a b k j

private theorem offEstimate_eq (c : Channel) (H : Matrix I I ℚ) (i j : I) (ω : Sample I) :
    offEstimate c H i j (otherColumns j ω) =
      fun a b k => estimate c (observed H ω) i a b k j := by
  funext a b k
  apply estimate_eq_of_off_column
  intro r l h
  simp [observed, otherColumns, h]

private theorem cell_error_on_accurate (c : Channel) {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (hn : 4 ≤ Fintype.card I)
    (i j : I) (s : ℕ) (hs : 0 < s) (ht : sparse H s)
    (hrate : 65536 * (s : ℝ)^2 * Real.log (Fintype.card I) ≤
        (Fintype.card I : ℝ) * c.p^4 * c.ρ^8) :
    (sampleLaw c).real {ω |
      accurate H i s (fun a b k => estimate c (observed H ω) i a b k j) ∧
      decode c s (observed H ω) i j ≠ realEntry H i j} ≤ 1 / (Fintype.card I : ℝ)^4 := by
  let P (u : OtherColumns I j) := accurate H i s (offEstimate c H i j u)
  let bad (u : OtherColumns I j) (v : Column I) := decodeColumnEntry c i s
    (offEstimate c H i j u) (fun k => cellValue (realEntry H k j) (v k)) ≠ realEntry H i j
  let q := 1 / (Fintype.card I : ℝ)^4
  have h (u) (hu : P u) : columnLaw c {v | bad u v} ≤ ENNReal.ofReal q := by
    let E := offEstimate c H i j u
    have hpack := (selected_groups hH hn i s hs E ht hu).2
    have hblock := full_block_count c hn hs hrate hpack
    exact (fixed_column_failure c hH hn i j s hs E ht hu).trans (vote_rate hn hblock)
  have hv := lift_column_bound c j P bad (ENNReal.ofReal q) h
  have he ω : (P (otherColumns j ω) ∧ bad (otherColumns j ω) (ω j)) ↔
      (accurate H i s (fun a b k => estimate c (observed H ω) i a b k j) ∧
        decode c s (observed H ω) i j ≠ realEntry H i j) := by
    simp [P, bad, offEstimate_eq, decode, observed]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  simpa only [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ q by positivity), he] using hreal

/-- Simultaneous recovery of the labelled target under the finite product observation law. -/
theorem recovery_failure_bound (c : Channel) {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (hn : 4 ≤ Fintype.card I)
    (s : ℕ) (hs : 0 < s) (ht : sparse H s)
    (hrate : 65536 * (s : ℝ)^2 * Real.log (Fintype.card I) ≤
        (Fintype.card I : ℝ) * c.p^4 * c.ρ^8) :
    (sampleLaw c).real {ω | ∃ i j, decode c s (observed H ω) i j ≠ realEntry H i j}
      ≤ 3 / (Fintype.card I : ℝ)^2 := by
  classical
  let n : ℝ := Fintype.card I
  let bad (e : I × I) : Set (Sample I) := {ω |
    accurate H e.1 s (fun a b k => estimate c (observed H ω) e.1 a b k e.2) ∧
      decode c s (observed H ω) e.1 e.2 ≠ realEntry H e.1 e.2}
  let missing : Set (Sample I) := {ω | missedEstimate c H s ω}
  have hsub : {ω | ∃ i j, decode c s (observed H ω) i j ≠ realEntry H i j} ⊆
      missing ∪ ⋃ e, bad e := by
    rintro ω ⟨i,j,hω⟩
    by_cases he : ω ∈ missing
    · exact Or.inl he
    · exact Or.inr (Set.mem_iUnion.mpr ⟨(i,j), ⟨
        not_not.mp (fun hbad => he ⟨i,j,hbad⟩), hω⟩⟩)
  have hcell (e : I × I) : (sampleLaw c).real (bad e) ≤ 1 / n^4 :=
    cell_error_on_accurate c hH hn e.1 e.2 s hs ht hrate
  have hsum : (sampleLaw c).real (⋃ e, bad e) ≤ 1 / n^2 := calc
    _ ≤ ∑ e, (sampleLaw c).real (bad e) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : I × I, 1 / n^4 := sum_le_sum (fun e _ => hcell e)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul]
      change n * n * (1 / n^4) = 1 / n^2
      have hn0 : n ≠ 0 := by
        have h : 0 < Fintype.card I := by omega
        dsimp [n]
        exact_mod_cast h.ne'
      field_simp
  calc
    _ ≤ (sampleLaw c).real (missing ∪ ⋃ e, bad e) := measureReal_mono hsub
    _ ≤ (sampleLaw c).real missing + (sampleLaw c).real (⋃ e, bad e) := measureReal_union_le _ _
    _ ≤ 2 / n^2 + 1 / n^2 := add_le_add (estimate_union c hH hn s hs hrate) hsum
    _ = _ := by change _ = 3 / n^2; ring

theorem recovery_success_bound (c : Channel) {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (hn : 4 ≤ Fintype.card I)
    (s : ℕ) (hs : 0 < s) (ht : sparse H s)
    (hrate : 65536 * (s : ℝ)^2 * Real.log (Fintype.card I) ≤
        (Fintype.card I : ℝ) * c.p^4 * c.ρ^8) :
    1 - 3 / (Fintype.card I : ℝ)^2 ≤
      (sampleLaw c).real {ω | ∀ i j, decode c s (observed H ω) i j = realEntry H i j} := by
  classical
  let bad : Set (Sample I) := {ω | ∃ i j, decode c s (observed H ω) i j ≠ realEntry H i j}
  have h : {ω | ∀ i j, decode c s (observed H ω) i j = realEntry H i j} = badᶜ := by
    ext ω
    simp [bad]
  rw [h, probReal_compl_eq_one_sub bad.toFinite.measurableSet]
  exact sub_le_sub_left (recovery_failure_bound c hH hn s hs ht hrate) _

end

end RowProducts
