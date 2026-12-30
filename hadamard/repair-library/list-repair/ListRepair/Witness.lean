import ListRepair.Algebra

open scoped BigOperators

namespace ListRepair

open Classical

variable {I : Type*} [Fintype I]

def isWitness (C b r load signal gram : ℚ) : Prop :=
  load ≤ 16 * C * r ∧ r / b ≤ |signal| ∧ |gram| < r / b

theorem witnessSignal {C b r load signal gram observed : ℚ}
    (hb : 0 < b) (hload : |observed| ≤ load)
    (hgram : gram = 2 * (signal + observed))
    (hw : isWitness C b r load signal gram) :
    r / (2 * b) ≤ |observed| ∧ r / (2 * b) ≤ load ∧ load ≤ 16 * C * r := by
  have habt := abs_sub_le (gram / 2) 0 observed
  rw [sub_zero, zero_sub, abs_neg] at habt
  have hs : signal = gram / 2 - observed := by linarith
  rw [← hs, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at habt
  have hdiv : r / (2 * b) = r / b / 2 := by ring
  have ho : r / (2 * b) ≤ |observed| := by
    rw [hdiv]
    linarith [hw.2.1, hw.2.2]
  exact ⟨ho, ho.trans hload, hw.1⟩

theorem witnessMass {C b r n : ℚ} (hC : 0 < C) (hb : 0 < b) (hr : 0 < r)
    (load signal gram column : I → ℚ)
    (hl : ∀ k, 0 ≤ load k) (hs : ∀ k, |signal k| ≤ r)
    (hc : ∀ k, |column k| ≤ 1)
    (ho : ∀ k, |gram k / 2 - signal k| ≤ load k)
    (hload : ∑ k, load k ≤ C * n)
    (hcolumn : (r / b) * (∑ k, |column k|) ≤ n / 32)
    (hgram : (b ^ 2 / r) * (∑ k, gram k ^ 2) ≤ n / 64)
    (hlarge : n / 8 ≤ |∑ k, signal k * column k|) :
    n / 64 ≤
      (2 * b) * ∑ k, if isWitness C b r (load k) (signal k) (gram k) then load k else 0 := by
  let w : I → ℚ :=
    fun k => if isWitness C b r (load k) (signal k) (gram k) then load k else 0
  have hw0 (k : I) : 0 ≤ w k := by unfold w; split <;> simp [hl]
  have hp (k : I) :
      |signal k * column k| ≤
        load k / (16 * C) + (r / b) * |column k| +
        (b ^ 2 / r) * gram k ^ 2 + (2 * b) * w k := by
    have h0 := div_nonneg (hl k) (by positivity : 0 ≤ 16 * C)
    have h1 : 0 ≤ (r / b) * |column k| := by positivity
    have h2 : 0 ≤ (b ^ 2 / r) * gram k ^ 2 := by positivity
    have h3 : 0 ≤ (2 * b) * w k := mul_nonneg (by positivity) (hw0 k)
    have hcap : |signal k * column k| ≤ r := by
      rw [abs_mul]
      simpa using mul_le_mul (hs k) (hc k) (abs_nonneg _) hr.le
    by_cases hheavy : 16 * C * r < load k
    · have hh : r ≤ load k / (16 * C) := (le_div_iff₀ (by positivity)).mpr (by
        linarith)
      linarith
    by_cases hsmall : |signal k| < r / b
    · have hh : |signal k * column k| ≤ (r / b) * |column k| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg _)
      linarith
    by_cases hbad : r / b ≤ |gram k|
    · have hpos : 0 < r / b := by positivity
      have hexp : (r / b) ^ 2 ≤ gram k ^ 2 := by
        rw [← sq_abs (gram k)]
        exact pow_le_pow_left₀ hpos.le hbad 2
      have hh : r ≤ (b ^ 2 / r) * gram k ^ 2 := by
        calc
          r = (b ^ 2 / r) * (r / b) ^ 2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith
    have hw : isWitness C b r (load k) (signal k) (gram k) :=
      ⟨le_of_not_gt hheavy, le_of_not_gt hsmall, lt_of_not_ge hbad⟩
    have hi := (witnessSignal hb (ho k) (by ring) hw).2.1
    have hw' : r ≤ (2 * b) * w k := by
      dsimp [w]
      rw [if_pos hw]
      have hh := (div_le_iff₀ (show 0 < 2 * b by positivity)).mp hi
      linarith
    linarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hp k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  have hla : (∑ k, load k) / (16 * C) ≤ n / 16 := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * C)).mpr
    linarith [hload]
  have habs := Finset.abs_sum_le_sum_abs (fun k => signal k * column k) Finset.univ
  change n / 64 ≤ (2 * b) * ∑ k, w k
  linarith

/-- A sampled load is paid for by sufficiently many genuine passes. -/
theorem totalSampledLoad {J : Type*} [Fintype J] {threshold B : ℚ}
    (h : I → ℚ) (load : J → ℚ) (good : I → J → Prop)
    (hp : ∀ i, threshold * h i ≤ ∑ k, if good i k then load k else 0)
    (hm : ∀ k, (∑ i, if good i k then load k else 0) ≤ B) :
    threshold * (∑ i, h i) ≤ (Fintype.card J : ℚ) * B := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ k, if good i k then load k else 0 :=
      Finset.sum_le_sum fun i _ => hp i
    _ = ∑ k, ∑ i, if good i k then load k else 0 := Finset.sum_comm
    _ ≤ ∑ _ : J, B := Finset.sum_le_sum fun k _ => hm k
    _ = _ := by simp [nsmul_eq_mul]

end ListRepair
