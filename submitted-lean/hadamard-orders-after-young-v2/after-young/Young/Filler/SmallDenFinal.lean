/- Source: claude-six-products, Young/Six/SmallDenFinal.lean. -/
import Young.Filler.SmallDen
import Young.Filler.Assembly
import Young.Filler.Atoms

/-!
# smaller-full.tex (4): assembling `pair_bound` over the prime tuples
-/

open Real Finset

set_option exponentiation.threshold 1000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

/-- The filler interval `F` as `lo, lo+1, ..., lo+n-1`. -/
noncomputable def lo : ℕ := ⌈σ.D0 / 2⌉₊
noncomputable def nF : ℕ := ⌊σ.D0⌋₊ + 1 - σ.lo

theorem sum_F (hF : σ.F = σ.Ffull) {M : Type*} [AddCommMonoid M] (φ : ℕ → M) :
    ∑ f ∈ σ.F, φ f = ∑ i ∈ range σ.nF, φ (σ.lo + i) := by
  rw [hF, Ffull_eq, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  rfl

theorem filler_facts (hb : σ.Basic) :
    64 ≤ σ.D0 ∧ |(σ.lo : ℝ) / σ.D0 - 1 / 2| ≤ 1 / σ.D0 ∧
      |((σ.lo : ℝ) + σ.nF) / σ.D0 - 1| ≤ 1 / σ.D0 ∧ σ.D0 / 3 ≤ σ.nF ∧ (σ.nF : ℝ) ≤ σ.D0 ∧
      |σ.D0 - 2 * σ.nF| ≤ 2 ∧ ∀ i < σ.nF, ((σ.lo + i : ℕ) : ℝ) ≤ σ.D0 := by
  have hD := σ.D0_ge hb
  have hD64 : 64 ≤ σ.D0 := le_trans (by norm_num) hD
  have hD0 : 0 < σ.D0 := by linarith
  have hlo1 : σ.D0 / 2 ≤ σ.lo := Nat.le_ceil _
  have hlo2 : (σ.lo : ℝ) < σ.D0 / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hfl1 : (⌊σ.D0⌋₊ : ℝ) ≤ σ.D0 := Nat.floor_le hD0.le
  have hfl2 : σ.D0 < ⌊σ.D0⌋₊ + 1 := Nat.lt_floor_add_one _
  have hle : σ.lo ≤ ⌊σ.D0⌋₊ + 1 := by
    have : (σ.lo : ℝ) ≤ ⌊σ.D0⌋₊ + 1 := by linarith
    exact_mod_cast this
  have hn : (σ.nF : ℝ) = ⌊σ.D0⌋₊ + 1 - σ.lo := by
    unfold nF; rw [Nat.cast_sub hle]; push_cast; ring
  refine ⟨hD64, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor
    · have : 0 ≤ (σ.lo : ℝ) / σ.D0 - 1 / 2 := by
        rw [sub_nonneg, le_div_iff₀ hD0]; linarith
      have : 0 ≤ 1 / σ.D0 := by positivity
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hD0]
      have : (1 / σ.D0 + 1 / 2) * σ.D0 = 1 + σ.D0 / 2 := by field_simp
      linarith
  · rw [show (σ.lo : ℝ) + σ.nF = ⌊σ.D0⌋₊ + 1 by rw [hn]; ring, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hD0]
      have : (-(1 / σ.D0) + 1) * σ.D0 = σ.D0 - 1 := by field_simp; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hD0]
      have : (1 / σ.D0 + 1) * σ.D0 = 1 + σ.D0 := by field_simp
      linarith
  · rw [hn]; linarith
  · rw [hn]; linarith
  · rw [hn, abs_le]; constructor <;> linarith
  · intro i hi
    have : σ.lo + i ≤ ⌊σ.D0⌋₊ := by unfold nF at hi; omega
    calc ((σ.lo + i : ℕ) : ℝ) ≤ ⌊σ.D0⌋₊ := by exact_mod_cast this
      _ ≤ σ.D0 := hfl1

theorem card_F (hF : σ.F = σ.Ffull) : σ.F.card = σ.nF := by
  rw [hF, Ffull_eq]; unfold nF lo; simp

/-- The prime products `W` are units modulo `d` for `d ≤ 2^330`. -/
theorem coprime_W (hb : σ.Basic) {q : Fin σ.k → ℕ} (hq : q ∈ σ.Pi) {d : ℕ} (hd : 1 ≤ d)
    (hdT : (d : ℝ) ≤ P0 σ.h σ.m) : Nat.Coprime (∏ i, q i) d := by
  rw [Nat.coprime_prod_left_iff]
  intro i _
  have hqi : q i ∈ σ.P := Fintype.mem_piFinset.mp hq i
  have hp := σ.prime _ hqi
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdv
  have h1 := Nat.le_of_dvd (by omega) hdv
  have h2 := σ.gt _ hqi
  have h4 : d ≤ P0 σ.h σ.m := by exact_mod_cast hdT
  omega

/-- (4) for every `d ≤ P0`: all primes in `P` exceed `d`, so `W` is a unit modulo `d`. -/
theorem smallDenominators_gen (hb : σ.Basic) (hF : σ.F = σ.Ffull) (a : ℤ) (d : ℕ) (u : ℝ) (hd : 1 ≤ d)
    (hg : Int.gcd a d = 1) (hdT : (d : ℝ) ≤ P0 σ.h σ.m) :
    ‖σ.U (a / d + u / N σ.h σ.m) - σ.Imod u / d‖ ≤ 2 ^ 10 * (d * (1 + |u|)) / σ.D0 := by
  obtain ⟨hD64, hlo, hn, hnD, hnD', hDn, hx⟩ := σ.filler_facts hb
  have hD0 : 0 < σ.D0 := by linarith
  have hb0 : (0 : ℝ) < σ.b := by exact_mod_cast atoms_b_pos hb
  have hXD := σ.X_eq_D0 hb
  have hN : N σ.h σ.m = (σ.D0 * (σ.b : ℝ) ^ σ.k) ^ 2 := by rw [hb.N_eq, hXD]
  have hPc : (0 : ℝ) < σ.Pi.card := by
    have := σ.Ω_nonempty hb
    obtain ⟨⟨f, q⟩, hfq⟩ := this
    exact_mod_cast Finset.card_pos.mpr ⟨q, (Finset.mem_product.mp hfq).2⟩
  have hnF : (0 : ℝ) < σ.nF := by linarith
  set W : (Fin σ.k → ℕ) → ℕ := fun q => ∏ i, q i
  -- the pair term
  set T : (Fin σ.k → ℕ) → (Fin σ.k → ℕ) → ℂ := fun q q' =>
    (∑ i' ∈ range σ.nF, ∑ i ∈ range σ.nF,
      e (((a * W q * W q' : ℤ) : ℝ) * ((σ.lo + i : ℕ) : ℝ) * ((σ.lo + i' : ℕ) : ℝ) / d +
        (u * σ.V q * σ.V q') * (((σ.lo + i : ℕ) : ℝ) / σ.D0) *
          (((σ.lo + i' : ℕ) : ℝ) / σ.D0))) / (σ.nF : ℂ) ^ 2
  have hNpos : 0 < N σ.h σ.m := by rw [hN]; positivity
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ q q' : Fin σ.k → ℕ, ∀ i i' : ℕ,
      e ((a / d + u / N σ.h σ.m) *
        ((((σ.lo + i) * W q * ((σ.lo + i') * W q') : ℕ)) : ℝ)) =
      e (((a * W q * W q' : ℤ) : ℝ) * ((σ.lo + i : ℕ) : ℝ) * ((σ.lo + i' : ℕ) : ℝ) / d +
        (u * σ.V q * σ.V q') * (((σ.lo + i : ℕ) : ℝ) / σ.D0) * (((σ.lo + i' : ℕ) : ℝ) / σ.D0)) := by
    intro q q' i i'
    congr 1
    simp only [V, W, hN]
    push_cast
    field_simp
  have hU : σ.U (a / d + u / N σ.h σ.m) =
      (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, T q q') / (σ.Pi.card : ℂ) ^ 2 := by
    unfold U Ω
    rw [Finset.card_product, card_F σ hF]
    simp only [T, ← Finset.sum_div]
    rw [div_div, ← mul_pow, Nat.cast_mul, mul_comm (σ.nF : ℂ)]
    congr 1
    simp only [A]
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    calc _ = ∑ q ∈ σ.Pi, ∑ f ∈ σ.F, ∑ f' ∈ σ.F, ∑ q' ∈ σ.Pi,
          e ((a / d + u / N σ.h σ.m) * (((f * ∏ i, q i) * (f' * ∏ i, q' i) : ℕ) : ℝ)) :=
          Finset.sum_comm
      _ = ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ∑ f' ∈ σ.F, ∑ f ∈ σ.F,
          e ((a / d + u / N σ.h σ.m) * (((f * ∏ i, q i) * (f' * ∏ i, q' i) : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_congr rfl fun f _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun q' _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
          rw [σ.sum_F hF]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [σ.sum_F hF]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact key q q' i i'
  -- each pair of prime tuples
  set M : (Fin σ.k → ℕ) → (Fin σ.k → ℕ) → ℂ := fun q q' =>
    ∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * σ.V q * σ.V q' * x * y)
  have hpair : ∀ q ∈ σ.Pi, ∀ q' ∈ σ.Pi,
      ‖T q q' - M q q' / d‖ ≤ 2 ^ 10 * (d * (1 + |u|)) / σ.D0 := by
    intro q hq q' hq'
    have hW := σ.coprime_W hb hq hd hdT
    have hW' := σ.coprime_W hb hq' hd hdT
    have hcop : IsCoprime (a * W q * W q' : ℤ) (d : ℤ) := by
      refine IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_
      · exact Int.isCoprime_iff_gcd_eq_one.mpr hg
      · exact Nat.isCoprime_iff_coprime.mpr hW
      · exact Nat.isCoprime_iff_coprime.mpr hW'
    have hμ : ∀ f : ℕ, (d : ℤ) ∣ (a * W q * W q') * f ↔ d ∣ f := by
      intro f
      rw [← Int.natCast_dvd_natCast]
      constructor
      · intro h
        exact hcop.symm.dvd_of_dvd_mul_left h
      · intro h; exact dvd_mul_of_dvd_right h _
    have hpb := pair_bound σ.D0 hD64 σ.lo σ.nF hlo hn hnD hnD' hDn hx d hd
      (a * W q * W q') hμ (u * σ.V q * σ.V q')
    refine hpb.trans ?_
    obtain ⟨v1, v2⟩ := hb.V_mem q hq
    obtain ⟨w1, w2⟩ := hb.V_mem q' hq'
    have hc : |u * σ.V q * σ.V q'| ≤ |u| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ σ.V q by linarith),
        abs_of_nonneg (show 0 ≤ σ.V q' by linarith)]
      have : σ.V q * σ.V q' ≤ 1 := by nlinarith
      nlinarith [abs_nonneg u]
    gcongr
  rw [hU]
  unfold Imod
  have hP : (σ.Pi.card : ℂ) ≠ 0 := by exact_mod_cast hPc.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have heq : (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, T q q') / (σ.Pi.card : ℂ) ^ 2 -
      (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, M q q') / (σ.Pi.card : ℂ) ^ 2 / d =
      (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, (T q q' - M q q' / d)) / (σ.Pi.card : ℂ) ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
    field_simp
  rw [heq, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc ‖∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, (T q q' - M q q' / d)‖
      ≤ ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ‖T q q' - M q q' / d‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => norm_sum_le _ _)
    _ ≤ ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, 2 ^ 10 * (d * (1 + |u|)) / σ.D0 :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun q' hq' => hpair q hq q' hq'
    _ = _ := by simp [sq]; ring

theorem smallDenominators (hb : σ.Basic) (hF : σ.F = σ.Ffull) : σ.SmallDenominators := by
  intro a d u hd hg hR
  refine σ.smallDenominators_gen hb hF a d u hd hg ?_
  have h1 : (d : ℝ) ≤ d * (1 + |u|) :=
    le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg u])
  have h3 : (2 : ℝ) ^ 330 ≤ P0 σ.h σ.m := by
    have : 2 ^ 330 ≤ P0 σ.h σ.m := by
      unfold P0; exact Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hb.r_ge)
    exact_mod_cast this
  linarith

end Setup
end Young.Filler
