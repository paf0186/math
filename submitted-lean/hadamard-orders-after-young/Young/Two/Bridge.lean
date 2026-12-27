/- Source: claude-six-products and codex-young-two, Young/Two/Bridge.lean. -/
import Young.Two.Remainder
import Young.Two.ThreeGood

/-! From the Fourier coefficients to the list formulation of TwoGood. -/

open Real Finset MeasureTheory
open Young.Explicit.GolayLevels
open scoped Classical

set_option exponentiation.threshold 2000

namespace Young.Filler

namespace Setup

variable (σ : Setup)

def Eligible (G : ℕ → Prop) (Bp : ℕ) : Prop :=
  ∀ ω ∈ σ.Ω, ∀ a ∈ σ.toList ω, 0 < a ∧ a < 2 ^ Bp ∧ G a

theorem two_of_coef {G : ℕ → Prop} {s Bp m : ℕ} (hs : 3900 < s)
    (hbits : σ.m.log2 + 1 ≤ s + 1) (he : σ.Eligible G Bp)
    (hne : (∫ θ in (0 : ℝ)..1, σ.U θ ^ 2 * e (-((m : ℝ) * θ))) ≠ 0) :
    TwoGood G Bp s m := by
  obtain ⟨L, len, eq, mem⟩ := Explicit.fourier_support σ.S σ.w 2 (-(m : ℤ)) (by
    rw [σ.integral_eq_pow 2 m]; exact hne)
  obtain ⟨l₁,l₂,rfl⟩ := List.length_eq_two.mp len
  have hsum : l₁.prod + l₂.prod = m := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at eq
    omega
  have hlist : ∀ l ∈ [l₁,l₂], l.length = 2 * σ.k + 2 ∧
      ∀ a ∈ l, 0 < a ∧ a < 2 ^ Bp ∧ G a := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem l hl)
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    refine ⟨by simp [pairList, toList_length]; ring, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact he _ h₁ a ha
    · exact he _ h₂ a ha
  have hk : 1380 * σ.k < σ.m.log2 + 1 := by
    have hr : (690 : ℝ) ≤ σ.r' := by exact_mod_cast σ.basic.r_ge
    have hh := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) σ.k)
    have hh' : (1380 : ℝ) * σ.k < ((σ.m.log2 + 1 : ℕ) : ℝ) := by
      linarith only [hh, σ.basic.kr_le, t_hi σ.h_cases σ.large]
    exact_mod_cast hh'
  obtain ⟨h₁,g₁⟩ := hlist l₁ (by simp)
  obtain ⟨h₂,g₂⟩ := hlist l₂ (by simp)
  refine ⟨2 * σ.k + 2, l₁,l₂, by omega,h₁,h₂,by omega,hsum,fun a ha => ?_⟩
  exact (List.mem_append.mp ha).elim (g₁ a) (g₂ a)

theorem count_good_window {G : ℕ → Prop} {s Bp : ℕ} (hs : 3900 < s)
    (hlo : s ≤ σ.m.log2 + 1) (hhi : σ.m.log2 + 1 ≤ s + 1)
    (hf : σ.FewFillers) (hl : σ.SmallLoss) (he : σ.Eligible G Bp)
    (M : Finset ℕ) (hM : ∀ m ∈ M, N σ.h σ.m ≤ m ∧ (m : ℝ) ≤ 1.05 * N σ.h σ.m ∧
      ¬ TwoGood G Bp s m) :
    (M.card : ℝ) * (s : ℝ) ^ 11 * 32 ≤ N σ.h σ.m := by
  have hh := σ.interval_count σ.basic hf hl M fun m hm =>
    ⟨(hM m hm).1, (hM m hm).2.1, by
      by_contra hne
      exact (hM m hm).2.2 (σ.two_of_coef hs hhi he hne)⟩
  have ht := σ.basic.t_gt
  have hst : (s : ℝ) ≤ 2.01 * t σ.h σ.m := by
    have hh' : (s : ℝ) ≤ ((σ.m.log2 + 1 : ℕ) : ℝ) := by exact_mod_cast hlo
    linarith only [hh', t_lo σ.h_cases σ.large, ht]
  have ht0 := σ.atoms_t_pos σ.basic
  have hnum : (2.01 : ℝ) ^ 11 * 32 * (1600 * 2 ^ 60) ≤ t σ.h σ.m ^ 9 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht.le 9)
  apply le_of_mul_le_mul_right _ (show 0 < t σ.h σ.m ^ 9 by positivity)
  calc
    _ ≤ (M.card : ℝ) * (2.01 * t σ.h σ.m) ^ 11 * 32 * t σ.h σ.m ^ 9 := by gcongr
    _ = (2.01 : ℝ) ^ 11 * 32 * (M.card * t σ.h σ.m ^ 20) := by ring
    _ ≤ (2.01 : ℝ) ^ 11 * 32 * (1600 * 2 ^ 60 * N σ.h σ.m) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm (N σ.h σ.m)]
      exact mul_le_mul_of_nonneg_right hnum (σ.N_pos' σ.basic).le

end Setup

theorem two_setup (G : ℕ → Prop) {Bp : ℕ} (few : FewW G Bp) (n : ℕ)
    (large : 3900 < n.log2 + 1) (hBp : 2 * r 3 n + 4 ≤ Bp) :
    ∃ σ : Setup, σ.h = 3 ∧ σ.m = n ∧ σ.FewFillers ∧ σ.SmallLoss ∧ σ.Eligible G Bp := by
  obtain ⟨σ,h3,hm,hP,hF,hl⟩ := good_setup3 G few n large hBp
  have hB : 2 * σ.r' + 4 ≤ Bp := by simpa only [Setup.r', h3, hm] using hBp
  refine ⟨σ,h3,hm,?_,hl,?_⟩
  · have e : σ.Ffull \ σ.F = σ.Ffull.filter (fun f => ¬ G f) := by
      ext a; simp [hF]; tauto
    unfold Setup.FewFillers
    rw [e]
    exact σ.bad_ratio σ.basic G few hB
  · intro ω hω a ha
    obtain ⟨hpos,hsize⟩ := σ.factor_lt ω hω a ha
    exact ⟨hpos,hsize.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)),
      σ.good_factor G hP hF hω ha⟩

end Young.Filler
