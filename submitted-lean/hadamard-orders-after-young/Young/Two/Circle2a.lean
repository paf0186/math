/- Source: claude-six-products and codex-young-two, Young/Two/Circle2a.lean. -/
import Young.Two.BadSetup
import Young.Two.Tail4
import Young.Two.Ibound
import Young.Two.Model
import Young.Two.Series
import Young.Two.Bessel

/-!
# two.tex Sections 2-4: regions on the circle and the model

On the arc about `a/d` with `d ≤ T`: the rectangle `B` is `|u| ≤ T`, the region `C` is
`d(1+|u|) ≤ T`.  `J2 = Σ 1_B (I(u)/d)^2` is the model of `U^2`, and
`U^2 = L + J2 + 1_C (U^2 - J2)` with `L = 1_{C^c} (U^2 - J2)`.
-/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

noncomputable def centersT : Finset (Σ _ : ℕ, ℕ) := (centers σ.Q₀).filter fun p => p.1 ≤ σ.Tn
noncomputable def ctr (p : Σ _ : ℕ, ℕ) : ℝ := (p.2 : ℝ) / p.1
noncomputable def ℓT (p : Σ _ : ℕ, ℕ) : ℝ := σ.Tc / p.1 - 1
noncomputable def Bθ (p : Σ _ : ℕ, ℕ) : Set ℝ :=
  Set.Icc (ctr p - σ.Tc / N σ.h σ.m) (ctr p + σ.Tc / N σ.h σ.m)
noncomputable def Cθ (p : Σ _ : ℕ, ℕ) : Set ℝ :=
  Set.Icc (ctr p - σ.ℓT p / N σ.h σ.m) (ctr p + σ.ℓT p / N σ.h σ.m)
noncomputable def gJ (p : Σ _ : ℕ, ℕ) (θ : ℝ) : ℂ :=
  (σ.Imod (N σ.h σ.m * (θ - ctr p)) / (p.1 : ℂ)) ^ 2
noncomputable def J2 (θ : ℝ) : ℂ := ∑ p ∈ σ.centersT, (σ.Bθ p).indicator (σ.gJ p) θ
noncomputable def Cset : Set ℝ := ⋃ p ∈ σ.centersT, σ.Cθ p
noncomputable def Lfun (θ : ℝ) : ℂ := (σ.Cset)ᶜ.indicator (fun θ => σ.U θ ^ 2 - σ.J2 θ) θ

theorem mem_centersT {p : Σ _ : ℕ, ℕ} :
    p ∈ σ.centersT ↔ p ∈ centers σ.Q₀ ∧ p.1 ≤ σ.Tn := mem_filter

theorem N_pos' (hb : σ.Basic) : 0 < N σ.h σ.m := by
  rw [σ.N_eq_Q hb]; exact pow_pos (σ.Q_pos hb) 5

theorem ℓT_bounds (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ σ.centersT) :
    0 ≤ σ.ℓT p ∧ σ.ℓT p ≤ σ.Tc := by
  rw [mem_centersT, mem_centers] at hp
  have hd0 : (0 : ℝ) < p.1 := by exact_mod_cast hp.1.1.1
  have hdT : (p.1 : ℝ) ≤ σ.Tc := by rw [σ.Tc_eq]; exact_mod_cast hp.2
  have hd1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.1.1.1
  unfold ℓT
  constructor
  · rw [sub_nonneg, le_div_iff₀ hd0, one_mul]; exact hdT
  · have : σ.Tc / p.1 ≤ σ.Tc := div_le_self σ.Tc_pos.le hd1
    linarith

theorem Tc_le_δ (hb : σ.Basic) : σ.Tc / N σ.h σ.m ≤ σ.δ := by
  unfold δ
  have hN := σ.N_pos' hb
  have h1 : σ.Tc ≤ Q σ.h σ.m := by rw [σ.Tc_eq]; exact σ.Tn_le_Q hb
  have hQ := σ.Q_pos hb
  exact div_le_div_of_nonneg_right (by linarith) hN.le

theorem Bθ_sub_arc (hb : σ.Basic) (p : Σ _ : ℕ, ℕ) : σ.Bθ p ⊆ σ.arc p := by
  intro θ hθ
  have := σ.Tc_le_δ hb
  simp only [Bθ, arc, ctr, Set.mem_Icc] at hθ ⊢
  constructor <;> linarith [hθ.1, hθ.2]

theorem Cθ_sub_Bθ (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ σ.centersT) : σ.Cθ p ⊆ σ.Bθ p := by
  intro θ hθ
  obtain ⟨h0, h1⟩ := σ.ℓT_bounds hb hp
  have hN := σ.N_pos' hb
  have : σ.ℓT p / N σ.h σ.m ≤ σ.Tc / N σ.h σ.m := div_le_div_of_nonneg_right h1 hN.le
  simp only [Cθ, Bθ, Set.mem_Icc] at hθ ⊢
  constructor <;> linarith [hθ.1, hθ.2]

theorem not_mem_arc_of_ne (hb : σ.Basic) {p p' : Σ _ : ℕ, ℕ} (hp : p ∈ centers σ.Q₀)
    (hp' : p' ∈ centers σ.Q₀) (hne : p' ≠ p) {θ : ℝ} (hθ : θ ∈ σ.arc p) : θ ∉ σ.arc p' :=
  fun h => Set.disjoint_left.mp (σ.arcs_disjoint hb hp' hp hne) h hθ

/-- On the arc about `p`, `J2` is the term of `p`. -/
theorem J2_on (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ centers σ.Q₀) {θ : ℝ}
    (hθ : θ ∈ σ.arc p) :
    σ.J2 θ = if p ∈ σ.centersT then (σ.Bθ p).indicator (σ.gJ p) θ else 0 := by
  unfold J2
  split_ifs with hT
  · refine sum_eq_single p (fun p' hp' hne => ?_) (fun h => absurd hT h)
    rw [Set.indicator_of_notMem]
    intro hB
    exact σ.not_mem_arc_of_ne hb hp ((σ.mem_centersT.mp hp').1) hne hθ (σ.Bθ_sub_arc hb p' hB)
  · refine sum_eq_zero fun p' hp' => ?_
    have hne : p' ≠ p := fun h => hT (h ▸ hp')
    rw [Set.indicator_of_notMem]
    intro hB
    exact σ.not_mem_arc_of_ne hb hp ((σ.mem_centersT.mp hp').1) hne hθ (σ.Bθ_sub_arc hb p' hB)

/-- On the arc about `p`, `θ ∈ C` exactly when `θ ∈ Cθ p` (and `p` has `d ≤ T`). -/
theorem Cset_on (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ centers σ.Q₀) {θ : ℝ}
    (hθ : θ ∈ σ.arc p) : θ ∈ σ.Cset ↔ p ∈ σ.centersT ∧ θ ∈ σ.Cθ p := by
  constructor
  · intro h
    simp only [Cset, Set.mem_iUnion] at h
    obtain ⟨p', hp', hC⟩ := h
    by_cases hpp : p' = p
    · subst hpp; exact ⟨hp', hC⟩
    · exact absurd (σ.Bθ_sub_arc hb p' (σ.Cθ_sub_Bθ hb hp' hC))
        (σ.not_mem_arc_of_ne hb hp ((σ.mem_centersT.mp hp').1) hpp hθ)
  · rintro ⟨hT, hC⟩
    simp only [Cset, Set.mem_iUnion]
    exact ⟨p, hT, hC⟩

/-- `U^2 = L + J2 + 1_C (U^2 - J2)`. -/
theorem U_sq_split (θ : ℝ) :
    σ.U θ ^ 2 = σ.Lfun θ + σ.J2 θ + σ.Cset.indicator (fun θ => σ.U θ ^ 2 - σ.J2 θ) θ := by
  unfold Lfun
  by_cases h : θ ∈ σ.Cset
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), Set.indicator_of_mem h]; ring
  · rw [Set.indicator_of_mem (Set.mem_compl h), Set.indicator_of_notMem h]; ring

end Setup
end Young.Filler
