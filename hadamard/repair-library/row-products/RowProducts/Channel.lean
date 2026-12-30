import RowProducts
import RowProducts.Concentration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.InfinitePi

open scoped BigOperators ENNReal
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset

namespace RowProducts

noncomputable section

structure Channel where
  p : ℝ
  ρ : ℝ
  p_pos : 0 < p
  p_le_one : p ≤ 1
  rho_pos : 0 < ρ
  rho_le_one : ρ ≤ 1

abbrev Cell := Fin 3
abbrev Column (I : Type*) := I → Cell
abbrev Sample (I : Type*) := I → Column I

/-- The three outcomes are erasure, observation without a flip, and
observation with a flip. -/
def cellMass (c : Channel) (a : Cell) : ℝ :=
  if a = 0 then 1 - c.p else if a = 1 then c.p * (1 + c.ρ) / 2 else
    c.p * (1 - c.ρ) / 2

private theorem cellMass_nonneg (c : Channel) (a : Cell) : 0 ≤ cellMass c a := by
  have hp := c.p_pos
  have hr := c.rho_pos
  have hp0 : 0 ≤ 1 - c.p := sub_nonneg.mpr c.p_le_one
  have hr0 : 0 ≤ 1 - c.ρ := sub_nonneg.mpr c.rho_le_one
  unfold cellMass
  split_ifs <;> first | assumption | positivity

def cellPMF (c : Channel) : PMF Cell :=
  PMF.ofFintype (fun a => ENNReal.ofReal (cellMass c a)) (by
    rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (cellMass_nonneg c 0)
      (cellMass_nonneg c 1), ← ENNReal.ofReal_add (add_nonneg
        (cellMass_nonneg c 0) (cellMass_nonneg c 1)) (cellMass_nonneg c 2)]
    have h : cellMass c 0 + cellMass c 1 + cellMass c 2 = 1 := by
      norm_num [cellMass]
      ring
    rw [h, ENNReal.ofReal_one])

def cellValue (x : ℝ) (a : Cell) : ℝ := if a = 0 then 0 else if a = 1 then x else -x

def cellLaw (c : Channel) : Measure Cell := (cellPMF c).toMeasure

instance (c : Channel) : IsProbabilityMeasure (cellLaw c) :=
  inferInstanceAs (IsProbabilityMeasure (cellPMF c).toMeasure)

theorem cellLaw_atom (c : Channel) (a : Cell) :
    (cellLaw c).real {a} = cellMass c a := by
  rw [measureReal_def, cellLaw, PMF.toMeasure_apply_singleton _ _ (.singleton _)]
  simp [cellPMF, ENNReal.toReal_ofReal (cellMass_nonneg c a)]

theorem cellValue_mean (c : Channel) (x : ℝ) :
    ∫ a, cellValue x a ∂cellLaw c = c.p * c.ρ * x := by
  rw [cellLaw, PMF.integral_eq_sum, Fin.sum_univ_three]
  simp only [cellPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (cellMass_nonneg c _),
    smul_eq_mul]
  norm_num [cellMass, cellValue]
  ring

theorem cellValue_second_moment (c : Channel) (x : ℝ) :
    ∫ a, cellValue x a ^ 2 ∂cellLaw c = c.p * x ^ 2 := by
  rw [cellLaw, PMF.integral_eq_sum, Fin.sum_univ_three]
  simp only [cellPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (cellMass_nonneg c _),
    smul_eq_mul]
  norm_num [cellMass, cellValue]
  ring

variable {I : Type*} [Fintype I]

def columnLaw (c : Channel) : Measure (Column I) :=
  Measure.pi (fun _ : I => cellLaw c)

instance (c : Channel) : IsProbabilityMeasure (columnLaw (I := I) c) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : I => cellLaw c))

def sampleLaw (c : Channel) : Measure (Sample I) :=
  Measure.pi (fun _ : I => columnLaw (I := I) c)

instance (c : Channel) : IsProbabilityMeasure (sampleLaw (I := I) c) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : I => columnLaw (I := I) c))

theorem independent_columns (c : Channel) :
    iIndepFun (fun j (ω : Sample I) => ω j) (sampleLaw c) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

theorem column_law (c : Channel) (j : I) :
    MeasurePreserving (fun ω : Sample I => ω j) (sampleLaw c) (columnLaw c) :=
  measurePreserving_eval (fun _ : I => columnLaw c) j

theorem independent_cells (c : Channel) :
    iIndepFun (fun ij : I × I => fun ω : Sample I => ω ij.2 ij.1) (sampleLaw c) := by
  have h := iIndepFun_uncurry_infinitePi' (μ := fun _ _ : I => cellLaw c)
    (X := fun _ _ => id) (fun _ _ => measurable_id)
  simp only [infinitePi_eq_pi] at h
  exact h.precomp Prod.swap_injective

theorem independent_column_signs (c : Channel) (x : I → ℝ) :
    iIndepFun (fun i (ω : Column I) => cellValue (x i) (ω i)) (columnLaw c) :=
  iIndepFun_pi (fun _ => (measurable_of_finite _).aemeasurable)

theorem column_sign_mean (c : Channel) (x : I → ℝ) (i : I) :
    ∫ ω : Column I, cellValue (x i) (ω i) ∂columnLaw c = c.p * c.ρ * x i := by
  have hmap : Measure.map (fun ω : Column I => ω i) (columnLaw c) = cellLaw c :=
    (measurePreserving_eval (fun _ : I => cellLaw c) i).map_eq
  rw [← integral_map (φ := fun ω : Column I => ω i) (f := cellValue (x i))
    (measurable_pi_apply i).aemeasurable (measurable_of_finite _).aestronglyMeasurable, hmap]
  exact cellValue_mean c (x i)

theorem column_sign_second_moment (c : Channel) (x : I → ℝ) (i : I) :
    ∫ ω : Column I, cellValue (x i) (ω i) ^ 2 ∂columnLaw c = c.p * x i ^ 2 := by
  have hmap : Measure.map (fun ω : Column I => ω i) (columnLaw c) = cellLaw c :=
    (measurePreserving_eval (fun _ : I => cellLaw c) i).map_eq
  rw [← integral_map (φ := fun ω : Column I => ω i) (f := fun a => cellValue (x i) a ^ 2)
    (measurable_pi_apply i).aemeasurable (measurable_of_finite _).aestronglyMeasurable, hmap]
  exact cellValue_second_moment c (x i)

/-- Restrict independent coordinates to disjoint groups, then regard each tuple as one variable. -/
theorem independent_groups {J K Ω A : Type*} {S : K → Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : J → Ω → A} (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    (f : (k : K) → S k → J) (hf : Function.Injective (fun q : Sigma S => f q.1 q.2)) :
    iIndepFun (fun k ω (a : S k) => X (f k a) ω) μ := by
  let ν (j : J) := μ.map (X j)
  have (j : J) : IsProbabilityMeasure (ν j) :=
    (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).2 inferInstance
  let C : (Sigma S → A) ≃ᵐ ((k : K) → S k → A) := MeasurableEquiv.piCurry (fun (_ : K) (_ : S _) => A)
  let F (ω : Ω) (q : Sigma S) := X (f q.1 q.2) ω
  have hF : Measurable F := measurable_pi_iff.mpr (fun q => hX _)
  have hflat : μ.map F = infinitePi (fun q : Sigma S => ν (f q.1 q.2)) := by
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun (q : Sigma S) => hX (f q.1 q.2))).mp (hi.precomp hf)
  have hgroups : μ.map (fun ω k (a : S k) => X (f k a) ω) =
      infinitePi (fun k => infinitePi (fun a : S k => ν (f k a))) := by
    change μ.map (C ∘ F) = _
    rw [← Measure.map_map C.measurable hF, hflat]
    exact infinitePi_map_piCurry (fun k a => ν (f k a))
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun k => measurable_pi_iff.mpr (fun (a : S k) => hX (f k a)))).2
  rw [hgroups]
  congr 1
  funext k
  symm
  exact (iIndepFun_iff_map_fun_eq_infinitePi_map (fun (a : S k) => hX (f k a))).mp
    (hi.precomp (fun a b hab => by
      have he : (⟨k, a⟩ : Sigma S) = ⟨k, b⟩ := hf hab
      exact (Sigma.mk.inj_iff.mp he).2.eq))

abbrev OtherColumns (I : Type*) (j : I) := {l : I // l ≠ j} → Column I

def otherColumns (j : I) (ω : Sample I) : OtherColumns I j := fun l => ω l

theorem column_indep_other (c : Channel) (j : I) :
    IndepFun (otherColumns j) (fun ω : Sample I => ω j) (sampleLaw c) := by
  have hs : Disjoint ({j}ᶜ : Set I) {j} := disjoint_compl_left
  exact ((independent_columns c).indepFun_set _ _ hs (fun q => measurable_pi_apply q)).comp
    (φ := id) (ψ := fun x => x ⟨j, Set.mem_singleton j⟩)
    measurable_id (measurable_of_finite _)

/-- A uniform error bound over accurate off-column observations survives averaging
over those observations. -/
theorem lift_column_bound (c : Channel) (j : I) (P : OtherColumns I j → Prop)
    (bad : OtherColumns I j → Column I → Prop) (q : ℝ≥0∞)
    (h : ∀ u, P u → columnLaw c {v | bad u v} ≤ q) :
    sampleLaw c {ω | P (otherColumns j ω) ∧ bad (otherColumns j ω) (ω j)} ≤ q := by
  classical
  let μ := (sampleLaw c).map (otherColumns j)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite (otherColumns j)).aemeasurable).2
      inferInstance
  let E : Set (OtherColumns I j × Column I) := {uv | P uv.1 ∧ bad uv.1 uv.2}
  have hE : MeasurableSet E := E.toFinite.measurableSet
  have hmap := (column_indep_other c j).map_prod_eq_prod_map_map
    (measurable_of_finite _).aemeasurable (measurable_pi_apply j).aemeasurable
  rw [(column_law c j).map_eq] at hmap
  change sampleLaw c ((fun ω : Sample I => (otherColumns j ω, ω j)) ⁻¹' E) ≤ q
  rw [← Measure.map_apply (measurable_of_finite _) hE, hmap, Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ _ : OtherColumns I j, q ∂μ := by
      apply lintegral_mono
      intro u
      by_cases hu : P u
      · simpa [E, hu] using h u hu
      · simp [E, hu]
    _ = q := by simp

end

end RowProducts
