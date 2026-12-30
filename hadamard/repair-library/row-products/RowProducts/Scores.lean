import RowProducts.Channel

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

namespace RowProducts

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def weightedColumn (x w : I → ℝ) (R : Finset I) (v : Column I) : ℝ :=
  ∑ k ∈ R, w k * cellValue (x k) (v k)

def columnScore (c : Channel) (x w : I → ℝ) (a b : I) (R : Finset I)
    (v : Column I) : ℝ :=
  cellValue (x a) (v a) * cellValue (x b) (v b) * weightedColumn x w R v /
    (c.p * c.ρ) ^ 3

omit [DecidableEq I] in
private theorem weighted_mean (c : Channel) (x w : I → ℝ) (R : Finset I) :
    (∫ v, weightedColumn x w R v ∂columnLaw c) =
      (c.p * c.ρ) * ∑ k ∈ R, w k * x k := by
  unfold weightedColumn
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [integral_const_mul, column_sign_mean, mul_sum]
  exact sum_congr rfl fun k _ => by ring

private theorem weighted_second_moment (c : Channel) (x w : I → ℝ) (R : Finset I)
    (hx : ∀ k, x k ^ 2 = 1) :
    (∫ v, weightedColumn x w R v ^ 2 ∂columnLaw c) =
      (c.p - (c.p * c.ρ)^2) * (∑ k ∈ R, w k ^ 2) +
        (c.p * c.ρ)^2 * (∑ k ∈ R, w k * x k)^2 := by
  let Z (i : I) (v : Column I) := cellValue (x i) (v i)
  have hpair (i j : I) : (∫ v, Z i v * Z j v ∂columnLaw c) =
      (if i = j then c.p - (c.p * c.ρ)^2 * (x i)^2 else 0) +
        (c.p * c.ρ)^2 * x i * x j := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      simp only [← pow_two]
      change (∫ v, cellValue (x i) (v i) ^ 2 ∂columnLaw c) = _
      rw [column_sign_second_moment, hx i]
      nlinarith [hx i]
    · simp only [hij, ite_false, zero_add]
      rw [((independent_column_signs c x).indepFun hij).integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable]
      change (∫ v, cellValue (x i) (v i) ∂columnLaw c) *
        (∫ v, cellValue (x j) (v j) ∂columnLaw c) = _
      rw [column_sign_mean, column_sign_mean]
      ring
  have hsum (v : Column I) : weightedColumn x w R v ^ 2 =
      ∑ i ∈ R, ∑ j ∈ R, (w i * w j) * (Z i v * Z j v) := by
    simp only [weightedColumn, pow_two, sum_mul, mul_sum, Z]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring
  simp_rw [hsum, integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    integral_const_mul, hpair]
  let Q (i j : I) := w i * w j *
    ((if i = j then c.p - (c.p * c.ρ)^2 else 0) + (c.p * c.ρ)^2 * x i * x j)
  simp only [hx, mul_one]
  change (∑ i ∈ R, ∑ j ∈ R, Q i j) = _
  rw [← sum_coe_sort R (fun i => ∑ j ∈ R, Q i j)]
  simp_rw [← sum_coe_sort R (fun j => Q _ j)]
  rw [← sum_coe_sort R (fun i => w i ^ 2), ← sum_coe_sort R (fun i => w i * x i)]
  have hm := channel_linear_second_moment (I := ↥R) c.p (c.p * c.ρ)
    (fun i => w i) (fun i => x i)
  simp only [Subtype.ext_iff, hx, mul_one, ← sum_mul] at hm
  simpa only [Q, mul_comm (c.p - (c.p * c.ρ)^2)] using hm

/-- The exact first and second moments of a score at a fixed column. -/
theorem score_moments (c : Channel) (x w : I → ℝ) (a b : I) (R : Finset I)
    (hab : a ≠ b) (ha : a ∉ R) (hb : b ∉ R) (hx : ∀ k, x k ^ 2 = 1) :
    (∫ v, columnScore c x w a b R v ∂columnLaw c) =
      x a * x b * (∑ k ∈ R, w k * x k) ∧
    (∫ v, columnScore c x w a b R v ^ 2 ∂columnLaw c) =
      ((1 - c.p * c.ρ ^ 2) * (∑ k ∈ R, w k ^ 2) +
        c.p * c.ρ ^ 2 * (∑ k ∈ R, w k * x k)^2) / (c.p ^ 3 * c.ρ ^ 6) := by
  let X (i : I) (v : Column I) := cellValue (x i) (v i)
  let A (v : Column I) := X a v * X b v
  let V := weightedColumn x w R
  let T : Finset I := {a, b}
  have hd : Disjoint T R := by simp [T, ha, hb]
  have hi : iIndepFun (fun i (v : Column I) => v i) (columnLaw c) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  let f (u : T → Cell) :=
    cellValue (x a) (u ⟨a, by simp [T]⟩) * cellValue (x b) (u ⟨b, by simp [T]⟩)
  let g (u : R → Cell) := ∑ k : ↥R, w k * cellValue (x k) (u k)
  have hg (v : Column I) : g (fun k => v k) = V v := by
    simp only [g, V, weightedColumn]
    exact sum_coe_sort R (fun k => w k * cellValue (x k) (v k))
  have hind : IndepFun A V (columnLaw c) := by
    have hfun : g ∘ (fun v : Column I => fun k : R => v k) = V := funext hg
    rw [← hfun]
    exact (hi.indepFun_finset T R hd (fun i => measurable_pi_apply i)).comp
      (measurable_of_finite f) (measurable_of_finite g)
  have hind2 : IndepFun (fun v => A v ^ 2) (fun v => V v ^ 2) (columnLaw c) :=
    hind.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2) (by fun_prop) (by fun_prop)
  have hpair : IndepFun (X a) (X b) (columnLaw c) :=
    (independent_column_signs c x).indepFun hab
  have hpair2 : IndepFun (fun v => X a v ^ 2) (fun v => X b v ^ 2) (columnLaw c) :=
    hpair.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2) (by fun_prop) (by fun_prop)
  have hAi : (∫ v, A v ∂columnLaw c) = (c.p * c.ρ)^2 * (x a * x b) := by
    simpa only [A] using calc
      (∫ v, X a v * X b v ∂columnLaw c) = _ :=
        hpair.integral_fun_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
          (measurable_of_finite _).aestronglyMeasurable
      _ = _ := by dsimp [X]; rw [column_sign_mean, column_sign_mean]; ring
  have hAi2 : (∫ v, A v ^ 2 ∂columnLaw c) = c.p ^ 2 := by
    simp only [A, mul_pow]
    rw [hpair2.integral_fun_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    dsimp [X]
    rw [column_sign_second_moment, column_sign_second_moment, hx a, hx b]
    ring
  have hp := c.p_pos.ne'
  have hr := c.rho_pos.ne'
  constructor
  · change (∫ v, A v * V v / (c.p * c.ρ)^3 ∂columnLaw c) = _
    simp only [div_eq_mul_inv]
    rw [integral_mul_const, hind.integral_fun_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable,
      hAi]
    dsimp only [V]
    rw [weighted_mean]
    field_simp
  · change (∫ v, (A v * V v / (c.p * c.ρ)^3)^2 ∂columnLaw c) = _
    simp_rw [show ∀ v, (A v * V v / (c.p * c.ρ)^3)^2 =
        (A v ^ 2 * V v ^ 2) * (((c.p * c.ρ)^3)^2)⁻¹ by intro; ring]
    simp only [div_eq_mul_inv]
    rw [integral_mul_const, hind2.integral_fun_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable,
      hAi2]
    change c.p ^ 2 * (∫ v, weightedColumn x w R v ^ 2 ∂columnLaw c) * _ = _
    rw [weighted_second_moment c x w R hx]
    field_simp

theorem independent_scores {J : Type*} (c : Channel) (x : I → ℝ) (w : J → I → ℝ)
    (a b : J → I) (R : J → Finset I)
    (hd : Pairwise fun e f => Disjoint (insert (a e) (insert (b e) (R e)))
      (insert (a f) (insert (b f) (R f)))) :
    iIndepFun (fun e => columnScore c x (w e) (a e) (b e) (R e)) (columnLaw c) := by
  let G (e : J) := insert (a e) (insert (b e) (R e))
  have hi : iIndepFun (fun i (v : Column I) => v i) (columnLaw c) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hj : Function.Injective (fun q : Sigma (fun e => ↥(G e)) => q.2.val) := by
    rintro ⟨e, u⟩ ⟨f, v⟩ huv
    change u.val = v.val at huv
    have hef : e = f := by
      by_contra h
      exact disjoint_left.mp (hd h) u.property (show u.val ∈ G f from huv.symm ▸ v.property)
    subst f
    congr
    exact Subtype.ext huv
  let score (e : J) (u : G e → Cell) :=
    cellValue (x (a e)) (u ⟨a e, by simp [G]⟩) *
      cellValue (x (b e)) (u ⟨b e, by simp [G]⟩) *
      (∑ k : ↥(R e), w e k * cellValue (x k) (u ⟨k, by simp [G, k.property]⟩)) /
        (c.p * c.ρ)^3
  have hgroup := independent_groups (fun i : I => measurable_pi_apply i) hi
    (fun e (u : G e) => u.val) hj
  have hscore (e : J) (v : Column I) : score e (fun k : G e => v k) =
      columnScore c x (w e) (a e) (b e) (R e) v := by
    simp only [score, columnScore, weightedColumn]
    rw [sum_coe_sort (R e) (fun k => w e k * cellValue (x k) (v k))]
  simpa only [Function.comp_def, hscore] using hgroup.comp score (fun _ => measurable_of_finite _)

end

end RowProducts
