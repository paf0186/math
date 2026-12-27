/- Source: claude-six-products and codex-young-two, Young/Two/OverlapAll.lean. -/
import Young.Three.Overlap

/-!
# The change of variables for all centers with `d < 2D`

As `Young.Three.overlap`, with `1 ≤ d < 2D` in place of `D ≤ d < 2D`: the spacing
`1/(4D^2)` and the divisor count below `2D` hold the same way.
-/

open Real Finset MeasureTheory

namespace Young.Three

/-- Arc centers `a/d`, `0 ≤ a < d`, `(a,d) = 1`, `1 ≤ d < 2D`. -/
def allCenters (D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ico 1 (2 * D)).sigma fun d => (range d).filter fun a => Nat.Coprime a d

/-- Total weight `Σ 1/(W,d)` of the centers with a given image is at most the number of
divisors of `W` below `2D`. -/
theorem fiber_weight_all (W D : ℕ) (hW : 1 ≤ W) (v : ℝ) :
    ∑ c ∈ (allCenters D).filter (fun c => Int.fract ((W : ℝ) * c.2 / c.1) = v),
      (1 / (Nat.gcd W c.1 : ℝ)) ≤ ((W.divisors.filter (· < 2 * D)).card : ℝ) := by
  classical
  set A : ℕ → Finset ℕ := fun d => ((range d).filter fun a => Nat.Coprime a d).filter
    fun a => Int.fract ((W : ℝ) * a / d) = v
  have e1 : ∑ c ∈ (allCenters D).filter (fun c => Int.fract ((W : ℝ) * c.2 / c.1) = v),
      (1 / (Nat.gcd W c.1 : ℝ)) = ∑ d ∈ Ico 1 (2 * D), ((A d).card : ℝ) / Nat.gcd W d := by
    rw [sum_filter, allCenters, sum_sigma]
    refine sum_congr rfl fun d _ => ?_
    simp only [A, card_filter, Nat.cast_sum]
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [e1]
  set Dv := (Ico 1 (2 * D)).filter fun d => (A d).Nonempty
  have e2 : ∀ d ∈ Ico 1 (2 * D), ((A d).card : ℝ) / Nat.gcd W d ≤ if (A d).Nonempty then 1 else 0 := by
    intro d hd
    have hd0 : 0 < d := by rw [mem_Ico] at hd; omega
    have hg : (0 : ℝ) < Nat.gcd W d := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hd0
    split_ifs with hne
    · rw [div_le_one hg]
      have := card_fiber_le W d hd0 (A d)
        (fun a ha => by simp only [A, mem_filter, mem_range] at ha; exact ha.1.1)
        (fun a ha a' ha' => by
          simp only [A, mem_filter] at ha ha'; rw [ha.2, ha'.2])
      exact_mod_cast this
    · rw [not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
  calc ∑ d ∈ Ico 1 (2 * D), ((A d).card : ℝ) / Nat.gcd W d
      ≤ ∑ d ∈ Ico 1 (2 * D), (if (A d).Nonempty then (1 : ℝ) else 0) := sum_le_sum e2
    _ = (Dv.card : ℝ) := by rw [← sum_filter]; simp [Dv]
    _ ≤ _ := by
        have : Dv.card ≤ (W.divisors.filter (· < 2 * D)).card := by
          refine card_le_card_of_injOn (fun d => Nat.gcd W d) (fun d hd => ?_) ?_
          · rw [Finset.mem_coe] at hd ⊢
            rw [mem_filter, mem_Ico] at hd
            rw [mem_filter, Nat.mem_divisors]
            refine ⟨⟨Nat.gcd_dvd_left W d, by omega⟩, ?_⟩
            have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right W d)
            show Nat.gcd W d < 2 * D
            omega
          · intro d hd d' hd' he
            simp only [Dv, coe_filter, Set.mem_setOf_eq, mem_Ico] at hd hd'
            obtain ⟨a, ha⟩ := hd.2
            obtain ⟨a', ha'⟩ := hd'.2
            simp only [A, mem_filter, mem_range] at ha ha'
            exact den_eq W a d a' d' (by omega) (by omega) ha.1.2 ha'.1.2 he
              (ha.2.trans ha'.2.symm)
        exact_mod_cast this

/-- three.tex (6), the change of variables: the arcs of a box, weighted by `1/(W,d)` and
pulled back by `θ ↦ Wθ`, cover the circle at most `9 M` times, `M` the number of divisors
of `W` below `2D`. -/
theorem overlap_all (φ : ℝ → ℝ) (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (hp : Function.Periodic φ 1) (W D : ℕ) (hW : 1 ≤ W) (hD : 1 ≤ D) (L N : ℝ) (hL : 0 ≤ L)
    (hN : 0 < N) (hrad : (W : ℝ) * L / N * D ^ 2 ≤ 1) :
    ∑ c ∈ allCenters D, (1 / (Nat.gcd W c.1 : ℝ)) *
        ∫ u in -L..L, φ (W * ((c.2 : ℝ) / c.1 + u / N)) ≤
      27 * ((W.divisors.filter (· < 2 * D)).card : ℝ) * (N / W) * ∫ x in (0 : ℝ)..1, φ x := by
  classical
  set M : ℝ := ((W.divisors.filter (· < 2 * D)).card : ℝ)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set ρ := (W : ℝ) * L / N
  have hρ0 : 0 ≤ ρ := by positivity
  have hρD : ρ * D ^ 2 ≤ 1 := hrad
  have hρ1 : ρ ≤ 1 := le_trans (le_mul_of_one_le_right hρ0 (by nlinarith)) hρD
  set x : (Σ _ : ℕ, ℕ) → ℝ := fun c => Int.fract ((W : ℝ) * c.2 / c.1)
  set Ψ : ℝ → ℝ := fun v => ∫ y in -ρ..ρ, φ (v + y)
  have hΨ0 : ∀ v, 0 ≤ Ψ v := fun v =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ => h0 _
  have hstep : ∀ c : Σ _ : ℕ, ℕ,
      ∫ u in -L..L, φ (W * ((c.2 : ℝ) / c.1 + u / N)) = (N / W) * Ψ (x c) := by
    intro c
    set β : ℝ := (W : ℝ) * c.2 / c.1
    have hWN : (W : ℝ) / N ≠ 0 := by positivity
    rw [show (∫ u in -L..L, φ (W * ((c.2 : ℝ) / c.1 + u / N))) =
        ∫ u in -L..L, φ ((W / N) * u + β) by
      congr 1; funext u; congr 1; simp only [β]; ring]
    rw [intervalIntegral.integral_comp_mul_add _ hWN, smul_eq_mul, inv_div]
    congr 1
    have e3 : ∫ y in -ρ..ρ, φ (β + y) = ∫ z in β + -ρ..β + ρ, φ z :=
      intervalIntegral.integral_comp_add_left (fun z => φ z) β
    rw [show (W : ℝ) / N * -L + β = β + -ρ by simp only [ρ]; ring,
      show (W : ℝ) / N * L + β = β + ρ by simp only [ρ]; ring, ← e3]
    simp only [Ψ, x]
    congr 1; funext y
    have := (hp.int_mul ⌊β⌋) (Int.fract β + y)
    rw [mul_one] at this
    have h2 : β + y = Int.fract β + y + ⌊β⌋ := by linarith [Int.fract_add_floor β]
    rw [h2, this]
  simp_rw [hstep]
  have hsum : ∑ c ∈ allCenters D, 1 / (Nat.gcd W c.1 : ℝ) * ((N / W) * Ψ (x c)) =
      (N / W) * ∑ c ∈ allCenters D, 1 / (Nat.gcd W c.1 : ℝ) * Ψ (x c) := by
    rw [mul_sum]; refine sum_congr rfl fun c _ => by ring
  rw [hsum]
  set V := (allCenters D).image x
  have hfib : ∑ c ∈ allCenters D, 1 / (Nat.gcd W c.1 : ℝ) * Ψ (x c) ≤ M * ∑ v ∈ V, Ψ v := by
    rw [← sum_fiberwise_of_maps_to (g := x) (t := V) (fun c hc => mem_image_of_mem x hc), mul_sum]
    refine sum_le_sum fun v _ => ?_
    have e4 : ∑ c ∈ (allCenters D).filter (fun c => x c = v), 1 / (Nat.gcd W c.1 : ℝ) * Ψ (x c) =
        (∑ c ∈ (allCenters D).filter (fun c => x c = v), 1 / (Nat.gcd W c.1 : ℝ)) * Ψ v := by
      rw [sum_mul]
      refine sum_congr rfl fun c hc => ?_
      rw [(mem_filter.mp hc).2]
    rw [e4]
    exact mul_le_mul_of_nonneg_right (fiber_weight_all W D hW v) (hΨ0 v)
  have hwin : ∑ v ∈ V, Ψ v ≤ 3 * (8 + 1) * ∫ z in (0 : ℝ)..1, φ z := by
    have := sum_windows φ hc h0 hp V (s := 1 / (4 * D ^ 2)) (ρ := ρ)
      (fun v hv => by
        obtain ⟨c, -, rfl⟩ := mem_image.mp hv
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) 8
      (by positivity)
      (fun v hv v' hv' hne => by
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
        obtain ⟨c', hc', rfl⟩ := mem_image.mp hv'
        simp only [allCenters, mem_sigma, mem_Ico] at hc hc'
        have hd1 : 0 < c.1 := by omega
        have hd2 : 0 < c'.1 := by omega
        refine le_trans ?_ (fract_sep W c.2 c.1 c'.2 c'.1 hd1 hd2 hne)
        have h1 : (c.1 : ℝ) < 2 * D := by exact_mod_cast hc.1.2
        have h2 : (c'.1 : ℝ) < 2 * D := by exact_mod_cast hc'.1.2
        have h3 : (0 : ℝ) < c.1 := by exact_mod_cast hd1
        have h4 : (0 : ℝ) < c'.1 := by exact_mod_cast hd2
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith)
      hρ0 hρ1 (by
        rw [show ((8 : ℕ) : ℝ) * (1 / (4 * D ^ 2)) = 2 / D ^ 2 by push_cast; field_simp; ring,
          le_div_iff₀ (by positivity)]
        linarith)
    calc ∑ v ∈ V, Ψ v = ∑ v ∈ V, ∫ y in -ρ..ρ, φ (v + y) := rfl
      _ ≤ _ := this
      _ = _ := by push_cast; ring
  have hI0 : 0 ≤ ∫ z in (0 : ℝ)..1, φ z :=
    intervalIntegral.integral_nonneg (by norm_num) fun y _ => h0 _
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  calc (N / W) * ∑ c ∈ allCenters D, 1 / (Nat.gcd W c.1 : ℝ) * Ψ (x c)
      ≤ (N / W) * (M * (3 * (8 + 1) * ∫ z in (0 : ℝ)..1, φ z)) := by
        gcongr
        exact hfib.trans (mul_le_mul_of_nonneg_left hwin hM0)
    _ = 27 * M * (N / W) * ∫ x in (0 : ℝ)..1, φ x := by ring

end Young.Three
