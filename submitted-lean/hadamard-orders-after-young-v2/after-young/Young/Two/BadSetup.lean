/- Source: claude-six-products and codex-young-two, Young/Two/BadSetup.lean. -/
import Young.Two.Bad
import Young.Two.OverlapAll
import Young.Two.Cubic
import Young.Filler.SmallDenFinal
import Young.Filler.Main

/-!
# two.tex (10): `U_full - α^2 U` on the arcs with `d < 2D`

`fbad` is the filler-pair sum over the pairs with a bad filler, normalized by
`|Ffull|^2`.  Then `U_full - (|Ω|/|Ω_full|)^2 U = E_{q,q'} fbad(θ W(q,q'))`, and the
change of variables gives `Σ ∫ |U_full - α^2 U|^2 ≤ 27 (D0^2/.98) ∫_0^1 |fbad|^2`.
-/

open Real Finset MeasureTheory

namespace Young.Filler

/-- Parseval for a finite exponential sum over a `Finset`. -/
theorem integral_normSq_finset {α : Type*} (S : Finset α) (v : α → ℕ) :
    ∫ x in (0 : ℝ)..1, ‖∑ y ∈ S, e (x * v y)‖ ^ 2 =
      (((S ×ˢ S).filter fun p => v p.1 = v p.2).card : ℝ) := by
  classical
  have h := integral_normSq_sum (Y := S) (fun y => v y)
  have e1 : ∀ x : ℝ, ∑ y : S, e (x * (v y : ℝ)) = ∑ y ∈ S, e (x * v y) :=
    fun x => Finset.sum_coe_sort S (fun y => e (x * (v y : ℝ)))
  simp_rw [e1] at h
  rw [h]
  congr 1
  refine card_bij (fun p _ => (p.1.1, p.2.1)) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
  · rw [mem_filter] at hp ⊢
    exact ⟨mem_product.mpr ⟨p.1.2, p.2.2⟩, hp.2⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · rw [mem_filter, mem_product] at hq
    exact ⟨(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), by simp [hq.2], rfl⟩

namespace Setup
variable (σ : Setup)

/-- Filler pairs with a bad filler. -/
noncomputable def badPairs : Finset (ℕ × ℕ) := (σ.Ffull ×ˢ σ.Ffull) \ (σ.F ×ˢ σ.F)

/-- Their exponential sum, normalized by `|Ffull|^2`. -/
noncomputable def fbad (x : ℝ) : ℂ :=
  (∑ y ∈ σ.badPairs, e (x * ((y.1 * y.2 : ℕ) : ℝ))) / ((σ.Ffull.card : ℂ) ^ 2)

theorem continuous_fbad : Continuous σ.fbad := by
  unfold fbad
  exact (continuous_finsetSum _ fun y _ => continuous_e.comp (by fun_prop)).div_const _

theorem fbad_periodic : Function.Periodic σ.fbad 1 := by
  intro x
  unfold fbad
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [add_mul, one_mul, e_add,
    show (((y.1 * y.2 : ℕ) : ℝ)) = ((((y.1 * y.2 : ℕ)) : ℤ) : ℝ) by push_cast; rfl, e_int, mul_one]

/-- The energy of `fbad`: coincidences of bad pairs, at most twice those with a bad first
entry. -/
theorem fbad_energy (hb : σ.Basic) :
    ∫ x in (0 : ℝ)..1, ‖σ.fbad x‖ ^ 2 ≤
      2 * (2 * ⌊σ.D0⌋₊ * ∑ a ∈ σ.Ffull \ σ.F, (a.divisors.card : ℝ)) /
        (σ.Ffull.card : ℝ) ^ 4 := by
  classical
  have hFf : (0 : ℝ) < σ.Ffull.card := by
    have h1 := σ.Ffull_card; have := σ.D0_large; linarith
  have hint : ∫ x in (0 : ℝ)..1, ‖σ.fbad x‖ ^ 2 =
      (((σ.badPairs ×ˢ σ.badPairs).filter fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2).card : ℝ) /
        (σ.Ffull.card : ℝ) ^ 4 := by
    have : ∀ x, ‖σ.fbad x‖ ^ 2 =
        ‖∑ y ∈ σ.badPairs, e (x * ((y.1 * y.2 : ℕ) : ℝ))‖ ^ 2 / (σ.Ffull.card : ℝ) ^ 4 := by
      intro x; unfold fbad
      rw [norm_div, div_pow, norm_pow, Complex.norm_natCast, ← pow_mul]
    simp_rw [this]
    rw [intervalIntegral.integral_div, integral_normSq_finset σ.badPairs (fun y => y.1 * y.2)]
  rw [hint, div_le_div_iff_of_pos_right (by positivity)]
  set E := σ.Ffull \ σ.F
  set D := ⌊σ.D0⌋₊
  set lo := ⌈σ.D0 / 2⌉₊
  have hD256 : (256 : ℝ) ≤ σ.D0 :=
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ 690 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ σ.D0 := σ.D0_ge hb
  have hFmem : ∀ f ∈ σ.Ffull, lo ≤ f ∧ f ≤ D := by
    intro f hf
    rw [σ.Ffull_eq, mem_Icc] at hf; exact hf
  have hlo : 1 ≤ lo := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have : σ.D0 / 2 ≤ (lo : ℝ) := Nat.le_ceil _
    rw [h] at this; norm_num at this; linarith)
  have hDlo : D ≤ 2 * lo := by
    have h1 : (D : ℝ) ≤ σ.D0 := Nat.floor_le (by linarith)
    have h2 : σ.D0 / 2 ≤ (lo : ℝ) := Nat.le_ceil _
    have : (D : ℝ) ≤ 2 * lo := by linarith
    exact_mod_cast this
  have hE : E ⊆ σ.Ffull := sdiff_subset
  have Q := Young.Two.card_quad_bad E σ.Ffull D lo hlo hDlo hFmem hE
  -- swap the factors of the first pair
  have Q2 : ((((σ.Ffull ×ˢ E) ×ˢ (σ.Ffull ×ˢ σ.Ffull))).filter
      fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2).card ≤
      ((((E ×ˢ σ.Ffull) ×ˢ (σ.Ffull ×ˢ σ.Ffull))).filter
      fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2).card := by
    refine card_le_card_of_injOn (fun x => ((x.1.2, x.1.1), x.2)) (fun x hx => ?_)
      (fun x _ y _ h => ?_)
    · simp only [coe_filter, Set.mem_setOf_eq, mem_product] at hx ⊢
      exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2⟩, by rw [mul_comm]; exact hx.2⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2
  have hsplit : (σ.badPairs ×ˢ σ.badPairs).filter (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2) ⊆
      (((E ×ˢ σ.Ffull) ×ˢ (σ.Ffull ×ˢ σ.Ffull)).filter
        fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2) ∪
      (((σ.Ffull ×ˢ E) ×ˢ (σ.Ffull ×ˢ σ.Ffull)).filter
        fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2) := by
    intro x hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hx1, hx2⟩, h6⟩ := hx
    rw [badPairs, mem_sdiff, mem_product, mem_product] at hx1 hx2
    simp only [mem_union, mem_filter, mem_product, E, mem_sdiff]
    have a1 := hx1.1.1
    have a2 := hx1.1.2
    have a3 := hx2.1.1
    have a4 := hx2.1.2
    have a5 := hx1.2
    tauto
  have hc := (card_le_card hsplit).trans (card_union_le _ _)
  have hc' : (((σ.badPairs ×ˢ σ.badPairs).filter
      (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2)).card : ℝ) ≤
      2 * ((((E ×ˢ σ.Ffull) ×ˢ (σ.Ffull ×ˢ σ.Ffull)).filter
        fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2).card : ℝ) := by
    have : ((σ.badPairs ×ˢ σ.badPairs).filter
        (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2)).card ≤
        2 * ((((E ×ˢ σ.Ffull) ×ˢ (σ.Ffull ×ˢ σ.Ffull)).filter
          fun x => x.1.1 * x.1.2 = x.2.1 * x.2.2).card) := by omega
    exact_mod_cast this
  linarith

/-- The prime product of a pair of tuples. -/
noncomputable def Wq (q q' : Fin σ.k → ℕ) : ℕ := (∏ i, q i) * ∏ i, q' i

theorem sum_sq_split (θ : ℝ) (S : Finset ℕ) :
    ∑ ω ∈ S ×ˢ σ.Pi, ∑ ω' ∈ S ×ˢ σ.Pi, e (θ * ((σ.A ω * σ.A ω' : ℕ) : ℝ)) =
      ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ∑ y ∈ S ×ˢ S,
        e ((θ * σ.Wq q q') * ((y.1 * y.2 : ℕ) : ℝ)) := by
  rw [← sum_product' (f := fun ω ω' => e (θ * ((σ.A ω * σ.A ω' : ℕ) : ℝ)))]
  rw [← sum_product' (f := fun q q' => ∑ y ∈ S ×ˢ S, e ((θ * σ.Wq q q') * ((y.1 * y.2 : ℕ) : ℝ)))]
  rw [← sum_product' (f := fun (x : (Fin σ.k → ℕ) × (Fin σ.k → ℕ)) (y : ℕ × ℕ) =>
    e ((θ * σ.Wq x.1 x.2) * ((y.1 * y.2 : ℕ) : ℝ)))]
  refine Finset.sum_bij' (fun x _ => ((x.1.2, x.2.2), (x.1.1, x.2.1)))
    (fun z _ => ((z.2.1, z.1.1), (z.2.2, z.1.2))) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.2.2⟩, hx.1.1, hx.2.1⟩
  · intro z hz
    simp only [mem_product] at hz ⊢
    exact ⟨⟨hz.2.1, hz.1.1⟩, hz.2.2, hz.1.2⟩
  · intro x _; rfl
  · intro z _; rfl
  · intro x _
    simp only
    congr 1
    simp only [A, Wq]; push_cast; ring

/-- `U_full - α^2 U` as a mean of `fbad(θ W)` over pairs of prime tuples. -/
theorem U_full_sub (hb : σ.Basic) (θ : ℝ) :
    σ.withFull.U θ - ((σ.Ω.card : ℂ) / σ.Ωf.card) ^ 2 * σ.U θ =
      (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, σ.fbad (θ * σ.Wq q q')) / ((σ.Pi.card : ℂ) ^ 2) := by
  have hng : (0 : ℝ) < σ.Ω.card := by exact_mod_cast (σ.Ω_nonempty hb).card_pos
  have hPi : (0 : ℝ) < σ.Pi.card := by exact_mod_cast σ.Pi_card_pos hb
  have hFf : (0 : ℝ) < σ.Ffull.card := by
    have h1 := σ.Ffull_card; have := σ.D0_large; linarith
  have hΩf : σ.Ωf.card = σ.Ffull.card * σ.Pi.card := card_product _ _
  rw [σ.U_full_eq θ]
  unfold U
  rw [show σ.Ω = σ.F ×ˢ σ.Pi from rfl, show σ.Ωf = σ.Ffull ×ˢ σ.Pi from rfl,
    σ.sum_sq_split θ, σ.sum_sq_split θ]
  rw [show ((((σ.F ×ˢ σ.Pi).card : ℂ) / ((σ.Ffull ×ˢ σ.Pi).card : ℂ)) ^ 2 *
      ((∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ∑ y ∈ σ.F ×ˢ σ.F, e ((θ * σ.Wq q q') * ((y.1 * y.2 : ℕ) : ℝ))) /
        (((σ.F ×ˢ σ.Pi).card : ℂ)) ^ 2)) =
      (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ∑ y ∈ σ.F ×ˢ σ.F, e ((θ * σ.Wq q q') * ((y.1 * y.2 : ℕ) : ℝ))) /
        (((σ.Ffull ×ˢ σ.Pi).card : ℂ)) ^ 2 by
    have : ((σ.F ×ˢ σ.Pi).card : ℂ) ≠ 0 := by
      rw [card_product]; push_cast
      have := σ.card_F_pos hb
      exact mul_ne_zero (by exact_mod_cast this.ne') (by exact_mod_cast hPi.ne')
    field_simp]
  rw [← sub_div]
  have hsub : σ.F ×ˢ σ.F ⊆ σ.Ffull ×ˢ σ.Ffull :=
    product_subset_product σ.F_subset_Ffull σ.F_subset_Ffull
  have hdiff : ∀ q ∈ σ.Pi, ∀ q' ∈ σ.Pi,
      ∑ y ∈ σ.Ffull ×ˢ σ.Ffull, e ((θ * σ.Wq q q') * ((y.1 * y.2 : ℕ) : ℝ)) -
        ∑ y ∈ σ.F ×ˢ σ.F, e ((θ * σ.Wq q q') * ((y.1 * y.2 : ℕ) : ℝ)) =
      (σ.Ffull.card : ℂ) ^ 2 * σ.fbad (θ * σ.Wq q q') := by
    intro q _ q' _
    unfold fbad badPairs
    rw [← sum_sdiff hsub, add_sub_cancel_right]
    have hc : ((σ.Ffull.card : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hFf.ne')
    rw [mul_div_cancel₀ _ hc]
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum_congr rfl fun q hq => sum_congr rfl fun q' hq' => hdiff q hq q' hq', card_product]
  simp_rw [← mul_sum]
  push_cast
  have hc : ((σ.Ffull.card : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hFf.ne')
  rw [mul_pow, mul_div_mul_left _ _ hc]

theorem Wq_bounds (hb : σ.Basic) {q q' : Fin σ.k → ℕ} (hq : q ∈ σ.Pi) (hq' : q' ∈ σ.Pi) :
    0.98 * (σ.b : ℝ) ^ (σ.k + σ.k) ≤ σ.Wq q q' ∧ (σ.Wq q q' : ℝ) ≤ (σ.b : ℝ) ^ (σ.k + σ.k) := by
  obtain ⟨h1, h2⟩ := σ.V_mul_mem hb hq hq'
  have hbk : (0 : ℝ) < (σ.b : ℝ) ^ σ.k := by have := σ.atoms_b_pos hb; positivity
  have e : (σ.Wq q q' : ℝ) = σ.V q * σ.V q' * ((σ.b : ℝ) ^ σ.k * (σ.b : ℝ) ^ σ.k) := by
    simp only [Wq, V]; push_cast; field_simp
  rw [e, pow_add]
  constructor
  · exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · calc σ.V q * σ.V q' * ((σ.b : ℝ) ^ σ.k * (σ.b : ℝ) ^ σ.k) ≤
          1 * ((σ.b : ℝ) ^ σ.k * (σ.b : ℝ) ^ σ.k) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := one_mul _

theorem Wq_coprime (hb : σ.Basic) {q q' : Fin σ.k → ℕ} (hq : q ∈ σ.Pi) (hq' : q' ∈ σ.Pi)
    {d : ℕ} (hd : 1 ≤ d) (hdP : d ≤ P0 σ.h σ.m) : Nat.Coprime (σ.Wq q q') d :=
  Nat.Coprime.mul_left (σ.coprime_W hb hq hd (by exact_mod_cast hdP))
    (σ.coprime_W hb hq' hd (by exact_mod_cast hdP))

theorem Wq_divisors (hb : σ.Basic) {q q' : Fin σ.k → ℕ} (hq : q ∈ σ.Pi) (hq' : q' ∈ σ.Pi)
    {Dm : ℕ} (hDP : 2 * Dm ≤ P0 σ.h σ.m) :
    ((σ.Wq q q').divisors.filter (· < 2 * Dm)).card ≤ 1 := by
  refine card_le_one.mpr fun g hg g' hg' => ?_
  have h1 : ∀ x ∈ (σ.Wq q q').divisors.filter (· < 2 * Dm), x = 1 := by
    intro x hx
    rw [mem_filter, Nat.mem_divisors] at hx
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hx.1.2)
    have hc := σ.Wq_coprime hb hq hq' (d := x) hx0 (by omega)
    exact Nat.Coprime.eq_one_of_dvd hc.symm hx.1.1
  rw [h1 g hg, h1 g' hg']

/-- (10) on the arcs with `d < 2D`, `|u| ≤ L`: `Σ ∫ |U_full - α^2 U|^2 ≤ 27 (D0^2/.98) ∫|fbad|^2`. -/
theorem bad_region (hb : σ.Basic) {Dm : ℕ} (hDm : 1 ≤ Dm) (hDP : 2 * Dm ≤ P0 σ.h σ.m) {L : ℝ}
    (hL : 0 ≤ L) (hrad : L * Dm ^ 2 ≤ σ.D0 ^ 2) :
    ∑ c ∈ Three.allCenters Dm, ∫ u in -L..L,
        ‖σ.withFull.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m) -
          ((σ.Ω.card : ℂ) / σ.Ωf.card) ^ 2 * σ.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)‖ ^ 2 ≤
      27 * (σ.D0 ^ 2 / 0.98) * ∫ x in (0 : ℝ)..1, ‖σ.fbad x‖ ^ 2 := by
  classical
  set n : ℝ := (σ.Pi.card : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast σ.Pi_card_pos hb
  set φ : ℝ → ℝ := fun x => ‖σ.fbad x‖ ^ 2
  have hφc : Continuous φ := σ.continuous_fbad.norm.pow 2
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by positivity
  have hφp : Function.Periodic φ 1 := fun x => by simp only [φ, σ.fbad_periodic x]
  have hNs := σ.N_split hb (l := σ.k + σ.k) (m := 0) (by omega)
  rw [pow_zero, mul_one] at hNs
  have hD0 := σ.atoms_D0_pos hb
  have hbk : (0 : ℝ) < (σ.b : ℝ) ^ (σ.k + σ.k) := by have := σ.atoms_b_pos hb; positivity
  have hN : 0 < N σ.h σ.m := by rw [hNs]; positivity
  set θ : (Σ _ : ℕ, ℕ) → ℝ → ℝ := fun c u => (c.2 : ℝ) / c.1 + u / N σ.h σ.m
  have hθ : ∀ c, Continuous (θ c) := fun c => by simp only [θ]; fun_prop
  -- pointwise Cauchy-Schwarz over pairs of tuples
  have hpt : ∀ c u, ‖σ.withFull.U (θ c u) - ((σ.Ω.card : ℂ) / σ.Ωf.card) ^ 2 * σ.U (θ c u)‖ ^ 2 ≤
      (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, φ (σ.Wq q q' * θ c u)) / n ^ 2 := by
    intro c u
    rw [σ.U_full_sub hb, norm_div, norm_pow, Complex.norm_natCast, div_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcs := sq_sum_le_card_mul_sum_sq (s := σ.Pi ×ˢ σ.Pi)
      (f := fun x => ‖σ.fbad (θ c u * σ.Wq x.1 x.2)‖)
    rw [card_product, sum_product, sum_product] at hcs
    have hnorm : ‖∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, σ.fbad (θ c u * σ.Wq q q')‖ ≤
        ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ‖σ.fbad (θ c u * σ.Wq q q')‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun q _ => norm_sum_le _ _)
    have e1 : ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, φ (σ.Wq q q' * θ c u) =
        ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ‖σ.fbad (θ c u * σ.Wq q q')‖ ^ 2 := by
      simp only [φ, mul_comm]
    rw [e1]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    push_cast at hcs
    calc ‖∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, σ.fbad (θ c u * σ.Wq q q')‖ ^ 2 * n ^ 2
        ≤ ((σ.Pi.card : ℝ) * σ.Pi.card *
            ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ‖σ.fbad (θ c u * σ.Wq q q')‖ ^ 2) * n ^ 2 := by
          gcongr; exact hsq.trans hcs
      _ = (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ‖σ.fbad (θ c u * σ.Wq q q')‖ ^ 2) * (n ^ 2) ^ 2 := by
          simp only [n]; ring
  -- integrate and swap
  have hint : ∀ c, ∫ u in -L..L,
      ‖σ.withFull.U (θ c u) - ((σ.Ω.card : ℂ) / σ.Ωf.card) ^ 2 * σ.U (θ c u)‖ ^ 2 ≤
      (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ∫ u in -L..L, φ (σ.Wq q q' * θ c u)) / n ^ 2 := by
    intro c
    have hcL : Continuous fun u =>
        ‖σ.withFull.U (θ c u) - ((σ.Ω.card : ℂ) / σ.Ωf.card) ^ 2 * σ.U (θ c u)‖ ^ 2 :=
      (((σ.withFull.continuous_U.comp (hθ c)).sub
        (continuous_const.mul (σ.continuous_U.comp (hθ c)))).norm).pow 2
    have hcR : ∀ q q' : Fin σ.k → ℕ, Continuous fun u => φ (σ.Wq q q' * θ c u) :=
      fun q q' => hφc.comp (continuous_const.mul (hθ c))
    refine (intervalIntegral.integral_mono_on (by linarith) (hcL.intervalIntegrable _ _)
      ((continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun q' _ =>
        hcR q q').div_const _ |>.intervalIntegrable _ _) fun u _ => hpt c u).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun q _ =>
      (continuous_finsetSum _ fun q' _ => hcR q q').intervalIntegrable _ _)]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun q' _ => (hcR q q').intervalIntegrable _ _)]
  -- each pair of tuples: the change of variables
  have hpair : ∀ q ∈ σ.Pi, ∀ q' ∈ σ.Pi,
      ∑ c ∈ Three.allCenters Dm, ∫ u in -L..L, φ (σ.Wq q q' * θ c u) ≤
        27 * (σ.D0 ^ 2 / 0.98) * ∫ x in (0 : ℝ)..1, φ x := by
    intro q hq q' hq'
    obtain ⟨hW1, hW2⟩ := σ.Wq_bounds hb hq hq'
    have hW0 : (0 : ℝ) < σ.Wq q q' := lt_of_lt_of_le (by positivity) hW1
    have hWn : 1 ≤ σ.Wq q q' := by exact_mod_cast hW0
    have hrad' : (σ.Wq q q' : ℝ) * L / N σ.h σ.m * Dm ^ 2 ≤ 1 := by
      rw [hNs, div_mul_eq_mul_div, div_le_one (by positivity)]
      calc (σ.Wq q q' : ℝ) * L * Dm ^ 2 = σ.Wq q q' * (L * Dm ^ 2) := by ring
        _ ≤ (σ.b : ℝ) ^ (σ.k + σ.k) * σ.D0 ^ 2 := by gcongr
        _ = _ := by ring
    have hov := Three.overlap_all φ hφc hφ0 hφp (σ.Wq q q') Dm hWn hDm L (N σ.h σ.m) hL hN hrad'
    have hgcd : ∀ c ∈ Three.allCenters Dm, Nat.gcd (σ.Wq q q') c.1 = 1 := by
      intro c hc
      simp only [Three.allCenters, mem_sigma, mem_Ico] at hc
      exact σ.Wq_coprime hb hq hq' (by omega) (by omega)
    have hM : (((σ.Wq q q').divisors.filter (· < 2 * Dm)).card : ℝ) ≤ 1 := by
      exact_mod_cast σ.Wq_divisors hb hq hq' hDP
    have hNW : N σ.h σ.m / σ.Wq q q' ≤ σ.D0 ^ 2 / 0.98 := by
      rw [div_le_div_iff₀ hW0 (by norm_num), hNs]
      have : 0 ≤ σ.D0 ^ 2 := by positivity
      nlinarith
    have hI0 : 0 ≤ ∫ x in (0 : ℝ)..1, φ x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ => hφ0 x
    have e2 : ∑ c ∈ Three.allCenters Dm, ∫ u in -L..L, φ (σ.Wq q q' * θ c u) =
        ∑ c ∈ Three.allCenters Dm, (1 / (Nat.gcd (σ.Wq q q') c.1 : ℝ)) *
          ∫ u in -L..L, φ (σ.Wq q q' * ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)) := by
      refine sum_congr rfl fun c hc => ?_
      rw [hgcd c hc]; simp [θ]
    rw [e2]
    refine hov.trans ?_
    calc 27 * (((σ.Wq q q').divisors.filter (· < 2 * Dm)).card : ℝ) * (N σ.h σ.m / σ.Wq q q') *
          ∫ x in (0 : ℝ)..1, φ x ≤ 27 * 1 * (σ.D0 ^ 2 / 0.98) * ∫ x in (0 : ℝ)..1, φ x := by
          gcongr
      _ = _ := by ring
  calc ∑ c ∈ Three.allCenters Dm, ∫ u in -L..L,
        ‖σ.withFull.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m) -
          ((σ.Ω.card : ℂ) / σ.Ωf.card) ^ 2 * σ.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)‖ ^ 2
      ≤ ∑ c ∈ Three.allCenters Dm,
          (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ∫ u in -L..L, φ (σ.Wq q q' * θ c u)) / n ^ 2 :=
        sum_le_sum fun c _ => hint c
    _ = (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, ∑ c ∈ Three.allCenters Dm,
          ∫ u in -L..L, φ (σ.Wq q q' * θ c u)) / n ^ 2 := by
        rw [← sum_div]; congr 1
        rw [sum_comm]; refine sum_congr rfl fun q _ => ?_; rw [sum_comm]
    _ ≤ (∑ _q ∈ σ.Pi, ∑ _q' ∈ σ.Pi, 27 * (σ.D0 ^ 2 / 0.98) * ∫ x in (0 : ℝ)..1, φ x) / n ^ 2 := by
        gcongr with q hq q' hq'
        exact hpair q hq q' hq'
    _ = 27 * (σ.D0 ^ 2 / 0.98) * ∫ x in (0 : ℝ)..1, ‖σ.fbad x‖ ^ 2 := by
        simp only [sum_const, nsmul_eq_mul, n, φ]
        have hn' : (σ.Pi.card : ℝ) ≠ 0 := hn.ne'
        field_simp

end Setup
end Young.Filler
