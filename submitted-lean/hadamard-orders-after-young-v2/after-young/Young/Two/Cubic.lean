/- Source: claude-six-products and codex-young-two, Young/Two/Cubic.lean. -/
import Young.Filler.Cubic.Assembly

/-!
# two.tex Section 5: the cubic with good fillers

`σ` has fillers `F ⊆ Ffull` and `σ.withFull` the same primes with all fillers.
`|U - U_full| ≤ 4(1 - |F|/|Ffull|)`.  On the region `d(1+|u|) ≤ T` the energies
of both are at most `8927 r` per dyadic range of `d` by (6) with no primes in the
head, so the cubes differ by at most `54000 r^2 (1 - |F|/|Ffull|)` there.  The
model is that of `σ.withFull`, where (4) applies.
-/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

/-- The same primes with every filler in `[D0/2, D0]`. -/
noncomputable def withFull : Setup :=
  { σ with F := σ.Ffull, F_sub := subset_refl _, F_big := Nat.le_add_right _ _ }

theorem withFull_F : σ.withFull.F = σ.withFull.Ffull := rfl
theorem withFull_Ffull : σ.withFull.Ffull = σ.Ffull := rfl
theorem withFull_Pi : σ.withFull.Pi = σ.Pi := rfl
theorem withFull_Imod : σ.withFull.Imod = σ.Imod := rfl
theorem withFull_D0 : σ.withFull.D0 = σ.D0 := rfl

theorem F_subset_Ffull : σ.F ⊆ σ.Ffull := σ.F_sub

/-- The full sample space, in `σ`'s types. -/
noncomputable def Ωf : Finset (ℕ × (Fin σ.k → ℕ)) := σ.Ffull ×ˢ σ.Pi

theorem U_full_eq (θ : ℝ) : σ.withFull.U θ =
    (∑ ω ∈ σ.Ωf, ∑ ω' ∈ σ.Ωf, e (θ * ((σ.A ω * σ.A ω' : ℕ) : ℝ))) / (σ.Ωf.card : ℂ) ^ 2 := rfl

theorem Ω_sub_Ωf : σ.Ω ⊆ σ.Ωf := by
  intro ω hω
  simp only [Ωf, Ω, mem_product] at hω ⊢
  exact ⟨σ.F_subset_Ffull hω.1, hω.2⟩

/-- `|U - U_full| ≤ 2(1 - (|Ω|/|Ω_full|)^2)`. -/
theorem U_sub_full (hb : σ.Basic) (θ : ℝ) :
    ‖σ.U θ - σ.withFull.U θ‖ ≤ 2 * (1 - ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2) := by
  classical
  set Ωg := σ.Ω
  set Ωf := σ.Ωf
  have hsub : Ωg ⊆ Ωf := σ.Ω_sub_Ωf
  have hng : (0 : ℝ) < Ωg.card := by exact_mod_cast (σ.Ω_nonempty hb).card_pos
  have hnf : (Ωg.card : ℝ) ≤ Ωf.card := by exact_mod_cast card_le_card hsub
  have hnf0 : (0 : ℝ) < Ωf.card := lt_of_lt_of_le hng hnf
  set φ : (ℕ × (Fin σ.k → ℕ)) × (ℕ × (Fin σ.k → ℕ)) → ℂ :=
    fun x => e (θ * ((σ.A x.1 * σ.A x.2 : ℕ) : ℝ))
  have hAg : σ.U θ = (∑ x ∈ Ωg ×ˢ Ωg, φ x) / (Ωg.card : ℂ) ^ 2 := by
    unfold U; rw [sum_product]
  have hAf : σ.withFull.U θ = (∑ x ∈ Ωf ×ˢ Ωf, φ x) / (Ωf.card : ℂ) ^ 2 := by
    rw [σ.U_full_eq, sum_product]
  have hsub2 : Ωg ×ˢ Ωg ⊆ Ωf ×ˢ Ωf := product_subset_product hsub hsub
  have hsplit : ∑ x ∈ Ωf ×ˢ Ωf, φ x =
      ∑ x ∈ Ωg ×ˢ Ωg, φ x + ∑ x ∈ (Ωf ×ˢ Ωf) \ (Ωg ×ˢ Ωg), φ x := by
    rw [add_comm, sum_sdiff hsub2]
  have hφ : ∀ x, ‖φ x‖ = 1 := fun x => norm_e _
  have hA : ‖∑ x ∈ Ωg ×ˢ Ωg, φ x‖ ≤ (Ωg.card : ℝ) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    simp [hφ, card_product, sq]
  have hcard : ((Ωf ×ˢ Ωf) \ (Ωg ×ˢ Ωg)).card = Ωf.card ^ 2 - Ωg.card ^ 2 := by
    rw [card_sdiff_of_subset hsub2, card_product, card_product, sq, sq]
  have hle2 : Ωg.card ^ 2 ≤ Ωf.card ^ 2 := Nat.pow_le_pow_left (card_le_card hsub) 2
  have hR : ‖∑ x ∈ (Ωf ×ˢ Ωf) \ (Ωg ×ˢ Ωg), φ x‖ ≤ (Ωf.card : ℝ) ^ 2 - (Ωg.card : ℝ) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hφ, sum_const, nsmul_eq_mul, mul_one]
    rw [hcard, Nat.cast_sub hle2]; push_cast; rfl
  rw [hAg, hAf, hsplit]
  set A := ∑ x ∈ Ωg ×ˢ Ωg, φ x
  set R := ∑ x ∈ (Ωf ×ˢ Ωf) \ (Ωg ×ˢ Ωg), φ x
  have e1 : A / (Ωg.card : ℂ) ^ 2 - (A + R) / (Ωf.card : ℂ) ^ 2 =
      A * (((Ωg.card : ℂ) ^ 2)⁻¹ - ((Ωf.card : ℂ) ^ 2)⁻¹) - R / (Ωf.card : ℂ) ^ 2 := by ring
  rw [e1]
  have hdiff : 0 ≤ ((Ωg.card : ℝ) ^ 2)⁻¹ - ((Ωf.card : ℝ) ^ 2)⁻¹ := by
    rw [sub_nonneg]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hng.le hnf 2)
  have hc : ((Ωg.card : ℂ) ^ 2)⁻¹ - ((Ωf.card : ℂ) ^ 2)⁻¹ =
      ((((Ωg.card : ℝ) ^ 2)⁻¹ - ((Ωf.card : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  calc ‖A * (((Ωg.card : ℂ) ^ 2)⁻¹ - ((Ωf.card : ℂ) ^ 2)⁻¹) - R / (Ωf.card : ℂ) ^ 2‖
      ≤ ‖A‖ * (((Ωg.card : ℝ) ^ 2)⁻¹ - ((Ωf.card : ℝ) ^ 2)⁻¹) + ‖R‖ / (Ωf.card : ℝ) ^ 2 := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, hc, Complex.norm_real,
          Real.norm_of_nonneg hdiff]
    _ ≤ (Ωg.card : ℝ) ^ 2 * (((Ωg.card : ℝ) ^ 2)⁻¹ - ((Ωf.card : ℝ) ^ 2)⁻¹) +
          ((Ωf.card : ℝ) ^ 2 - (Ωg.card : ℝ) ^ 2) / (Ωf.card : ℝ) ^ 2 := by
        gcongr
    _ = 2 * (1 - ((Ωg.card : ℝ) / Ωf.card) ^ 2) := by
        field_simp; ring

/-- (6) with no primes in the head: the energy of `U` on the region `d(1+|u|) ≤ T`
for `d` in one dyadic range. -/
theorem box_small (hb : σ.Basic) (i : ℕ) (hi : i ≤ σ.τ) :
    ∑ c ∈ Three.boxCenters (2 ^ i), ∫ u in -(σ.Tc / 2 ^ i)..(σ.Tc / 2 ^ i),
        ‖σ.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)‖ ^ 2 ≤ 27 / 0.98 * (324 * σ.r') := by
  have hT2 := σ.Tc_sq hb
  have hD0 := σ.atoms_D0_pos hb
  have hTc := σ.Tc_pos
  have hD1 : (1 : ℝ) ≤ σ.D0 := le_trans (by norm_num) (σ.D0_ge hb)
  have hbox := σ.box hb (l := 0) (m := σ.k + σ.k) (J := 0) (D := 2 ^ i) (by omega)
    Nat.one_le_two_pow (by
      rw [zero_add, pow_one, ← pow_succ']
      unfold P0
      exact Nat.pow_le_pow_right (by norm_num)
        (show i + 1 ≤ σ.r' by have := hb.r_ge; unfold τ at hi; omega))
    (L := σ.Tc / 2 ^ i) (by positivity) (by
      rw [pow_zero, mul_one]
      have h2i : ((2 ^ i : ℕ) : ℝ) ≤ σ.Tc := by
        rw [σ.Tc_eq]; unfold Tn; push_cast
        exact pow_le_pow_right₀ (by norm_num) hi
      have hpos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
      calc σ.Tc / 2 ^ i * ((2 ^ i : ℕ) : ℝ) ^ 2 = σ.Tc * ((2 ^ i : ℕ) : ℝ) := by
            push_cast; field_simp
        _ ≤ σ.Tc * σ.Tc := by gcongr
        _ ≤ σ.D0 ^ 2 := by nlinarith)
  simp only [pow_zero, mul_one, one_pow, mul_zero, zero_add, Nat.cast_zero] at hbox
  refine hbox.trans ?_
  have hlog := σ.log_D0_le hb
  have : 162 * (1 + Real.log σ.D0) ≤ 324 * σ.r' := by linarith
  linarith

set_option maxHeartbeats 800000 in
/-- The energy of `U` on all arcs with `d ≤ T`, `|u| ≤ T/d - 1`. -/
theorem energy_lowT (hb : σ.Basic) (Q₀' T₀ : ℕ) (hQ : Q₀' = σ.Q₀) (hT : T₀ = σ.Tn) :
    ∑ p ∈ (centers Q₀').filter (fun p => p.1 ≤ T₀),
        ∫ u in -(σ.Tc / p.1 - 1)..(σ.Tc / p.1 - 1), ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2 ≤
      ((σ.τ : ℝ) + 1) * (27 / 0.98 * (324 * σ.r')) := by
  subst hQ hT
  have hmaps : ∀ p ∈ (centers σ.Q₀).filter (fun p => p.1 ≤ σ.Tn),
      Nat.log 2 p.1 ∈ range (σ.τ + 1) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_range, Nat.lt_succ_iff]
    have := Nat.log_mono_right (b := 2) hp.2
    unfold Tn at this; rwa [Nat.log_pow (by norm_num)] at this
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ i ∈ range (σ.τ + 1), ∑ p ∈ ((centers σ.Q₀).filter (fun p => p.1 ≤ σ.Tn)).filter
          (fun p => Nat.log 2 p.1 = i),
          ∫ u in -(σ.Tc / p.1 - 1)..(σ.Tc / p.1 - 1), ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2
      ≤ ∑ i ∈ range (σ.τ + 1), ∑ c ∈ Three.boxCenters (2 ^ i),
          ∫ u in -(σ.Tc / 2 ^ i)..(σ.Tc / 2 ^ i), ‖σ.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)‖ ^ 2 := by
        refine sum_le_sum fun i hi => ?_
        have hsub : ((centers σ.Q₀).filter (fun p => p.1 ≤ σ.Tn)).filter
            (fun p => Nat.log 2 p.1 = i) ⊆ Three.boxCenters (2 ^ i) := by
          intro p hp
          simp only [mem_filter, mem_centers] at hp
          obtain ⟨⟨⟨⟨hd1, -⟩, hlt, hco⟩, -⟩, hlog⟩ := hp
          simp only [Three.boxCenters, mem_sigma, mem_Ico, mem_filter, mem_range]
          refine ⟨⟨?_, ?_⟩, hlt, hco⟩
          · rw [← hlog]; exact Nat.pow_log_le_self 2 (by omega)
          · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p.1
            rw [hlog, pow_succ] at this; omega
        have hL0 : 0 ≤ σ.Tc / 2 ^ i := by have := σ.Tc_pos; positivity
        have hstep : ∀ p ∈ ((centers σ.Q₀).filter (fun p => p.1 ≤ σ.Tn)).filter
            (fun p => Nat.log 2 p.1 = i),
            ∫ u in -(σ.Tc / p.1 - 1)..(σ.Tc / p.1 - 1), ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2
              ≤ ∫ u in -(σ.Tc / 2 ^ i)..(σ.Tc / 2 ^ i),
                ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2 := by
          intro p hp
          simp only [mem_filter, mem_centers] at hp
          obtain ⟨⟨⟨⟨hd1, -⟩, -, -⟩, hdT⟩, hlog⟩ := hp
          have hd0 : (0 : ℝ) < p.1 := by exact_mod_cast hd1
          have h2 : (2 : ℝ) ^ i ≤ p.1 := by
            rw [← hlog]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have hTd : σ.Tc / p.1 ≤ σ.Tc / 2 ^ i :=
            div_le_div_of_nonneg_left σ.Tc_pos.le (by positivity) h2
          have hℓ0 : 0 ≤ σ.Tc / p.1 - 1 := by
            rw [sub_nonneg, le_div_iff₀ hd0, one_mul, σ.Tc_eq]; exact_mod_cast hdT
          have hc : Continuous fun u => ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2 :=
            (σ.continuous_U.comp (by fun_prop)).norm.pow 2
          rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
            (by linarith)]
          exact setIntegral_mono_set (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (Filter.Eventually.of_forall fun u => by positivity)
            (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc (by linarith) (by linarith)))
        have hnn : ∀ c ∈ Three.boxCenters (2 ^ i), c ∉ ((centers σ.Q₀).filter
            (fun p => p.1 ≤ σ.Tn)).filter (fun p => Nat.log 2 p.1 = i) → 0 ≤
            ∫ u in -(σ.Tc / 2 ^ i)..(σ.Tc / 2 ^ i), ‖σ.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)‖ ^ 2 :=
          fun c _ _ => intervalIntegral.integral_nonneg (by linarith) fun u _ => by positivity
        exact (sum_le_sum hstep).trans (sum_le_sum_of_subset_of_nonneg hsub hnn)
    _ ≤ ∑ _i ∈ range (σ.τ + 1), (27 / 0.98 * (324 * (σ.r' : ℝ)) : ℝ) := by
        refine sum_le_sum fun i hi => σ.box_small hb i ?_
        rw [mem_range] at hi; omega
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The model part of `arc_main3` on `|u| ≤ T/d - 1`. -/
theorem inner_main3 (hb : σ.Basic) (hF : σ.F = σ.Ffull) (hi : σ.IDecay) (a : ℤ) (d : ℕ)
    (hd : 1 ≤ d) (hdT : (d : ℝ) ≤ σ.Tc) (hg : Int.gcd a d = 1) :
    ‖(∫ u in -(σ.Tc / d - 1)..(σ.Tc / d - 1), σ.G3 a d u) - σ.J3 (σ.Tc / d - 1) / (d : ℂ) ^ 3‖ ≤
      2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * d ^ 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set ℓ := σ.Tc / d - 1
  have hℓ0 : 0 ≤ ℓ := by
    simp only [ℓ]; rw [sub_nonneg, le_div_iff₀ hd0, one_mul]; exact hdT
  have inR : ∀ u, |u| ≤ ℓ → (d : ℝ) * (1 + |u|) ≤ σ.Tc := by
    intro u hu
    have : 1 + |u| ≤ σ.Tc / d := by simp only [ℓ] at hu; linarith
    rwa [le_div_iff₀ hd0, mul_comm] at this
  set M : ℝ → ℂ := fun u => (σ.Imod u / d) ^ 3 * e (-(3 / 2 * u))
  have cM : Continuous M :=
    ((σ.continuous_Imod.div_const _).pow 3).mul (continuous_e.comp (by fun_prop))
  have rep := tail_bound ((σ.continuous_G3 a d).sub cM) le_rfl hℓ0 (p := 2) (by norm_num)
    (K := 75 * 2 ^ 10 * σ.Tc / (σ.D0 * d ^ 2)) fun u _ hu =>
      σ.replace_bound3 hb hF hi a d hd hg u (inR u hu)
  simp only [neg_zero, intervalIntegral.integral_same, sub_zero, add_zero, one_rpow] at rep
  have model : ∫ u in -ℓ..ℓ, M u = σ.J3 ℓ / (d : ℂ) ^ 3 := by
    unfold J3
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr; intro u _; simp only [M]; rw [div_pow]; ring
  have ii : ∀ f : ℝ → ℂ, Continuous f → ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun f hf a b => hf.intervalIntegrable a b
  simp only [Pi.sub_apply] at rep
  rw [intervalIntegral.integral_sub (ii _ (σ.continuous_G3 a d) _ _) (ii _ cM _ _), model] at rep
  refine rep.trans (le_of_eq ?_)
  norm_num

theorem cube_diff (x y : ℂ) {δ : ℝ} (h : ‖x - y‖ ≤ δ) :
    ‖x ^ 3 - y ^ 3‖ ≤ δ * (3 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have e : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  have h2 : ‖x ^ 2 + x * y + y ^ 2‖ ≤ (3 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    calc ‖x ^ 2 + x * y + y ^ 2‖ ≤ ‖x ^ 2 + x * y‖ + ‖y ^ 2‖ := norm_add_le _ _
      _ ≤ ‖x ^ 2‖ + ‖x * y‖ + ‖y ^ 2‖ := by gcongr; exact norm_add_le _ _
      _ = ‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
      _ ≤ (3 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  rw [e, norm_mul]
  calc ‖x - y‖ * ‖x ^ 2 + x * y + y ^ 2‖ ≤ δ * ((3 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
        mul_le_mul h h2 (norm_nonneg _) ((norm_nonneg _).trans h)
    _ = _ := by ring

/-- The arc error with good fillers. -/
theorem arc_errG (hb : σ.Basic) (hi : σ.IDecay) {p : Σ _ : ℕ, ℕ} (hp : p ∈ centers σ.Q₀) :
    ‖σ.Gint3 p - σ.mainD3 p.1‖ ≤
      ‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 (p.2 : ℤ) p.1 u) -
          ∫ u in -σ.ℓc p.1..σ.ℓc p.1, σ.G3 (p.2 : ℤ) p.1 u‖ +
        (if p.1 ≤ σ.Tn then 2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (p.1 : ℝ) ^ 2)) +
          2 * (1 - ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2) * (3 / 2) *
            ((∫ u in -(σ.Tc / p.1 - 1)..(σ.Tc / p.1 - 1),
              ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2) +
             ∫ u in -(σ.Tc / p.1 - 1)..(σ.Tc / p.1 - 1),
              ‖σ.withFull.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2)
          else 0) := by
  rw [mem_centers] at hp
  obtain ⟨⟨hd1, -⟩, -, hco⟩ := hp
  have hg : Int.gcd (p.2 : ℤ) p.1 = 1 := by simpa [Int.gcd] using hco
  set δ := 2 * (1 - ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2)
  unfold mainD3 Gint3 ℓc
  split_ifs with hT
  swap
  · simp
  have hT' : (p.1 : ℝ) ≤ σ.Tc := by rw [σ.Tc_eq]; exact_mod_cast hT
  set ℓ := σ.Tc / p.1 - 1
  have hd0 : (0 : ℝ) < p.1 := by exact_mod_cast hd1
  have hℓ0 : 0 ≤ ℓ := by simp only [ℓ]; rw [sub_nonneg, le_div_iff₀ hd0, one_mul]; exact hT'
  set σf := σ.withFull
  have hin : ‖(∫ u in -ℓ..ℓ, σf.G3 (p.2 : ℤ) p.1 u) - σf.J3 ℓ / (p.1 : ℂ) ^ 3‖ ≤
      2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (p.1 : ℝ) ^ 2)) :=
    σf.inner_main3 σf.basic rfl hi (p.2 : ℤ) p.1 hd1 hT' hg
  -- the cube difference
  set θ : ℝ → ℝ := fun u => (p.2 : ℝ) / p.1 + u / N σ.h σ.m
  have hθ : Continuous θ := by simp only [θ]; fun_prop
  have hpt : ∀ u, ‖σ.G3 (p.2 : ℤ) p.1 u - σf.G3 (p.2 : ℤ) p.1 u‖ ≤
      δ * (3 / 2) * (‖σ.U (θ u)‖ ^ 2 + ‖σf.U (θ u)‖ ^ 2) := by
    intro u
    have e1 : σ.G3 (p.2 : ℤ) p.1 u - σf.G3 (p.2 : ℤ) p.1 u =
        (σ.U (θ u) ^ 3 - σf.U (θ u) ^ 3) * e (-(3 / 2 * u)) := by
      show σ.U _ ^ 3 * _ - σf.U _ ^ 3 * _ = _
      rw [show N σf.h σf.m = N σ.h σ.m from rfl]
      simp only [θ, Int.cast_natCast]; ring
    rw [e1, norm_mul, norm_e, mul_one]
    exact cube_diff _ _ (σ.U_sub_full hb (θ u))
  have hcU : Continuous fun u => ‖σ.U (θ u)‖ ^ 2 := (σ.continuous_U.comp hθ).norm.pow 2
  have hcF : Continuous fun u => ‖σf.U (θ u)‖ ^ 2 := (σf.continuous_U.comp hθ).norm.pow 2
  have hmid : ‖(∫ u in -ℓ..ℓ, σ.G3 (p.2 : ℤ) p.1 u) - ∫ u in -ℓ..ℓ, σf.G3 (p.2 : ℤ) p.1 u‖ ≤
      δ * (3 / 2) * ((∫ u in -ℓ..ℓ, ‖σ.U (θ u)‖ ^ 2) + ∫ u in -ℓ..ℓ, ‖σf.U (θ u)‖ ^ 2) := by
    rw [← intervalIntegral.integral_sub ((σ.continuous_G3 _ _).intervalIntegrable _ _)
      ((σf.continuous_G3 _ _).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun u _ => hpt u)
      ((continuous_const.mul (hcU.add hcF)).intervalIntegrable _ _)).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hcU.intervalIntegrable _ _) (hcF.intervalIntegrable _ _)]
  have hJ : σf.J3 ℓ = σ.J3 ℓ := rfl
  have e2 : (∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 (p.2 : ℤ) p.1 u) -
      σ.J3 (σ.Tc / p.1 - 1) / (p.1 : ℂ) ^ 3 =
      ((∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 (p.2 : ℤ) p.1 u) -
        ∫ u in -ℓ..ℓ, σ.G3 (p.2 : ℤ) p.1 u) +
      ((∫ u in -ℓ..ℓ, σ.G3 (p.2 : ℤ) p.1 u) - ∫ u in -ℓ..ℓ, σf.G3 (p.2 : ℤ) p.1 u) +
      ((∫ u in -ℓ..ℓ, σf.G3 (p.2 : ℤ) p.1 u) - σf.J3 ℓ / (p.1 : ℂ) ^ 3) := by
    rw [hJ]; ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hmid)) hin |>.trans (le_of_eq ?_)
  ring

/-- two.tex Section 5: (2) for three products with good fillers. -/
theorem circlePos3G (h3 : σ.h = 3) (hb : σ.Basic) (hd3 : σ.ArcDecay) (ho : σ.OffArc)
    (hi : σ.IDecay) (hgood : 2 * (1 - ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2) * (σ.r' : ℝ) ^ 6 ≤ 1) :
    σ.CirclePos := by
  have hN : 0 < N σ.h σ.m := by rw [σ.N_eq_Q hb]; exact pow_pos (σ.Q_pos hb) 5
  have hI : (∫ θ in (0 : ℝ)..1, σ.U θ ^ σ.h * e (-(σ.m * θ))) = ∫ θ in (0 : ℝ)..1, σ.f3 θ := by
    unfold f3; rw [h3]
  unfold CirclePos; rw [hI]
  set ep : (Σ _ : ℕ, ℕ) → ℂ := fun p => e (-((p.2 : ℝ) * σ.m / p.1))
  have hTQ := σ.Tn_le_Q₀ hb
  have hdec : (N σ.h σ.m : ℂ) * (∫ θ in (0 : ℝ)..1, σ.f3 θ) =
      (∑ d ∈ Icc 1 σ.Tn, ram σ.m d * (σ.J3 (σ.Tc / d - 1) / (d : ℂ) ^ 3)) +
      (∑ p ∈ centers σ.Q₀, ep p * (σ.Gint3 p - σ.mainD3 p.1)) +
      (N σ.h σ.m : ℂ) * (∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f3 θ) := by
    have hN' : (N σ.h σ.m : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [σ.decomp3 hb, mul_add, mul_sum]
    congr 1
    have h1 : ∀ p ∈ centers σ.Q₀, (N σ.h σ.m : ℂ) * ∫ θ in σ.arc p, σ.f3 θ =
        ep p * σ.mainD3 p.1 + ep p * (σ.Gint3 p - σ.mainD3 p.1) := by
      intro p _
      rw [σ.arc_integral3 hb h3]
      simp only [ep, Gint3]
      field_simp; ring
    rw [sum_congr rfl h1, sum_add_distrib]
    congr 1
    unfold centers; rw [sum_sigma]
    have h2 : ∀ d ∈ Icc 1 σ.Q₀, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d),
        ep ⟨d, a⟩ * σ.mainD3 d = ram σ.m d * σ.mainD3 d := by
      intro d _; rw [← sum_mul]; rfl
    rw [sum_congr rfl h2]
    unfold mainD3
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hTQ⟩, h2⟩
  have hre : N σ.h σ.m * (∫ θ in (0 : ℝ)..1, σ.f3 θ).re =
      ((N σ.h σ.m : ℂ) * (∫ θ in (0 : ℝ)..1, σ.f3 θ)).re := by
    rw [Complex.re_ofReal_mul]
  have b1 := σ.main_sum3 hb hi
  set δ := 2 * (1 - ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2) with hδ
  set Y : (Σ _ : ℕ, ℕ) → ℝ := fun p =>
    (∫ u in -(σ.Tc / p.1 - 1)..(σ.Tc / p.1 - 1), ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2) +
      ∫ u in -(σ.Tc / p.1 - 1)..(σ.Tc / p.1 - 1),
        ‖σ.withFull.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2
  have hδ0 : 0 ≤ δ := by
    have h1 : (σ.Ω.card : ℝ) ≤ σ.Ωf.card := by exact_mod_cast card_le_card σ.Ω_sub_Ωf
    have h0 : (0 : ℝ) ≤ σ.Ω.card := Nat.cast_nonneg _
    have : ((σ.Ω.card : ℝ) / σ.Ωf.card) ≤ 1 := div_le_one_of_le₀ h1 (Nat.cast_nonneg _)
    have : ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) this
    simp only [hδ]; linarith
  have Eg := σ.energy_lowT hb σ.Q₀ σ.Tn rfl rfl
  have Ef := σ.withFull.energy_lowT σ.withFull.basic σ.Q₀ σ.Tn rfl rfl
  have eτ : σ.withFull.τ = σ.τ := rfl
  have er : σ.withFull.r' = σ.r' := rfl
  have eT : σ.withFull.Tc = σ.Tc := rfl
  have eN : N σ.withFull.h σ.withFull.m = N σ.h σ.m := rfl
  rw [eτ, er, eT, eN] at Ef
  have hYsum : ∑ p ∈ centers σ.Q₀, (if p.1 ≤ σ.Tn then δ * (3 / 2) * Y p else 0) ≤
      δ * (3 / 2) * (2 * (((σ.τ : ℝ) + 1) * (27 / 0.98 * (324 * σ.r')))) := by
    rw [← sum_filter, ← mul_sum]
    gcongr
    simp only [Y]
    rw [sum_add_distrib]
    linarith
  have hsplit : ∀ p : Σ _ : ℕ, ℕ, (if p.1 ≤ σ.Tn then 2 * (75 * 2 ^ 10 * σ.Tc /
      (σ.D0 * (p.1 : ℝ) ^ 2)) + δ * (3 / 2) * Y p else 0) =
      (if p.1 ≤ σ.Tn then 2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (p.1 : ℝ) ^ 2)) else 0) +
      (if p.1 ≤ σ.Tn then δ * (3 / 2) * Y p else 0) := by
    intro p; split_ifs <;> simp
  have b2 : ‖∑ p ∈ centers σ.Q₀, ep p * (σ.Gint3 p - σ.mainD3 p.1)‖ ≤
      2 ^ (-13 : ℝ) + 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 +
        δ * (3 / 2) * (2 * (((σ.τ : ℝ) + 1) * (27 / 0.98 * (324 * σ.r')))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ centers σ.Q₀, ‖ep p * (σ.Gint3 p - σ.mainD3 p.1)‖
        = ∑ p ∈ centers σ.Q₀, ‖σ.Gint3 p - σ.mainD3 p.1‖ := by
          refine sum_congr rfl fun p _ => ?_
          rw [norm_mul]; simp [ep, norm_e]
      _ ≤ ∑ p ∈ centers σ.Q₀, (‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m),
            σ.G3 (p.2 : ℤ) p.1 u) - ∫ u in -σ.ℓc p.1..σ.ℓc p.1, σ.G3 (p.2 : ℤ) p.1 u‖ +
          ((if p.1 ≤ σ.Tn then 2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * (p.1 : ℝ) ^ 2)) else 0) +
          (if p.1 ≤ σ.Tn then δ * (3 / 2) * Y p else 0))) := by
          refine sum_le_sum fun p hp => ?_
          rw [← hsplit p]
          exact σ.arc_errG hb hi hp
      _ = _ := by rw [sum_add_distrib, sum_add_distrib]; ring
      _ ≤ 2 ^ (-13 : ℝ) + 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 +
            δ * (3 / 2) * (2 * (((σ.τ : ℝ) + 1) * (27 / 0.98 * (324 * σ.r')))) :=
          add_le_add (add_le_add ((σ.tail_total hb hd3).trans (σ.tail_sum hb)) (σ.repl_sum hb))
            hYsum
  have b3 : ‖(N σ.h σ.m : ℂ) * (∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f3 θ)‖ ≤
      2 ^ (-100 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le]
    exact (σ.off_bound3 hb ho).trans (σ.off_small hb)
  -- the numbers
  have hT2 := σ.Tc_sq hb
  have hD0 := σ.atoms_D0_pos hb
  have hTc := σ.Tc_ge hb
  have hTc0 := σ.Tc_pos
  have n1 : 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 ≤ 150 * 2 ^ 10 / 2 ^ 40 := by
    rw [div_le_div_iff₀ hD0 (by norm_num), mul_assoc _ (σ.Tc ^ 2)]
    exact mul_le_mul_of_nonneg_left hT2 (by positivity)
  have n2 : (σ.Tn : ℝ) * (64 / σ.Tc ^ 2) ≤ 64 / 2 ^ 325 := by
    rw [← σ.Tc_eq, show σ.Tc * (64 / σ.Tc ^ 2) = 64 / σ.Tc by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hTc
  have n3 : (2 : ℝ) ^ (-13 : ℝ) = 1 / 8192 := by
    rw [rpow_neg (by norm_num)]; norm_num
  have n4 : (2 : ℝ) ^ (-100 : ℝ) ≤ 1 / 8192 := by
    rw [rpow_neg (by norm_num)]; norm_num
  have num : (0 : ℝ) < 1 / 4 * (0.06 : ℝ) ^ 2 - 64 / 2 ^ 325 -
      (1 / 8192 + 150 * 2 ^ 10 / 2 ^ 40) - 1 / 8192 / 2 ^ 80 := by norm_num
  have n4' : (2 : ℝ) ^ (-100 : ℝ) ≤ 1 / 8192 / 2 ^ 80 := by
    rw [rpow_neg (by norm_num)]; norm_num
  have r2 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans b2)
  have r3 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans b3)
  have hpos : 0 < N σ.h σ.m * (∫ θ in (0 : ℝ)..1, σ.f3 θ).re := by
    rw [hre, hdec, Complex.add_re, Complex.add_re]
    rw [n3] at r2
    have hsum := add_le_add (add_le_add b1 r2) r3
    -- the good-filler term
    have hr690 : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
    have hτr : (σ.τ : ℝ) + 1 ≤ σ.r' := by
      have h1 : σ.τ ≤ σ.r' / 2 := Nat.sub_le _ _
      have h2 := hb.r_ge
      have : σ.τ + 1 ≤ σ.r' := by omega
      exact_mod_cast this
    have hX : δ * (3 / 2) * (2 * (((σ.τ : ℝ) + 1) * (27 / 0.98 * (324 * σ.r')))) ≤ 1 / 2 ^ 20 := by
      have hr0 : (0 : ℝ) ≤ σ.r' := by linarith
      have hc : (0 : ℝ) ≤ 3 * (27 / 0.98 * 324) := by norm_num
      have e1 : δ * (3 / 2) * (2 * (((σ.τ : ℝ) + 1) * (27 / 0.98 * (324 * σ.r')))) =
          (3 * (27 / 0.98 * 324)) * (δ * (((σ.τ : ℝ) + 1) * σ.r')) := by ring
      have h1 : δ * (((σ.τ : ℝ) + 1) * σ.r') ≤ δ * (σ.r' : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hδ0
        rw [sq]; exact mul_le_mul_of_nonneg_right hτr hr0
      have h2 : δ * (σ.r' : ℝ) ^ 2 ≤ 1 / (σ.r' : ℝ) ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        calc δ * (σ.r' : ℝ) ^ 2 * (σ.r' : ℝ) ^ 4 = δ * (σ.r' : ℝ) ^ 6 := by ring
          _ ≤ 1 := hgood
      have h3 : 1 / (σ.r' : ℝ) ^ 4 ≤ 1 / 690 ^ 4 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hr690 4)
      have h5 : (3 * (27 / 0.98 * 324) : ℝ) * (1 / 690 ^ 4) ≤ 1 / 2 ^ 20 := by norm_num
      rw [e1]
      exact (mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hc).trans h5
    have hlow : 0 < (1 / 4 * (0.06 : ℝ) ^ 2 - σ.Tn * (64 / σ.Tc ^ 2)) +
        -(1 / 8192 + 150 * 2 ^ 10 * σ.Tc ^ 2 / σ.D0 +
          δ * (3 / 2) * (2 * (((σ.τ : ℝ) + 1) * (27 / 0.98 * (324 * σ.r'))))) +
        -(2 : ℝ) ^ (-100 : ℝ) := by
      have hn : (0 : ℝ) < 1 / 4 * (0.06 : ℝ) ^ 2 - 64 / 2 ^ 325 -
          (1 / 8192 + 150 * 2 ^ 10 / 2 ^ 40 + 1 / 2 ^ 20) - 1 / 8192 / 2 ^ 80 := by norm_num
      rw [← sub_eq_add_neg, ← sub_eq_add_neg]
      exact hn.trans_le (sub_le_sub (sub_le_sub (sub_le_sub_left n2 _)
        (add_le_add (add_le_add le_rfl n1) hX)) n4')
    exact lt_of_lt_of_le hlow hsum
  exact pos_of_mul_pos_right hpos hN.le

end Setup
end Young.Filler
