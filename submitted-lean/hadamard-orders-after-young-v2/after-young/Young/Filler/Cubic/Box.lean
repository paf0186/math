/- Source: claude-six-products, Young/Three/Box.lean. -/
import Young.Filler.Cubic.Energy
import Young.Three.Count
import Young.Three.Overlap

/-!
# three.tex (6): the energy of `U` on a box of arcs

For centers `a/d` with `D ≤ d < 2D` and `|u| ≤ L`, with the head `B` of `l` primes
chosen so that `L D^2 ≤ B_* = D0^2 b^l`:

`Σ ∫ |U|^2 du ≤ E[(W,d)] · 27 M · (B_*/.98) ∫|f|^2`,

where `E[(W,d)] ≤ ((m+1)·404t(J+1))^J` and `M ≤ (m+1)^J` count divisors below `2D`,
and `2D ≤ P0^(J+1)`.
-/

open Real Finset MeasureTheory

namespace Young.Filler
namespace Setup
variable (σ : Setup)

theorem fh_periodic (l : ℕ) : Function.Periodic (σ.fh l) 1 := by
  intro x
  unfold fh
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [add_mul, one_mul, e_add,
    show ((σ.β y : ℕ) : ℝ) = (((σ.β y : ℕ) : ℤ) : ℝ) by push_cast; rfl, e_int, mul_one]

theorem continuous_fh (l : ℕ) : Continuous (σ.fh l) := by
  unfold fh
  refine Continuous.div_const ?_ _
  exact continuous_finsetSum _ fun y _ => continuous_e.comp (by fun_prop)

theorem U_avg {l m : ℕ} (h : l + m = σ.k + σ.k) (θ : ℝ) :
    σ.U θ = (∑ z : σ.Tail m, σ.fh l (σ.wt z * θ)) / (Fintype.card (σ.Tail m) : ℂ) := by
  rw [σ.U_split h θ]
  unfold fh
  rw [← Finset.sum_div, div_div, sum_comm]
  push_cast
  refine congrArg (fun z : Complex => z / _) ?_
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  apply congrArg e; ring

theorem norm_avg_sq_le {Z : Type*} [Fintype Z] [Nonempty Z] (F : Z → ℂ) (w : Z → ℝ)
    (hw : ∀ z, 0 < w z) :
    ‖(∑ z, F z) / (Fintype.card Z : ℂ)‖ ^ 2 ≤
      ((∑ z, w z) / Fintype.card Z) * ((∑ z, ‖F z‖ ^ 2 / w z) / Fintype.card Z) := by
  have hn : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have h1 : ‖∑ z, F z‖ ≤ ∑ z, ‖F z‖ := norm_sum_le _ _
  have h2 := sq_sum_div_le_sum_sq_div univ (fun z => ‖F z‖) (fun z _ => hw z)
  have hW : 0 < ∑ z, w z := sum_pos (fun z _ => hw z) univ_nonempty
  rw [norm_div, Complex.norm_natCast, div_pow]
  calc ‖∑ z, F z‖ ^ 2 / (Fintype.card Z : ℝ) ^ 2
      ≤ (∑ z, ‖F z‖) ^ 2 / (Fintype.card Z : ℝ) ^ 2 := by gcongr
    _ = ((∑ z, ‖F z‖) ^ 2 / ∑ z, w z) * (∑ z, w z) / (Fintype.card Z : ℝ) ^ 2 := by
        field_simp
    _ ≤ (∑ z, ‖F z‖ ^ 2 / w z) * (∑ z, w z) / (Fintype.card Z : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

theorem card_PP_pos (hb : σ.Basic) : 0 < Fintype.card σ.PP := by
  rw [Fintype.card_coe]; exact σ.card_P_pos hb

instance tail_nonempty (m : ℕ) [h : Nonempty σ.PP] : Nonempty (σ.Tail m) :=
  ⟨fun _ => h.some⟩

theorem nonempty_PP (hb : σ.Basic) : Nonempty σ.PP := by
  obtain ⟨p, hp⟩ := hb.P_nonempty; exact ⟨⟨p, hp⟩⟩

/-- Primes of `P` dividing `d`, if `d < P0^(J+1)`: at most `J`. -/
theorem card_P_dvd (hb : σ.Basic) {d J : ℕ} (hd : 1 ≤ d) (hdJ : d < P0 σ.h σ.m ^ (J + 1)) :
    (σ.P.filter (· ∣ d)).card ≤ J := by
  have hdvd : ∏ p ∈ σ.P.filter (· ∣ d), p ∣ d := Finset.prod_primes_dvd d
    (fun p hp => (σ.prime p (mem_filter.1 hp).1).prime) (fun p hp => (mem_filter.1 hp).2)
  exact Three.card_le_of_prod_lt _ id (fun p hp => σ.gt p (mem_filter.1 hp).1)
    (Nat.le_of_dvd (by omega) hdvd) hdJ

/-- The mean of `(W,d)` over tails. -/
theorem gcd_mean (hb : σ.Basic) {m J d : ℕ} (hd : 1 ≤ d)
    (hdJ : d < P0 σ.h σ.m ^ (J + 1)) :
    (∑ z : σ.Tail m, (Nat.gcd (σ.wt z) d : ℝ)) / Fintype.card (σ.Tail m) ≤
      ((m + 1) * (404 * t σ.h σ.m * (J + 1))) ^ J := by
  classical
  have := σ.nonempty_PP hb
  set φ : σ.PP → ℝ := fun p => if (p : ℕ) ∣ d then ((p : ℕ) : ℝ) else 0
  have hφ0 : ∀ p, 0 ≤ φ p := fun p => by simp only [φ]; split_ifs <;> positivity
  -- pointwise
  have hpt : ∀ z : σ.Tail m, (Nat.gcd (σ.wt z) d : ℝ) ≤
      ∑ S ∈ Three.small m J, ∏ i ∈ S, φ (z i) := by
    intro z
    obtain ⟨S, -, hS⟩ := Three.dvd_prod_primes (fun i => ((z i : σ.PP) : ℕ))
      (fun i => σ.prime _ (z i).2) univ (Nat.gcd (σ.wt z) d) (Nat.gcd_dvd_left _ _)
    have hSd : ∏ i ∈ S, ((z i : σ.PP) : ℕ) ∣ d := hS ▸ Nat.gcd_dvd_right _ _
    have hcard : S.card ≤ J := Three.card_le_of_prod_lt S (fun i => ((z i : σ.PP) : ℕ))
      (fun i _ => σ.gt _ (z i).2) (Nat.le_of_dvd (by omega) hSd) hdJ
    have hmem : S ∈ Three.small m J := by simp [Three.small, hcard]
    have hterm : ∏ i ∈ S, φ (z i) = (Nat.gcd (σ.wt z) d : ℝ) := by
      rw [hS]; push_cast
      refine prod_congr rfl fun i hi => ?_
      simp only [φ]
      rw [if_pos ((Finset.dvd_prod_of_mem _ hi).trans hSd)]
    rw [← hterm]
    exact single_le_sum (f := fun S => ∏ i ∈ S, φ (z i)) (fun S _ => prod_nonneg fun i _ => hφ0 _) hmem
  -- the mean of one product
  set Φ := ∑ p : σ.PP, φ p
  have hcPP : (0 : ℝ) < Fintype.card σ.PP := by exact_mod_cast σ.card_PP_pos hb
  have hT : (Fintype.card (σ.Tail m) : ℝ) = (Fintype.card σ.PP : ℝ) ^ m := by
    simp [Fintype.card_pi]
  have hmean : ∀ S : Finset (Fin m),
      (∑ z : σ.Tail m, ∏ i ∈ S, φ (z i)) / Fintype.card (σ.Tail m) =
        (Φ / Fintype.card σ.PP) ^ S.card := by
    intro S
    have e1 : ∀ z : σ.Tail m, ∏ i ∈ S, φ (z i) = ∏ i, (if i ∈ S then φ (z i) else 1) :=
      fun z => (Fintype.prod_ite_mem S _).symm
    simp_rw [e1]
    rw [← Fintype.prod_sum (fun i (p : σ.PP) => if i ∈ S then φ p else 1), hT]
    have e2 : ∀ i : Fin m, ∑ p : σ.PP, (if i ∈ S then φ p else 1) =
        (if i ∈ S then Φ else (Fintype.card σ.PP : ℝ)) := by
      intro i; split_ifs <;> simp [Φ]
    simp_rw [e2]
    rw [show (Fintype.card σ.PP : ℝ) ^ m = ∏ _i : Fin m, (Fintype.card σ.PP : ℝ) by simp,
      ← prod_div_distrib]
    rw [show (∏ i : Fin m, (if i ∈ S then Φ else (Fintype.card σ.PP : ℝ)) / Fintype.card σ.PP) =
        ∏ i : Fin m, (if i ∈ S then Φ / Fintype.card σ.PP else 1) by
      refine prod_congr rfl fun i _ => ?_
      split_ifs
      · rfl
      · exact div_self hcPP.ne']
    rw [Fintype.prod_ite_mem, prod_const]
  -- the ratio `Φ/|P|`
  have hΦ : Φ / Fintype.card σ.PP ≤ 404 * t σ.h σ.m * (J + 1) := by
    have ht := σ.atoms_t_pos hb
    have hcard := σ.card_P_dvd hb hd hdJ
    have e2 : Φ = ∑ p ∈ σ.P.filter (· ∣ d), (p : ℝ) := by
      simp only [Φ, φ]
      rw [Finset.sum_coe_sort σ.P (fun p => if p ∣ d then (p : ℝ) else 0), sum_filter]
    have hb2 : (σ.b : ℝ) ≤ 2 * P0 σ.h σ.m := by exact_mod_cast σ.b_le
    have e3 : Φ ≤ J * (2 * P0 σ.h σ.m) := by
      rw [e2]
      calc ∑ p ∈ σ.P.filter (· ∣ d), (p : ℝ) ≤ ∑ _p ∈ σ.P.filter (· ∣ d), (2 * P0 σ.h σ.m : ℝ) :=
            sum_le_sum fun p hp => (by exact_mod_cast σ.le p (mem_filter.1 hp).1 : (p : ℝ) ≤ σ.b).trans hb2
        _ = (σ.P.filter (· ∣ d)).card * (2 * P0 σ.h σ.m : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ J * (2 * P0 σ.h σ.m) := by gcongr
    have hPc : (P0 σ.h σ.m : ℝ) / (202 * t σ.h σ.m) ≤ (Fintype.card σ.PP : ℝ) := by
      rw [Fintype.card_coe]; exact σ.card
    have hP0 : (0 : ℝ) < P0 σ.h σ.m := by exact_mod_cast σ.P0_pos
    rw [div_le_iff₀ hcPP]
    calc Φ ≤ J * (2 * P0 σ.h σ.m) := e3
      _ = 404 * t σ.h σ.m * J * ((P0 σ.h σ.m : ℝ) / (202 * t σ.h σ.m)) := by
          field_simp; ring
      _ ≤ 404 * t σ.h σ.m * (J + 1) * Fintype.card σ.PP := by
          have : (0 : ℝ) ≤ (P0 σ.h σ.m : ℝ) / (202 * t σ.h σ.m) := by positivity
          gcongr
          · linarith
  have hK1 : (1 : ℝ) ≤ 404 * t σ.h σ.m * (J + 1) := by
    have := hb.t_gt; have : (0 : ℝ) ≤ J := Nat.cast_nonneg _; nlinarith
  have hΦ0 : 0 ≤ Φ / Fintype.card σ.PP := div_nonneg (sum_nonneg fun p _ => hφ0 p) hcPP.le
  calc (∑ z : σ.Tail m, (Nat.gcd (σ.wt z) d : ℝ)) / Fintype.card (σ.Tail m)
      ≤ (∑ z : σ.Tail m, ∑ S ∈ Three.small m J, ∏ i ∈ S, φ (z i)) /
          Fintype.card (σ.Tail m) := by
        gcongr with z; exact hpt z
    _ = ∑ S ∈ Three.small m J, (Φ / Fintype.card σ.PP) ^ S.card := by
        rw [sum_comm, sum_div]
        exact sum_congr rfl fun S _ => hmean S
    _ ≤ ∑ _S ∈ Three.small m J, (404 * t σ.h σ.m * (J + 1)) ^ J := by
        refine sum_le_sum fun S hS => ?_
        have hS' : S.card ≤ J := by simpa [Three.small] using hS
        calc (Φ / Fintype.card σ.PP) ^ S.card ≤ (404 * t σ.h σ.m * (J + 1)) ^ S.card :=
              pow_le_pow_left₀ hΦ0 hΦ _
          _ ≤ (404 * t σ.h σ.m * (J + 1)) ^ J := pow_le_pow_right₀ hK1 hS'
    _ = (Three.small m J).card * (404 * t σ.h σ.m * (J + 1)) ^ J := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ J * (404 * t σ.h σ.m * (J + 1)) ^ J := by
        gcongr; exact_mod_cast Three.card_small m J
    _ = _ := by rw [← mul_pow]; norm_num

/-- Divisors of a tail product below `2D ≤ P0^(J+1)`: at most `(m+1)^J`. -/
theorem divisors_small {m J D : ℕ} (z : σ.Tail m) (hDJ : 2 * D ≤ P0 σ.h σ.m ^ (J + 1)) :
    ((σ.wt z).divisors.filter (· < 2 * D)).card ≤ (m + 1) ^ J := by
  classical
  refine le_trans (card_le_card_of_surjOn (fun S => ∏ i ∈ S, ((z i : σ.PP) : ℕ)) ?_)
    (Three.card_small m J)
  intro g hg
  rw [mem_coe, mem_filter, Nat.mem_divisors] at hg
  obtain ⟨S, -, hS⟩ := Three.dvd_prod_primes (fun i => ((z i : σ.PP) : ℕ))
    (fun i => σ.prime _ (z i).2) univ g hg.1.1
  have hcard : S.card ≤ J := Three.card_le_of_prod_lt S (fun i => ((z i : σ.PP) : ℕ))
    (fun i _ => σ.gt _ (z i).2) (le_of_eq hS.symm) (by omega)
  exact ⟨S, by simp [Three.small, hcard], hS.symm⟩

theorem wt_pos {m : ℕ} (z : σ.Tail m) : 0 < σ.wt z :=
  prod_pos fun i _ => σ.P_pos (z i).2

theorem wt_le {m : ℕ} (z : σ.Tail m) : (σ.wt z : ℝ) ≤ (σ.b : ℝ) ^ m := by
  unfold wt; push_cast
  calc ∏ i, ((z i : ℕ) : ℝ) ≤ ∏ _i : Fin m, (σ.b : ℝ) :=
        prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by exact_mod_cast σ.le _ (z i).2)
    _ = (σ.b : ℝ) ^ m := by simp

theorem wt_ge (hb : σ.Basic) {m : ℕ} (hm : m ≤ σ.k + σ.k) (z : σ.Tail m) :
    0.98 * (σ.b : ℝ) ^ m ≤ σ.wt z := by
  have ht := σ.atoms_t_pos hb
  set ε : ℝ := σ.r' / (100 * t σ.h σ.m)
  have hε0 : 0 ≤ ε := by positivity
  have hmε : (m : ℝ) * ε ≤ 0.02 := by
    have hkr := hb.kr_le
    have : (m : ℝ) ≤ 2 * σ.k := by exact_mod_cast (show m ≤ 2 * σ.k by omega)
    calc (m : ℝ) * ε ≤ 2 * σ.k * ε := by gcongr
      _ = 2 * (σ.k * σ.r') / (100 * t σ.h σ.m) := by simp only [ε]; ring
      _ ≤ 2 * t σ.h σ.m / (100 * t σ.h σ.m) := by gcongr
      _ = 0.02 := by field_simp; norm_num
  have hlow : ∀ i, (σ.b : ℝ) * (1 - ε) ≤ ((z i : ℕ) : ℝ) := fun i => σ.lower _ (z i).2
  have hε1 : ε ≤ 1 := by
    have hk : (1 : ℝ) ≤ σ.k := by exact_mod_cast hb.k_pos
    have hrt : (σ.r' : ℝ) ≤ t σ.h σ.m := by nlinarith [hb.kr_le, σ.r_pos hb]
    simp only [ε]; rw [div_le_one (by positivity)]; linarith
  have hbern : 1 - m * ε ≤ (1 - ε) ^ m := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) m
    simpa [sub_eq_add_neg, mul_neg] using this
  unfold wt; push_cast
  calc 0.98 * (σ.b : ℝ) ^ m ≤ (σ.b : ℝ) ^ m * (1 - ε) ^ m := by
        have : (0 : ℝ) ≤ (σ.b : ℝ) ^ m := by positivity
        nlinarith
    _ = ∏ _i : Fin m, (σ.b : ℝ) * (1 - ε) := by rw [prod_const, card_univ, Fintype.card_fin,
          mul_pow]
    _ ≤ ∏ i, ((z i : ℕ) : ℝ) := prod_le_prod₀ (fun i _ => by
          have : 0 ≤ 1 - ε := by linarith
          positivity) (fun i _ => hlow i)

theorem N_split (hb : σ.Basic) {l m : ℕ} (hlm : l + m = σ.k + σ.k) :
    N σ.h σ.m = σ.D0 ^ 2 * (σ.b : ℝ) ^ l * (σ.b : ℝ) ^ m := by
  rw [hb.N_eq, σ.X_eq_D0 hb, mul_assoc, ← pow_add, hlm, mul_pow, ← pow_mul, ← two_mul, mul_comm 2]

/-- three.tex (6): the energy of `U` on the arcs of a box. -/
theorem box (hb : σ.Basic) {l m J D : ℕ} (hlm : l + m = σ.k + σ.k) (hD : 1 ≤ D)
    (hDJ : 2 * D ≤ P0 σ.h σ.m ^ (J + 1)) {L : ℝ} (hL : 0 ≤ L)
    (hrad : L * D ^ 2 ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ l) :
    ∑ c ∈ Three.boxCenters D, ∫ u in -L..L, ‖σ.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)‖ ^ 2 ≤
      ((m + 1) * (404 * t σ.h σ.m * (J + 1))) ^ J * (27 * (m + 1) ^ J / 0.98) *
        (162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ l) := by
  classical
  have := σ.nonempty_PP hb
  set n : ℝ := (Fintype.card (σ.Tail m) : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  set G : ℝ := ((m + 1) * (404 * t σ.h σ.m * (J + 1))) ^ J
  have hG0 : 0 ≤ G := by have := σ.atoms_t_pos hb; positivity
  set φ : ℝ → ℝ := fun x => ‖σ.fh l x‖ ^ 2
  have hφc : Continuous φ := (σ.continuous_fh l).norm.pow 2
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by positivity
  have hφp : Function.Periodic φ 1 := fun x => by simp only [φ, σ.fh_periodic l x]
  have hNs := σ.N_split hb hlm
  have hD0 := σ.atoms_D0_pos hb
  have hbpos : (0 : ℝ) < σ.b := by exact_mod_cast σ.atoms_b_pos hb
  have hN : 0 < N σ.h σ.m := by rw [hNs]; positivity
  set θ : (Σ _ : ℕ, ℕ) → ℝ → ℝ := fun c u => (c.2 : ℝ) / c.1 + u / N σ.h σ.m
  set g : σ.Tail m → (Σ _ : ℕ, ℕ) → ℝ := fun z c => (Nat.gcd (σ.wt z) c.1 : ℝ)
  have hc1 : ∀ c ∈ Three.boxCenters D, 1 ≤ c.1 ∧ c.1 < P0 σ.h σ.m ^ (J + 1) := by
    intro c hc
    simp only [Three.boxCenters, mem_sigma, mem_Ico] at hc
    omega
  have hg0 : ∀ c ∈ Three.boxCenters D, ∀ z, 0 < g z c := by
    intro c hc z
    simp only [g]; exact_mod_cast Nat.gcd_pos_of_pos_right _ (by have := (hc1 c hc).1; omega)
  -- pointwise: weighted Cauchy-Schwarz and the mean of the gcd
  have hpt : ∀ c ∈ Three.boxCenters D, ∀ u,
      ‖σ.U (θ c u)‖ ^ 2 ≤ ∑ z : σ.Tail m, (G / n * (1 / g z c)) * φ (σ.wt z * θ c u) := by
    intro c hc u
    rw [σ.U_avg hlm]
    refine (norm_avg_sq_le _ (fun z => g z c) (fun z => hg0 c hc z)).trans ?_
    have hm := σ.gcd_mean hb (m := m) (hc1 c hc).1 (hc1 c hc).2
    have hS0 : 0 ≤ (∑ z : σ.Tail m, ‖σ.fh l (σ.wt z * θ c u)‖ ^ 2 / g z c) /
        Fintype.card (σ.Tail m) :=
      div_nonneg (sum_nonneg fun z _ => div_nonneg (by positivity) (hg0 c hc z).le) hn.le
    calc _ ≤ G * ((∑ z : σ.Tail m, ‖σ.fh l (σ.wt z * θ c u)‖ ^ 2 / g z c) /
          Fintype.card (σ.Tail m)) := mul_le_mul_of_nonneg_right hm hS0
      _ = _ := by
          rw [mul_div_assoc', mul_sum, sum_div]
          refine sum_congr rfl fun z _ => ?_
          simp only [φ, n]; field_simp
  -- integrate in `u`
  have hθ : ∀ c, Continuous (θ c) := fun c => by simp only [θ]; fun_prop
  have hcU : ∀ c, Continuous fun u => ‖σ.U (θ c u)‖ ^ 2 := fun c =>
    (σ.continuous_U.comp (by fun_prop)).norm.pow 2
  have hcR : ∀ c, Continuous fun u =>
      ∑ z : σ.Tail m, (G / n * (1 / g z c)) * φ (σ.wt z * θ c u) := fun c =>
    continuous_finsetSum _ fun z _ => continuous_const.mul (hφc.comp
      (continuous_const.mul (hθ c)))
  have hint : ∀ c ∈ Three.boxCenters D, ∫ u in -L..L, ‖σ.U (θ c u)‖ ^ 2 ≤
      ∑ z : σ.Tail m, (G / n) * ((1 / g z c) * ∫ u in -L..L, φ (σ.wt z * θ c u)) := by
    intro c hc
    refine (intervalIntegral.integral_mono_on (by linarith) ((hcU c).intervalIntegrable _ _)
      ((hcR c).intervalIntegrable _ _) fun u _ => hpt c hc u).trans (le_of_eq ?_)
    have hθc := hθ c
    rw [intervalIntegral.integral_finsetSum
      (f := fun z u => G / n * (1 / g z c) * φ ((σ.wt z : ℝ) * θ c u))
      (fun z _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine sum_congr rfl fun z _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  -- the change of variables for each tail
  have hz : ∀ z : σ.Tail m, ∑ c ∈ Three.boxCenters D,
      (1 / g z c) * ∫ u in -L..L, φ (σ.wt z * θ c u) ≤
        27 * (m + 1) ^ J * (σ.D0 ^ 2 * (σ.b : ℝ) ^ l / 0.98) * ∫ x in (0 : ℝ)..1, φ x := by
    intro z
    have hW1 : 1 ≤ σ.wt z := σ.wt_pos z
    have hWle := σ.wt_le z
    have hWge := σ.wt_ge hb (m := m) (by omega) z
    have hW0 : (0 : ℝ) < σ.wt z := by exact_mod_cast σ.wt_pos z
    have hrad' : (σ.wt z : ℝ) * L / N σ.h σ.m * D ^ 2 ≤ 1 := by
      rw [hNs, div_mul_eq_mul_div, div_le_one (by positivity)]
      calc (σ.wt z : ℝ) * L * D ^ 2 = σ.wt z * (L * D ^ 2) := by ring
        _ ≤ (σ.b : ℝ) ^ m * (σ.D0 ^ 2 * (σ.b : ℝ) ^ l) := by gcongr
        _ = _ := by ring
    have hov := Three.overlap φ hφc hφ0 hφp (σ.wt z) D hW1 hD L (N σ.h σ.m) hL hN hrad'
    have hM := σ.divisors_small z hDJ
    have hI0 : 0 ≤ ∫ x in (0 : ℝ)..1, φ x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ => hφ0 x
    have hNW : N σ.h σ.m / σ.wt z ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ l / 0.98 := by
      rw [div_le_div_iff₀ hW0 (by norm_num), hNs]
      have : 0 ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ l := by positivity
      nlinarith
    calc _ ≤ 27 * (((σ.wt z).divisors.filter (· < 2 * D)).card : ℝ) *
          (N σ.h σ.m / σ.wt z) * ∫ x in (0 : ℝ)..1, φ x := hov
      _ ≤ 27 * ((m + 1 : ℕ) : ℝ) ^ J * (σ.D0 ^ 2 * (σ.b : ℝ) ^ l / 0.98) *
          ∫ x in (0 : ℝ)..1, φ x := by
          gcongr
          exact_mod_cast hM
      _ = _ := by push_cast; ring
  have hen := σ.energy5 hb (l := l) (by omega)
  calc ∑ c ∈ Three.boxCenters D, ∫ u in -L..L, ‖σ.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)‖ ^ 2
      = ∑ c ∈ Three.boxCenters D, ∫ u in -L..L, ‖σ.U (θ c u)‖ ^ 2 := rfl
    _ ≤ ∑ c ∈ Three.boxCenters D, ∑ z : σ.Tail m,
          (G / n) * ((1 / g z c) * ∫ u in -L..L, φ (σ.wt z * θ c u)) := sum_le_sum hint
    _ = (G / n) * ∑ z : σ.Tail m, ∑ c ∈ Three.boxCenters D,
          (1 / g z c) * ∫ u in -L..L, φ (σ.wt z * θ c u) := by
        rw [sum_comm, mul_sum]; simp_rw [mul_sum]
    _ ≤ (G / n) * ∑ _z : σ.Tail m,
          27 * (m + 1) ^ J * (σ.D0 ^ 2 * (σ.b : ℝ) ^ l / 0.98) * ∫ x in (0 : ℝ)..1, φ x := by
        gcongr with z; exact hz z
    _ = G * (27 * (m + 1) ^ J / 0.98) *
          (σ.D0 ^ 2 * (σ.b : ℝ) ^ l * ∫ x in (0 : ℝ)..1, ‖σ.fh l x‖ ^ 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [n, φ]
        field_simp
    _ ≤ G * (27 * (m + 1) ^ J / 0.98) *
          (162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ l) := by
        gcongr

end Setup
end Young.Filler
