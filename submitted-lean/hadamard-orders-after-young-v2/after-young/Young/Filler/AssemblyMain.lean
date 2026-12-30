/- Source: claude-six-products, Young/Six/AssemblyMain.lean. -/
import Young.Filler.Assembly

/-!
# Assembly, part two: arcs, Ramanujan sums and the final inequality
-/

open Real Finset MeasureTheory Filter Topology

namespace Young.Filler

theorem conj_e_neg (x : ℝ) : (starRingEnd ℂ) (e (-x)) = e x := by
  rw [e_neg, Complex.conj_conj]

/-- Ramanujan sum `c_d(m)`, centers `a/d` with `0 ≤ a < d`, `(a,d) = 1`. -/
noncomputable def ram (m d : ℕ) : ℂ :=
  ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d), e (-((a : ℝ) * m / d))

theorem ram_one (m : ℕ) : ram m 1 = 1 := by
  unfold ram
  rw [show (range 1).filter (fun a => Nat.Coprime a 1) = {0} by ext a; simp]
  simp [e]

theorem ram_conj (m d : ℕ) : (starRingEnd ℂ) (ram m d) = ram m d := by
  unfold ram
  rw [map_sum]
  simp_rw [conj_e_neg]
  refine Finset.sum_nbij' (fun a => (d - a) % d) (fun a => (d - a) % d) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simpa [Nat.mod_self] using ha.2
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact (Nat.coprime_self_sub_left ha.1.le).mpr ha.2
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simpa [Nat.mod_self] using ha.2
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact (Nat.coprime_self_sub_left ha.1.le).mpr ha.2
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp [Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show d - a < d by omega), Nat.mod_eq_of_lt (show d - (d - a) < d by omega)]
      omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp [Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show d - a < d by omega), Nat.mod_eq_of_lt (show d - (d - a) < d by omega)]
      omega
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp [Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show d - a < d by omega)]
      have hd : (d : ℝ) ≠ 0 := by have : 0 < d := by omega
                                  positivity
      rw [Nat.cast_sub ha.1.le,
        show -(((d : ℝ) - a) * m / d) = (a * m / d : ℝ) + ((-(m : ℤ) : ℤ) : ℝ) by
          push_cast; field_simp; ring,
        e_add, e_int, mul_one]

theorem ram_im (m d : ℕ) : (ram m d).im = 0 :=
  Complex.conj_eq_iff_im.mp (ram_conj m d)

theorem norm_ram_le (m d : ℕ) : ‖ram m d‖ ≤ d := by
  unfold ram
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_filter_le _ _).trans (card_range d).le

/-- Every fraction `a/d` with `d ≥ 1` equals a reduced one with denominator at most `d`. -/
theorem reduce_frac (a : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (a' : ℤ) (d' : ℕ), 1 ≤ d' ∧ d' ≤ d ∧ Nat.Coprime a'.natAbs d' ∧
      ((a' : ℝ) / d' = (a : ℝ) / d) := by
  set q : ℚ := (a : ℚ) / (d : ℚ)
  refine ⟨q.num, q.den, q.den_pos, ?_, q.reduced, ?_⟩
  · have h := Rat.den_dvd a d
    have hq : Rat.divInt a d = q := by rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [hq] at h
    have : (q.den : ℤ) ≤ d := Int.le_of_dvd (by omega) (by exact_mod_cast h)
    exact_mod_cast this
  · rw [← Rat.cast_def]; simp [q]

namespace Setup
variable (σ : Setup)

/-- Arc centers `a/d`, `0 ≤ a < d`, `(a,d) = 1`, `1 ≤ d ≤ Qn`. -/
def centers (Qn : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 Qn).sigma fun d => (range d).filter fun a => Nat.Coprime a d

noncomputable def Q₀ : ℕ := ⌊Q σ.h σ.m⌋₊
noncomputable def δ : ℝ := 2 * Q σ.h σ.m / N σ.h σ.m
noncomputable def arc (p : Σ _ : ℕ, ℕ) : Set ℝ :=
  Set.Icc ((p.2 : ℝ) / p.1 - σ.δ) ((p.2 : ℝ) / p.1 + σ.δ)
noncomputable def Marcs : Set ℝ := ⋃ p ∈ centers σ.Q₀, σ.arc p
noncomputable def c0 : ℝ := -1 / (2 * σ.Q₀)

theorem Q_ge (hb : σ.Basic) : (2 : ℝ) ^ 760 ≤ Q σ.h σ.m := by
  unfold Q
  calc (2 : ℝ) ^ 760 = ((2 : ℝ) ^ (1900 : ℝ)) ^ (0.4 : ℝ) := by
        rw [← rpow_mul (by norm_num), ← rpow_natCast]; norm_num
    _ ≤ X σ.h σ.m ^ (0.4 : ℝ) := rpow_le_rpow (by positivity) (σ.X_ge hb) (by norm_num)

theorem N_eq_Q (hb : σ.Basic) : N σ.h σ.m = Q σ.h σ.m ^ 5 := by
  rw [hb.N_eq, Q, ← rpow_natCast (X σ.h σ.m ^ (0.4 : ℝ)) 5, ← rpow_mul (σ.X_pos hb).le,
    show (0.4 : ℝ) * ((5 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]

theorem Q_pos (hb : σ.Basic) : 0 < Q σ.h σ.m :=
  lt_of_lt_of_le (by positivity) (σ.Q_ge hb)

theorem Q₀_le (hb : σ.Basic) : (σ.Q₀ : ℝ) ≤ Q σ.h σ.m := Nat.floor_le (σ.Q_pos hb).le

theorem Q₀_ge (hb : σ.Basic) : (2 : ℝ) ^ 760 ≤ σ.Q₀ := by
  have : (2 ^ 760 : ℕ) ≤ σ.Q₀ := Nat.le_floor (by exact_mod_cast σ.Q_ge hb)
  exact_mod_cast this

theorem Q₀_pos (hb : σ.Basic) : (0 : ℝ) < σ.Q₀ := lt_of_lt_of_le (by positivity) (σ.Q₀_ge hb)

theorem δ_eq (hb : σ.Basic) : σ.δ = 2 / Q σ.h σ.m ^ 4 := by
  unfold δ; rw [σ.N_eq_Q hb]; have := σ.Q_pos hb; field_simp

theorem δ_pos (hb : σ.Basic) : 0 < σ.δ := by rw [σ.δ_eq hb]; have := σ.Q_pos hb; positivity

/-- `δ` is small against the spacing `1/Q₀^2` and against `1/(2Q₀)`. -/
theorem δ_small (hb : σ.Basic) : 4 * σ.δ * σ.Q₀ ^ 2 < 1 ∧ 4 * σ.δ * σ.Q₀ < 1 := by
  rw [σ.δ_eq hb]
  have hQ := σ.Q_pos hb
  have hQ0 := σ.Q₀_le hb
  have h0 := (σ.Q₀_pos hb).le
  have hbig : (16 : ℝ) < Q σ.h σ.m := lt_of_lt_of_le
    (lt_of_lt_of_le (by norm_num : (16 : ℝ) < 2 ^ 5) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (σ.Q_ge hb)
  have hsq : 8 < Q σ.h σ.m ^ 2 := by nlinarith
  have hQ4 : 0 < Q σ.h σ.m ^ 4 := by positivity
  constructor
  · rw [show 4 * (2 / Q σ.h σ.m ^ 4) * (σ.Q₀ : ℝ) ^ 2 = 8 * (σ.Q₀ : ℝ) ^ 2 / Q σ.h σ.m ^ 4 by ring,
      div_lt_one hQ4]
    calc 8 * (σ.Q₀ : ℝ) ^ 2 ≤ 8 * Q σ.h σ.m ^ 2 := by nlinarith [pow_le_pow_left₀ h0 hQ0 2]
      _ < Q σ.h σ.m ^ 2 * Q σ.h σ.m ^ 2 := mul_lt_mul_of_pos_right hsq (by positivity)
      _ = Q σ.h σ.m ^ 4 := by ring
  · rw [show 4 * (2 / Q σ.h σ.m ^ 4) * (σ.Q₀ : ℝ) = 8 * (σ.Q₀ : ℝ) / Q σ.h σ.m ^ 4 by ring,
      div_lt_one hQ4]
    calc 8 * (σ.Q₀ : ℝ) ≤ 8 * Q σ.h σ.m := by linarith
      _ < Q σ.h σ.m * Q σ.h σ.m ^ 3 := by
          have h3 : 8 < Q σ.h σ.m ^ 3 := by
            have : Q σ.h σ.m ^ 2 < Q σ.h σ.m ^ 3 := pow_lt_pow_right₀ (by linarith) (by norm_num)
            linarith
          nlinarith
      _ = Q σ.h σ.m ^ 4 := by ring

theorem mem_centers {p : Σ _ : ℕ, ℕ} :
    p ∈ centers σ.Q₀ ↔ (1 ≤ p.1 ∧ p.1 ≤ σ.Q₀) ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  rcases p with ⟨d, a⟩
  simp [centers]

theorem arc_subset (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ centers σ.Q₀) :
    σ.arc p ⊆ Set.Ioc σ.c0 (σ.c0 + 1) := by
  rw [mem_centers] at hp
  obtain ⟨⟨hd1, hdQ⟩, hlt, -⟩ := hp
  have hd : (0 : ℝ) < p.1 := by exact_mod_cast hd1
  have hdQ' : (p.1 : ℝ) ≤ σ.Q₀ := by exact_mod_cast hdQ
  obtain ⟨-, hs⟩ := σ.δ_small hb
  have hQ0 := σ.Q₀_pos hb
  have hδ := σ.δ_pos hb
  intro θ hθ
  rcases hθ with ⟨h1, h2⟩
  have ha0 : (0 : ℝ) ≤ p.2 / p.1 := by positivity
  have ha1 : (p.2 : ℝ) / p.1 ≤ 1 - 1 / σ.Q₀ := by
    have : (p.2 : ℝ) + 1 ≤ p.1 := by exact_mod_cast hlt
    rw [div_le_iff₀ hd]
    have : (p.1 : ℝ) / σ.Q₀ ≤ 1 := (div_le_one hQ0).mpr hdQ'
    have e1 : (1 - 1 / (σ.Q₀ : ℝ)) * p.1 = p.1 - p.1 / σ.Q₀ := by ring
    linarith
  have hδ' : σ.δ < 1 / (4 * σ.Q₀) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  unfold c0
  constructor
  · have : -1 / (2 * (σ.Q₀ : ℝ)) < -σ.δ := by
      rw [div_lt_iff₀ (by positivity)]
      have : σ.δ * (2 * σ.Q₀) < 1 / 2 := by nlinarith
      linarith
    linarith
  · have : 1 / (σ.Q₀ : ℝ) = 2 * (1 / (2 * σ.Q₀)) := by field_simp
    have : σ.δ < 1 / (2 * σ.Q₀) := by
      have : 1 / (4 * (σ.Q₀ : ℝ)) < 1 / (2 * σ.Q₀) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    have : -1 / (2 * (σ.Q₀ : ℝ)) = -(1 / (2 * σ.Q₀)) := by ring
    linarith

theorem arcs_disjoint (hb : σ.Basic) :
    Set.Pairwise (↑(centers σ.Q₀)) (Function.onFun Disjoint σ.arc) := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_centers] at hp hq
  rw [Function.onFun, Set.disjoint_left]
  intro θ h1 h2
  obtain ⟨⟨hd1, hdQ⟩, -, hco⟩ := hp
  obtain ⟨⟨he1, heQ⟩, -, hco'⟩ := hq
  have hd : (0 : ℝ) < p.1 := by exact_mod_cast hd1
  have he : (0 : ℝ) < q.1 := by exact_mod_cast he1
  have hdQ' : (p.1 : ℝ) ≤ σ.Q₀ := by exact_mod_cast hdQ
  have heQ' : (q.1 : ℝ) ≤ σ.Q₀ := by exact_mod_cast heQ
  -- the cross products differ
  have hne : (p.2 * q.1 : ℤ) ≠ q.2 * p.1 := by
    intro heq
    have heq' : p.2 * q.1 = q.2 * p.1 := by exact_mod_cast heq
    have h1 : p.1 ∣ q.1 := by
      have : p.1 ∣ p.2 * q.1 := heq' ▸ dvd_mul_left _ _
      exact (Nat.Coprime.symm hco).dvd_of_dvd_mul_left this
    have h2 : q.1 ∣ p.1 := by
      have : q.1 ∣ q.2 * p.1 := heq' ▸ dvd_mul_left _ _
      exact (Nat.Coprime.symm hco').dvd_of_dvd_mul_left this
    have hdd : p.1 = q.1 := Nat.dvd_antisymm h1 h2
    have haa : p.2 = q.2 := by
      rw [hdd] at heq'; exact Nat.eq_of_mul_eq_mul_right (by omega) heq'
    rcases p with ⟨d, a⟩; rcases q with ⟨d', a'⟩
    simp only at hdd haa; subst hdd; subst haa; exact hpq rfl
  have hgap : (1 : ℝ) ≤ |(p.2 : ℝ) * q.1 - q.2 * p.1| := by
    have : (1 : ℤ) ≤ |(p.2 * q.1 : ℤ) - q.2 * p.1| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast this
  have key : |(p.2 : ℝ) / p.1 - q.2 / q.1| ≤ 2 * σ.δ := by
    unfold arc at h1 h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have eq : (p.2 : ℝ) / p.1 - q.2 / q.1 = ((p.2 : ℝ) * q.1 - q.2 * p.1) / (p.1 * q.1) := by
    field_simp
  rw [eq, abs_div, abs_of_pos (mul_pos hd he), div_le_iff₀ (mul_pos hd he)] at key
  obtain ⟨hs, -⟩ := σ.δ_small hb
  have : (p.1 : ℝ) * q.1 ≤ σ.Q₀ ^ 2 := by
    rw [sq]; exact mul_le_mul hdQ' heQ' he.le (σ.Q₀_pos hb).le
  nlinarith [σ.δ_pos hb]

theorem offArc_of_not_mem (hb : σ.Basic) {θ : ℝ} (hθ : θ ∈ Set.Ioc σ.c0 (σ.c0 + 1))
    (hM : θ ∉ σ.Marcs) : ¬ OnArc σ.h σ.m θ := by
  rintro ⟨a, d, hd1, hdQ, hclose⟩
  obtain ⟨a', d', hd'1, hd'd, hco, heq⟩ := reduce_frac a d hd1
  rw [← heq, show 2 * Q σ.h σ.m / N σ.h σ.m = σ.δ from rfl] at hclose
  have hδ := σ.δ_pos hb
  obtain ⟨-, hs⟩ := σ.δ_small hb
  have hQ0 := σ.Q₀_pos hb
  have hd' : (0 : ℝ) < d' := by exact_mod_cast hd'1
  have hd'Q : d' ≤ σ.Q₀ := by
    apply Nat.le_floor
    exact (show (d' : ℝ) ≤ d by exact_mod_cast hd'd).trans hdQ
  have hd'Q' : (d' : ℝ) ≤ σ.Q₀ := by exact_mod_cast hd'Q
  have hδ' : σ.δ * (2 * σ.Q₀) < 1 / 2 := by nlinarith
  have hc : σ.c0 = -(1 / (2 * σ.Q₀)) := by unfold c0; ring
  have hinv : 1 / (2 * (σ.Q₀ : ℝ)) * (2 * σ.Q₀) = 1 := by field_simp
  rw [abs_le] at hclose
  rcases hθ with ⟨hθ1, hθ2⟩
  -- 0 ≤ a'
  have ha0 : 0 ≤ a' := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : (a' : ℝ) ≤ -1 := by exact_mod_cast (show a' ≤ -1 by omega)
    have : (a' : ℝ) / d' ≤ -1 / σ.Q₀ := by
      rw [div_le_iff₀ hd']
      calc (a' : ℝ) ≤ -1 := this
        _ ≤ -1 / σ.Q₀ * d' := by
          rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul,
            div_le_one hQ0]; exact hd'Q'
    have : -1 / (σ.Q₀ : ℝ) = -2 * (1 / (2 * σ.Q₀)) := by field_simp
    nlinarith
  -- a' < d'
  have had : a' < d' := by
    by_contra hge
    have hge := not_lt.mp hge
    have : (1 : ℝ) ≤ a' / d' := by
      rw [le_div_iff₀ hd', one_mul]; exact_mod_cast hge
    nlinarith
  apply hM
  refine Set.mem_iUnion₂.mpr ⟨⟨d', a'.toNat⟩, ?_, ?_⟩
  · rw [mem_centers]
    refine ⟨⟨hd'1, hd'Q⟩, by simp only; omega, ?_⟩
    have : a'.natAbs = a'.toNat := by omega
    rw [← this]; exact hco
  · have : ((a'.toNat : ℕ) : ℝ) = a' := by
      have : ((a'.toNat : ℕ) : ℤ) = a' := Int.toNat_of_nonneg ha0
      exact_mod_cast this
    unfold arc
    simp only
    rw [this]
    constructor <;> linarith

end Setup
end Young.Filler
