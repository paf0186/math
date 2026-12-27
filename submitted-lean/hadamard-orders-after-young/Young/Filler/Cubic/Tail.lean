/- Source: claude-six-products, Young/Three/Tail.lean. -/
import Young.Filler.Cubic.Arcs

/-!
# three.tex Section 2: the arcs with `d(1+|u|) > T`, cut into boxes

On each arc the part `|u| > T/d - 1` is bounded pointwise by `|U| |U|^2` with
`|U| ≤ 2^12 (2^i 2^j)^-.39` from (3), where `2^i ≤ d < 2^(i+1)` and
`2^j ≤ 1+|u| < 2^(j+1)`.  Summing over the arcs gives a sum over boxes `(i,j)` of
the energies bounded by (6).
-/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

noncomputable def I0 : ℕ := Nat.log 2 σ.Q₀
noncomputable def J0 : ℕ := Nat.log 2 ⌊1 + 2 * Q σ.h σ.m⌋₊

/-- The decay weight of box `(i,j)`, zero unless the box meets `d(1+|u|) ≥ T`. -/
noncomputable def wt3 (i j : ℕ) : ℝ :=
  if σ.τ < i + j + 2 then 2 ^ 12 * ((2 : ℝ) ^ (i + j)) ^ (-0.39 : ℝ) else 0

theorem wt3_nonneg (i j : ℕ) : 0 ≤ σ.wt3 i j := by
  unfold wt3; split_ifs <;> positivity

/-- The energy of `U` on box `(i,j)`. -/
noncomputable def boxE (i j : ℕ) : ℝ :=
  ∑ c ∈ Three.boxCenters (2 ^ i), ∫ u in -(2 ^ (j + 1) : ℝ)..(2 ^ (j + 1) : ℝ),
    ‖σ.U ((c.2 : ℝ) / c.1 + u / N σ.h σ.m)‖ ^ 2

/-- The lower end of the tail on the arc at `d`. -/
noncomputable def ℓc (d : ℕ) : ℝ := if d ≤ σ.Tn then σ.Tc / d - 1 else 0

/-- Pointwise bound on the tail of an arc. -/
theorem tail_point (hb : σ.Basic) (hd3 : σ.ArcDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hdQ : d ≤ σ.Q₀) (hg : Int.gcd a d = 1) (u : ℝ) (hu : |u| ≤ 2 * Q σ.h σ.m)
    (hT : σ.Tc ≤ d * (1 + |u|)) :
    ‖σ.G3 a d u‖ ≤ ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 d) j *
      (Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1))).indicator
        (fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2) u := by
  set i := Nat.log 2 d
  set n := ⌊1 + |u|⌋₊
  set j := Nat.log 2 n
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; linarith [abs_nonneg u])
  have hjn : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnj : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hj1 : (2 : ℝ) ^ j ≤ 1 + |u| :=
    le_trans (by exact_mod_cast hjn) (Nat.floor_le (by positivity))
  have hj2 : 1 + |u| < (2 : ℝ) ^ (j + 1) := by
    have := Nat.lt_floor_add_one (1 + |u|)
    have h2 : ((n : ℕ) : ℝ) + 1 ≤ 2 ^ (j + 1) := by exact_mod_cast hnj
    linarith
  have hid : 2 ^ i ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hdi : d < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hi1 : (2 : ℝ) ^ i ≤ d := by exact_mod_cast hid
  have hi2 : (d : ℝ) < 2 ^ (i + 1) := by exact_mod_cast hdi
  have hJ : j ≤ σ.J0 := by
    unfold J0
    exact Nat.log_mono_right (Nat.floor_le_floor (by linarith))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdQ' : (d : ℝ) ≤ Q σ.h σ.m := (show (d : ℝ) ≤ σ.Q₀ by exact_mod_cast hdQ).trans (σ.Q₀_le hb)
  -- the box meets `d(1+|u|) ≥ T`
  have hτ : σ.τ < i + j + 2 := by
    have h1 : (2 : ℝ) ^ σ.τ < 2 ^ (i + j + 2) := by
      calc (2 : ℝ) ^ σ.τ = σ.Tc := rfl
        _ ≤ d * (1 + |u|) := hT
        _ < 2 ^ (i + 1) * 2 ^ (j + 1) := mul_lt_mul'' hi2 hj2 hd0.le (by positivity)
        _ = 2 ^ (i + j + 2) := by rw [← pow_add]; ring_nf
    exact (pow_lt_pow_iff_right₀ (by norm_num)).mp h1
  -- the decay (3)
  have hU : ‖σ.U (a / d + u / N σ.h σ.m)‖ ≤ σ.wt3 i j := by
    unfold wt3; rw [if_pos hτ]
    have hle : (2 : ℝ) ^ (i + j) ≤ d * (1 + |u|) := by
      rw [pow_add]; exact mul_le_mul hi1 hj1 (by positivity) hd0.le
    exact (hd3 a d u hd hdQ' hg hu).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)) (by norm_num))
  have hin : u ∈ Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1)) := by
    rw [Set.mem_Icc]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
  have hterm : ‖σ.G3 a d u‖ ≤ σ.wt3 i j * (Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1))).indicator
      (fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2) u := by
    rw [Set.indicator_of_mem hin]
    unfold G3
    rw [norm_mul, norm_e, mul_one, norm_pow]
    calc ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 3 =
        ‖σ.U (a / d + u / N σ.h σ.m)‖ * ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 := by ring
      _ ≤ σ.wt3 i j * ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 := by gcongr
  refine hterm.trans (single_le_sum (f := fun j => σ.wt3 i j *
      (Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1))).indicator
        (fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2) u) (fun j _ => ?_) (mem_range.mpr (by omega)))
  exact mul_nonneg (σ.wt3_nonneg _ _) (Set.indicator_nonneg (fun v _ => by positivity) u)

/-- The tail of one arc, bounded by the energies of its boxes. -/
theorem tail_center (hb : σ.Basic) (hd3 : σ.ArcDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hdQ : d ≤ σ.Q₀) (hg : Int.gcd a d = 1) :
    ‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 a d u) -
        ∫ u in -σ.ℓc d..σ.ℓc d, σ.G3 a d u‖ ≤
      ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 d) j *
        ∫ u in -(2 ^ (j + 1) : ℝ)..(2 ^ (j + 1) : ℝ), ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 := by
  set A := 2 * Q σ.h σ.m
  set ℓ := σ.ℓc d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ := σ.Q_pos hb
  have hℓ0 : 0 ≤ ℓ := by
    simp only [ℓ, ℓc]; split_ifs with h
    · rw [sub_nonneg, le_div_iff₀ hd0, one_mul, σ.Tc_eq]; exact_mod_cast h
    · exact le_rfl
  have hℓA : ℓ ≤ A := by
    simp only [ℓ, ℓc, A]; split_ifs with h
    · have : σ.Tc / d ≤ σ.Tc := div_le_self σ.Tc_pos.le (by exact_mod_cast hd)
      have h2 : σ.Tc ≤ Q σ.h σ.m := by rw [σ.Tc_eq]; exact σ.Tn_le_Q hb
      linarith
    · linarith
  -- the region `|u| ≥ ℓ` lies in `d(1+|u|) ≥ T`
  have hreg : ∀ u, ℓ ≤ |u| → σ.Tc ≤ d * (1 + |u|) := by
    intro u hu
    simp only [ℓ, ℓc] at hu
    split_ifs at hu with h
    · have : σ.Tc / d ≤ 1 + |u| := by linarith
      rwa [div_le_iff₀ hd0, mul_comm] at this
    · have h1 : σ.Tc < d := by rw [σ.Tc_eq]; exact_mod_cast (not_le.mp h)
      nlinarith [abs_nonneg u]
  set g : ℝ → ℝ := fun u => ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 d) j *
      (Set.Icc (-(2 ^ (j + 1) : ℝ)) (2 ^ (j + 1))).indicator
        (fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2) u
  have hcU : Continuous fun v => ‖σ.U (a / d + v / N σ.h σ.m)‖ ^ 2 :=
    (σ.continuous_U.comp (by fun_prop)).norm.pow 2
  have hgi : Integrable g := integrable_finset_sum _ fun j _ =>
    ((hcU.integrableOn_Icc).integrable_indicator measurableSet_Icc).const_mul _
  have hg0 : ∀ u, 0 ≤ g u := fun u => sum_nonneg fun j _ =>
    mul_nonneg (σ.wt3_nonneg _ _) (Set.indicator_nonneg (fun v _ => by positivity) u)
  have ii : ∀ x y : ℝ, IntervalIntegrable (σ.G3 a d) volume x y :=
    fun x y => (σ.continuous_G3 a d).intervalIntegrable x y
  have split : (∫ u in -A..A, σ.G3 a d u) - ∫ u in -ℓ..ℓ, σ.G3 a d u =
      (∫ u in -A..-ℓ, σ.G3 a d u) + ∫ u in ℓ..A, σ.G3 a d u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-A) (-ℓ)) (ii (-ℓ) A),
      ← intervalIntegral.integral_add_adjacent_intervals (ii (-ℓ) ℓ) (ii ℓ A)]
    ring
  have b1 : ‖∫ u in -A..-ℓ, σ.G3 a d u‖ ≤ ∫ u in -A..-ℓ, g u :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun u hu => by
        have h1 : ℓ ≤ |u| := by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
        have h2 : |u| ≤ A := by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
        exact σ.tail_point hb hd3 a d hd hdQ hg u h2 (hreg u h1))
      hgi.intervalIntegrable
  have b2 : ‖∫ u in ℓ..A, σ.G3 a d u‖ ≤ ∫ u in ℓ..A, g u :=
    intervalIntegral.norm_integral_le_of_norm_le hℓA
      (Filter.Eventually.of_forall fun u hu => by
        have h1 : ℓ ≤ |u| := by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]
        have h2 : |u| ≤ A := by rw [abs_of_nonneg (by linarith [hu.1])]; exact hu.2
        exact σ.tail_point hb hd3 a d hd hdQ hg u h2 (hreg u h1))
      hgi.intervalIntegrable
  have gi : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y => hgi.intervalIntegrable
  have hmid : 0 ≤ ∫ u in -ℓ..ℓ, g u := intervalIntegral.integral_nonneg (by linarith) fun u _ => hg0 u
  have hall : ∫ u in -A..A, g u ≤ ∫ u, g u := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)
  have hsum : ∫ u, g u = ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 d) j *
      ∫ u in -(2 ^ (j + 1) : ℝ)..(2 ^ (j + 1) : ℝ), ‖σ.U (a / d + u / N σ.h σ.m)‖ ^ 2 := by
    rw [integral_finset_sum _ fun j _ =>
      ((hcU.integrableOn_Icc).integrable_indicator measurableSet_Icc).const_mul _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le
        (by linarith [show (0 : ℝ) < 2 ^ (j + 1) by positivity])]
  rw [split, ← hsum]
  calc _ ≤ ‖∫ u in -A..-ℓ, σ.G3 a d u‖ + ‖∫ u in ℓ..A, σ.G3 a d u‖ := norm_add_le _ _
    _ ≤ (∫ u in -A..-ℓ, g u) + ∫ u in ℓ..A, g u := add_le_add b1 b2
    _ ≤ (∫ u in -A..-ℓ, g u) + (∫ u in -ℓ..ℓ, g u) + ∫ u in ℓ..A, g u := by linarith
    _ = ∫ u in -A..A, g u := by
        rw [intervalIntegral.integral_add_adjacent_intervals (gi _ _) (gi _ _),
          intervalIntegral.integral_add_adjacent_intervals (gi _ _) (gi _ _)]
    _ ≤ ∫ u, g u := hall

/-- The tails of all arcs, bounded by the box energies. -/
theorem tail_total (hb : σ.Basic) (hd3 : σ.ArcDecay) :
    ∑ p ∈ centers σ.Q₀, ‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 (p.2 : ℤ) p.1 u) -
        ∫ u in -σ.ℓc p.1..σ.ℓc p.1, σ.G3 (p.2 : ℤ) p.1 u‖ ≤
      ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j * σ.boxE i j := by
  classical
  set F : (Σ _ : ℕ, ℕ) → ℕ → ℝ := fun p j =>
    ∫ u in -(2 ^ (j + 1) : ℝ)..(2 ^ (j + 1) : ℝ), ‖σ.U ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)‖ ^ 2
  have hF0 : ∀ p j, 0 ≤ F p j := fun p j =>
    intervalIntegral.integral_nonneg (by linarith [show (0 : ℝ) < 2 ^ (j + 1) by positivity])
      fun u _ => by positivity
  have step1 : ∀ p ∈ centers σ.Q₀,
      ‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 (p.2 : ℤ) p.1 u) -
        ∫ u in -σ.ℓc p.1..σ.ℓc p.1, σ.G3 (p.2 : ℤ) p.1 u‖ ≤
      ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 p.1) j * F p j := by
    intro p hp
    rw [mem_centers] at hp
    obtain ⟨⟨hd1, hdQ⟩, -, hco⟩ := hp
    have hg : Int.gcd (p.2 : ℤ) p.1 = 1 := by simpa [Int.gcd] using hco
    have := σ.tail_center hb hd3 (p.2 : ℤ) p.1 hd1 hdQ hg
    simpa only [Int.cast_natCast] using this
  have hmaps : ∀ p ∈ centers σ.Q₀, Nat.log 2 p.1 ∈ range (σ.I0 + 1) := by
    intro p hp
    rw [mem_centers] at hp
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right hp.1.2
  calc _ ≤ ∑ p ∈ centers σ.Q₀, ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 p.1) j * F p j :=
        sum_le_sum step1
    _ = ∑ i ∈ range (σ.I0 + 1), ∑ p ∈ (centers σ.Q₀).filter (fun p => Nat.log 2 p.1 = i),
          ∑ j ∈ range (σ.J0 + 1), σ.wt3 (Nat.log 2 p.1) j * F p j :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j *
          ∑ p ∈ (centers σ.Q₀).filter (fun p => Nat.log 2 p.1 = i), F p j := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        rw [(mem_filter.mp hp).2]
    _ ≤ ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j * σ.boxE i j := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (σ.wt3_nonneg i j)
        unfold boxE
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hF0 p j)
        rw [mem_filter, mem_centers] at hp
        obtain ⟨⟨⟨hd1, -⟩, hlt, hco⟩, hlog⟩ := hp
        simp only [Three.boxCenters, mem_sigma, mem_Ico, mem_filter, mem_range]
        refine ⟨⟨?_, ?_⟩, hlt, hco⟩
        · rw [← hlog]; exact Nat.pow_log_le_self 2 (by omega)
        · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p.1
          rw [hlog, pow_succ] at this; omega

end Setup
end Young.Filler
