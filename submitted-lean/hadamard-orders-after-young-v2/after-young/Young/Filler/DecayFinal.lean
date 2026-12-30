/- Source: claude-six-products, Young/Six/DecayFinal.lean. -/
import Young.Filler.Decay
import Young.Filler.Atoms
import Young.Filler.AssemblyMain
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# smaller-full.tex (3): decay of `U` on the arcs

The kernel `e(θAA')` is `e(azz'/d)` times `e(u v v')`, with `z = A mod d` and
`v = A/X`.  For `|u| < 1` the second factor is split about `v = 1/2` and
handled by the exponential series.  For `|u| ≥ 1`, `v` is cut into bins of
width `δ` with `|u| δ^2 = 1/M`, `M = ⌈64|u|⌉`; the bin indices give the
character `e(±jk/M)` and the offsets inside the bins are again handled by
the exponential series.  The cell masses come from (1).
-/

open Real Finset

namespace Young.Filler

theorem e_mod_d (a : ℤ) (d A A' : ℕ) (hd : 1 ≤ d) :
    e ((a : ℝ) / d * ((A * A' : ℕ) : ℝ)) =
      e ((a : ℝ) * ((A % d : ℕ) : ℝ) * ((A' % d : ℕ) : ℝ) / d) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hA : (A : ℝ) = ((A % d : ℕ) : ℝ) + d * ((A / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div A d).symm
  have hA' : (A' : ℝ) = ((A' % d : ℕ) : ℝ) + d * ((A' / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div A' d).symm
  set n : ℤ := a * ((A % d : ℕ) * (A' / d : ℕ) + (A / d : ℕ) * (A' % d : ℕ) +
    d * (A / d : ℕ) * (A' / d : ℕ))
  have : (a : ℝ) / d * ((A * A' : ℕ) : ℝ) =
      (a : ℝ) * ((A % d : ℕ) : ℝ) * ((A' % d : ℕ) : ℝ) / d + (n : ℝ) := by
    simp only [n, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_mul]
    rw [hA, hA', div_mul_eq_mul_div, div_add' _ _ _ hd0, div_left_inj' hd0]
    ring
  rw [this, decay_e_add, decay_e_int, mul_one]

/-- The orthogonality relation for `e(azz'/d)` on residues. -/
theorem orth_mod (a : ℤ) (d : ℕ) (hd : 1 ≤ d) (hg : Int.gcd a d = 1) :
    ∀ y ∈ range d, ∀ y' ∈ range d,
      ∑ x ∈ range d, e ((a : ℝ) * (x : ℝ) * (y : ℝ) / d) *
        (starRingEnd ℂ) (e ((a : ℝ) * (x : ℝ) * (y' : ℝ) / d)) =
        if y = y' then (d : ℂ) else 0 := by
  intro y hy y' hy'
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hterm : ∀ x : ℕ, e ((a : ℝ) * (x : ℝ) * (y : ℝ) / d) *
      (starRingEnd ℂ) (e ((a : ℝ) * (x : ℝ) * (y' : ℝ) / d)) =
      e (((a * ((y : ℤ) - y') : ℤ) : ℝ) * x / d) := by
    intro x
    rw [← decay_e_neg, ← decay_e_add]; congr 1; push_cast; ring
  rw [sum_congr rfl fun x _ => hterm x, decay_sum_e_range d (by omega)]
  have hy1 := mem_range.mp hy
  have hy2 := mem_range.mp hy'
  by_cases h : y = y'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hdv
    have hco : IsCoprime (d : ℤ) a := (Int.isCoprime_iff_gcd_eq_one.mpr hg).symm
    have h2 : (d : ℤ) ∣ (y : ℤ) - y' := hco.dvd_of_dvd_mul_left hdv
    have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by
      rw [abs_lt]; constructor <;> omega)
    omega

namespace Setup
variable (σ : Setup)
open DecayAux

/-- `U` is bounded by any bilinear constant for its kernel. -/
theorem U_le_of_good (hb : σ.Basic) {θ C : ℝ} {H : (ℕ × (Fin σ.k → ℕ)) → (ℕ × (Fin σ.k → ℕ)) → ℂ}
    (hH : Good σ.Ω C H)
    (hEq : ∀ ω ∈ σ.Ω, ∀ ω' ∈ σ.Ω, e (θ * ((σ.A ω * σ.A ω' : ℕ) : ℝ)) = H ω ω') :
    ‖σ.U θ‖ ≤ C / (σ.Ω.card : ℝ) ^ 2 := by
  have hc : (0 : ℝ) < σ.Ω.card := by exact_mod_cast (σ.Ω_nonempty hb).card_pos
  unfold U
  rw [norm_div, norm_pow, Complex.norm_natCast]
  gcongr
  have := hH (fun _ => 1) (fun _ => 1) 1 1 (fun _ _ => by simp) (fun _ _ => by simp)
  simp only [one_mul, mul_one] at this
  refine le_of_eq_of_le ?_ this
  congr 1
  exact sum_congr rfl fun ω hω => sum_congr rfl fun ω' hω' => hEq ω hω ω' hω'

/-- `v = A/X` lies in `(0, 1]`. -/
theorem v_mem (hb : σ.Basic) {ω : ℕ × (Fin σ.k → ℕ)} (hω : ω ∈ σ.Ω) :
    0 < (σ.A ω : ℝ) / X σ.h σ.m ∧ (σ.A ω : ℝ) / X σ.h σ.m ≤ 1 := by
  have hX := σ.X_pos hb
  obtain ⟨hF, hP⟩ := mem_Ω.1 hω
  have hA : 0 < σ.A ω := by
    unfold A
    exact Nat.mul_pos (σ.F_pos hb hF) (prod_pos fun i _ => σ.P_pos (hP i))
  exact ⟨by positivity, (div_le_one hX).mpr (σ.A_le_X hb hω)⟩

/-- A cell inside a joint event has mass at most the bound (1). -/
theorem cell_card (hj : σ.JointBound) (z d : ℕ) (L y : ℝ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hdL : d * L ≤ X σ.h σ.m ^ (0.9 : ℝ)) (p : ℕ × (Fin σ.k → ℕ) → Prop) [DecidablePred p]
    (hp : ∀ ω ∈ σ.Ω, p ω → σ.A ω ≡ z [MOD d] ∧ y ≤ σ.A ω / X σ.h σ.m ∧
      σ.A ω / X σ.h σ.m ≤ y + 1 / L) :
    ((σ.Ω.filter p).card : ℝ) ≤ 18 * (d * L) ^ (-0.89 : ℝ) * σ.Ω.card := by
  have h := hj z d L y hd hL hdL
  unfold prob at h
  have hsub : σ.Ω.filter p ⊆ σ.Ω.filter (fun ω => σ.A ω ≡ z [MOD d] ∧
      y ≤ σ.A ω / X σ.h σ.m ∧ σ.A ω / X σ.h σ.m ≤ y + 1 / L) := by
    intro ω hω
    rw [mem_filter] at hω ⊢
    exact ⟨hω.1, hp ω hω.1 hω.2⟩
  have h2 := card_le_card hsub
  have h2' : ((σ.Ω.filter p).card : ℝ) ≤ ((σ.Ω.filter (fun ω => σ.A ω ≡ z [MOD d] ∧
      y ≤ σ.A ω / X σ.h σ.m ∧ σ.A ω / X σ.h σ.m ≤ y + 1 / L)).card : ℝ) := by exact_mod_cast h2
  rcases (σ.Ω).eq_empty_or_nonempty with he | hne
  · simp [he]
  have hc : (0 : ℝ) < σ.Ω.card := by exact_mod_cast hne.card_pos
  rw [div_le_iff₀ hc] at h
  linarith

end Setup
theorem exp_quarter_le : Real.exp (2 * π * (1 / 2) * (1 / 2)) ≤ 8 := by
  have h1 : 2 * π * (1 / 2) * (1 / 2) ≤ 2 := by nlinarith [Real.pi_le_four]
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 := Real.exp_one_lt_d9
  calc Real.exp (2 * π * (1 / 2) * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr h1
    _ = Real.exp 1 ^ 2 := h2
    _ ≤ 8 := by nlinarith [Real.exp_pos 1]

theorem num_small {d u : ℝ} (hd : 1 ≤ d) (hu : |u| < 1) :
    √d * (18 * (d * 1) ^ (-0.89 : ℝ)) * Real.exp (2 * π * (1 / 2) * (1 / 2)) ≤
      2 ^ 12 * (d * (1 + |u|)) ^ (-0.39 : ℝ) := by
  have hd0 : 0 < d := by linarith
  have e1 : √d * d ^ (-0.89 : ℝ) = d ^ (-0.39 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hd0]; norm_num
  have e3 : d ^ (-0.39 : ℝ) / 2 ≤ (d * (1 + |u|)) ^ (-0.39 : ℝ) := by
    have h1 : (2 * d) ^ (-0.39 : ℝ) ≤ (d * (1 + |u|)) ^ (-0.39 : ℝ) :=
      rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [abs_nonneg u]) (by norm_num)
    have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ (-0.39 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [mul_rpow (by norm_num) hd0.le] at h1
    have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [rpow_neg_one]; norm_num
    rw [h3] at h2
    have h4 : 0 ≤ d ^ (-0.39 : ℝ) := by positivity
    nlinarith
  have hE := exp_quarter_le
  have h4 : 0 ≤ d ^ (-0.39 : ℝ) := by positivity
  rw [mul_one]
  calc √d * (18 * d ^ (-0.89 : ℝ)) * Real.exp (2 * π * (1 / 2) * (1 / 2))
      = 18 * Real.exp (2 * π * (1 / 2) * (1 / 2)) * (√d * d ^ (-0.89 : ℝ)) := by ring
    _ ≤ 18 * 8 * d ^ (-0.39 : ℝ) := by rw [e1]; gcongr
    _ ≤ 2 ^ 12 * (d ^ (-0.39 : ℝ) / 2) := by nlinarith
    _ ≤ _ := by gcongr

namespace Setup
variable (σ : Setup)
open DecayAux

theorem arcDecay_small (hb : σ.Basic) (hj : σ.JointBound) (a : ℤ) (d : ℕ) (u : ℝ)
    (hd : 1 ≤ d) (hdQ : (d : ℝ) ≤ Q σ.h σ.m) (hg : Int.gcd a d = 1) (hu : |u| < 1) :
    ‖σ.U (a / d + u / N σ.h σ.m)‖ ≤ 2 ^ 12 * (d * (1 + |u|)) ^ (-0.39 : ℝ) := by
  have hX := σ.X_pos hb
  have hX1 : 1 ≤ X σ.h σ.m := le_trans (one_le_rpow (by norm_num) (by norm_num)) (σ.X_ge hb)
  have hc : (0 : ℝ) < σ.Ω.card := by exact_mod_cast (σ.Ω_nonempty hb).card_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set v : ℕ × (Fin σ.k → ℕ) → ℝ := fun ω => (σ.A ω : ℝ) / X σ.h σ.m
  set γ : ℕ × (Fin σ.k → ℕ) → ℕ := fun ω => σ.A ω % d
  set K : ℕ → ℕ → ℂ := fun z z' => e ((a : ℝ) * (z : ℝ) * (z' : ℝ) / d)
  have bil := bilinear_orth (range d) K d (by positivity) (orth_mod a d hd hg)
  set m : ℝ := 18 * ((d : ℝ) * 1) ^ (-0.89 : ℝ) * σ.Ω.card
  have hdL : (d : ℝ) * 1 ≤ X σ.h σ.m ^ (0.9 : ℝ) := by
    rw [mul_one]
    refine hdQ.trans ?_
    exact rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hm : ∀ x ∈ range d, ((σ.Ω.filter (fun ω => γ ω = x)).card : ℝ) ≤ m := by
    intro x hx
    refine σ.cell_card hj x d 1 0 hd le_rfl hdL _ fun ω hω hp => ⟨?_, ?_, ?_⟩
    · show σ.A ω % d = x % d
      rw [Nat.mod_eq_of_lt (mem_range.mp hx)]; exact hp
    · exact (σ.v_mem hb hω).1.le
    · rw [zero_add, div_one]; exact (σ.v_mem hb hω).2
  have g1 := good_pullback σ.Ω (range d) γ (fun ω _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    K (√d) m (Real.sqrt_nonneg _) bil hm
  have g2 := good_mul g1 (fun ω => e (u / 4) * e (u * (v ω - 1 / 2) / 2))
    (fun ω => e (u * (v ω - 1 / 2) / 2))
    (fun _ => by rw [norm_mul, decay_norm_e, decay_norm_e, one_mul])
    (fun _ => by rw [decay_norm_e])
  have g3 := good_e g2 (fun ω => u * (v ω - 1 / 2)) (fun ω => v ω - 1 / 2) (1 / 2) (1 / 2)
    (fun ω hω => by
      obtain ⟨h1, h2⟩ := σ.v_mem hb hω
      rw [abs_mul]
      have : |v ω - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg u, abs_nonneg (v ω - 1 / 2)])
    (fun ω hω => by
      obtain ⟨h1, h2⟩ := σ.v_mem hb hω
      rw [abs_le]; constructor <;> linarith)
  have hU := σ.U_le_of_good hb (θ := a / d + u / N σ.h σ.m) g3 (fun ω _ ω' _ => by
    have hsplit : ((a : ℝ) / d + u / N σ.h σ.m) * ((σ.A ω * σ.A ω' : ℕ) : ℝ) =
        (a : ℝ) / d * ((σ.A ω * σ.A ω' : ℕ) : ℝ) +
          (u / 4 + (u * (v ω - 1 / 2) / 2 + (u * (v ω' - 1 / 2) / 2 +
            u * (v ω - 1 / 2) * (v ω' - 1 / 2)))) := by
      simp only [v]
      rw [hb.N_eq]
      push_cast
      field_simp
      ring
    rw [hsplit, decay_e_add, e_mod_d a d _ _ hd, decay_e_add, decay_e_add, decay_e_add]
    simp only [K, γ]
    ring)
  refine hU.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hn := num_small hd1 hu
  calc √d * (m * σ.Ω.card) * Real.exp (2 * π * (1 / 2) * (1 / 2))
      = √d * (18 * ((d : ℝ) * 1) ^ (-0.89 : ℝ)) * Real.exp (2 * π * (1 / 2) * (1 / 2)) *
          (σ.Ω.card : ℝ) ^ 2 := by simp only [m]; ring
    _ ≤ _ := by gcongr

end Setup

theorem exp_large_le :
    Real.exp (2 * π * (1 / 8) * 1) * Real.exp (2 * π * 1 * (1 / 8)) *
      Real.exp (2 * π * (1 / 64) * 1) ≤ 8 := by
  rw [← Real.exp_add, ← Real.exp_add]
  have h1 : 2 * π * (1 / 8) * 1 + 2 * π * 1 * (1 / 8) + 2 * π * (1 / 64) * 1 ≤ 2 := by
    have := Real.pi_lt_d2; norm_num at this ⊢; nlinarith
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 := Real.exp_one_lt_d9
  calc _ ≤ Real.exp 2 := Real.exp_le_exp.mpr h1
    _ = Real.exp 1 ^ 2 := h2
    _ ≤ 8 := by nlinarith [Real.exp_pos 1]

theorem num_large {d M Y u : ℝ} (hd : 1 ≤ d) (hu : 1 ≤ |u|) (hY : 8 * |u| ≤ Y)
    (hMY : M ≤ 9 * Y) (hM : 0 ≤ M) {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 8) :
    √(d * M) * (18 * (d * Y) ^ (-0.89 : ℝ)) * E ≤ 2 ^ 12 * (d * (1 + |u|)) ^ (-0.39 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hdY : 0 < d * Y := by positivity
  have h1 : √(d * M) ≤ 3 * √(d * Y) := by
    have h := Real.sqrt_le_sqrt (show d * M ≤ 3 ^ 2 * (d * Y) by nlinarith)
    have e : √(3 ^ 2 * (d * Y)) = 3 * √(d * Y) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 ^ 2), Real.sqrt_sq (by norm_num)]
    exact h.trans_eq e
  have e1 : √(d * Y) * (d * Y) ^ (-0.89 : ℝ) = (d * Y) ^ (-0.39 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hdY]; norm_num
  have h2 : (d * Y) ^ (-0.39 : ℝ) ≤ (d * (1 + |u|)) ^ (-0.39 : ℝ) :=
    rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
  have h3 : 0 ≤ (d * Y) ^ (-0.89 : ℝ) := by positivity
  calc √(d * M) * (18 * (d * Y) ^ (-0.89 : ℝ)) * E
      ≤ 3 * √(d * Y) * (18 * (d * Y) ^ (-0.89 : ℝ)) * 8 := by gcongr
    _ = 432 * (√(d * Y) * (d * Y) ^ (-0.89 : ℝ)) := by ring
    _ = 432 * (d * Y) ^ (-0.39 : ℝ) := by rw [e1]
    _ ≤ 2 ^ 12 * (d * (1 + |u|)) ^ (-0.39 : ℝ) := by
        have : 0 ≤ (d * Y) ^ (-0.39 : ℝ) := by positivity
        nlinarith

namespace Setup
variable (σ : Setup)
open DecayAux

theorem arcDecay_large (hb : σ.Basic) (hj : σ.JointBound) (a : ℤ) (d : ℕ) (u : ℝ)
    (hd : 1 ≤ d) (hdQ : (d : ℝ) ≤ Q σ.h σ.m) (hg : Int.gcd a d = 1) (hu : 1 ≤ |u|)
    (huQ : |u| ≤ 2 * Q σ.h σ.m) :
    ‖σ.U (a / d + u / N σ.h σ.m)‖ ≤ 2 ^ 12 * (d * (1 + |u|)) ^ (-0.39 : ℝ) := by
  have hX := σ.X_pos hb
  have hX1 : 1 ≤ X σ.h σ.m := le_trans (one_le_rpow (by norm_num) (by norm_num)) (σ.X_ge hb)
  have hc : (0 : ℝ) < σ.Ω.card := by exact_mod_cast (σ.Ω_nonempty hb).card_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the sign of `u`
  set sZ : ℤ := if 0 ≤ u then 1 else -1
  have hsZ : u = (sZ : ℝ) * |u| := by
    simp only [sZ]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]
  have hsZabs : |(sZ : ℝ)| = 1 := by simp only [sZ]; split_ifs <;> simp
  -- bins
  set M : ℕ := ⌈64 * |u|⌉₊
  have hM1 : 64 * |u| ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 65 * |u| := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 64 * |u| by positivity); linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hMn : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ M by linarith)
  have hsZg : Int.gcd sZ M = 1 := by simp only [sZ]; split_ifs <;> simp
  set Y : ℝ := √(|u| * M)
  have hY2 : Y * Y = |u| * M := Real.mul_self_sqrt (by positivity)
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY8 : 8 * |u| ≤ Y := Real.le_sqrt_of_sq_le (by nlinarith)
  have hYM : Y ≤ M / 8 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hMY : (M : ℝ) ≤ 9 * Y := by nlinarith
  set v : ℕ × (Fin σ.k → ℕ) → ℝ := fun ω => (σ.A ω : ℝ) / X σ.h σ.m
  set j : ℕ × (Fin σ.k → ℕ) → ℕ := fun ω => ⌊v ω * Y⌋₊
  obtain ⟨sf, hsf⟩ : ∃ sf : ℕ × (Fin σ.k → ℕ) → ℝ, ∀ ω, sf ω = v ω * Y - j ω :=
    ⟨fun ω => v ω * Y - j ω, fun _ => rfl⟩
  have hvY : ∀ ω ∈ σ.Ω, 0 ≤ v ω * Y ∧ v ω * Y ≤ Y := fun ω hω => by
    obtain ⟨h1, h2⟩ := σ.v_mem hb hω
    exact ⟨by positivity, by nlinarith⟩
  have hjf : ∀ ω ∈ σ.Ω, (j ω : ℝ) ≤ v ω * Y ∧ v ω * Y < j ω + 1 := fun ω hω =>
    ⟨Nat.floor_le (hvY ω hω).1, Nat.lt_floor_add_one _⟩
  have hjM : ∀ ω ∈ σ.Ω, j ω < M := fun ω hω => by
    have h1 := (hjf ω hω).1
    have h2 := (hvY ω hω).2
    have : (j ω : ℝ) < M := by linarith
    exact_mod_cast this
  have hs : ∀ ω ∈ σ.Ω, 0 ≤ sf ω ∧ sf ω ≤ 1 := fun ω hω => by
    have := hjf ω hω; rw [hsf]; constructor <;> linarith
  set γ : ℕ × (Fin σ.k → ℕ) → ℕ × ℕ := fun ω => (σ.A ω % d, j ω)
  set T : Finset (ℕ × ℕ) := range d ×ˢ range M
  set K : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y =>
    e ((a : ℝ) * (x.1 : ℝ) * (y.1 : ℝ) / d) * e ((sZ : ℝ) * (x.2 : ℝ) * (y.2 : ℝ) / M)
  have orth : ∀ y ∈ T, ∀ y' ∈ T, ∑ x ∈ T, K x y * (starRingEnd ℂ) (K x y') =
      if y = y' then ((d * M : ℝ) : ℂ) else 0 := by
    intro y hy y' hy'
    rw [mem_product] at hy hy'
    have o1 := orth_mod a d hd hg y.1 hy.1 y'.1 hy'.1
    have o2 := orth_mod sZ M hMn hsZg y.2 hy.2 y'.2 hy'.2
    have : ∑ x ∈ T, K x y * (starRingEnd ℂ) (K x y') =
        (∑ x ∈ range d, e ((a : ℝ) * (x : ℝ) * (y.1 : ℝ) / d) *
          (starRingEnd ℂ) (e ((a : ℝ) * (x : ℝ) * (y'.1 : ℝ) / d))) *
        (∑ i ∈ range M, e ((sZ : ℝ) * (i : ℝ) * (y.2 : ℝ) / M) *
          (starRingEnd ℂ) (e ((sZ : ℝ) * (i : ℝ) * (y'.2 : ℝ) / M))) := by
      rw [sum_mul_sum, ← sum_product']
      refine sum_congr rfl fun x _ => ?_
      simp only [K, map_mul]; ring
    rw [this, o1, o2]
    rcases y with ⟨y1, y2⟩; rcases y' with ⟨y1', y2'⟩
    by_cases h1 : y1 = y1' <;> by_cases h2 : y2 = y2' <;> simp [h1, h2]
  have bil := bilinear_orth T K (d * M) (by positivity) orth
  have hL1 : 1 ≤ Y := by linarith
  have hdL : (d : ℝ) * Y ≤ X σ.h σ.m ^ (0.9 : ℝ) := by
    have hQ := σ.Q_pos hb
    have h1 : (d : ℝ) * Y ≤ Q σ.h σ.m * (17 * Q σ.h σ.m) := by
      apply mul_le_mul hdQ _ (by positivity) hQ.le
      linarith
    have h2 : Q σ.h σ.m * (17 * Q σ.h σ.m) = 17 * X σ.h σ.m ^ (0.8 : ℝ) := by
      unfold Q
      rw [show X σ.h σ.m ^ (0.4 : ℝ) * (17 * X σ.h σ.m ^ (0.4 : ℝ)) =
        17 * (X σ.h σ.m ^ (0.4 : ℝ) * X σ.h σ.m ^ (0.4 : ℝ)) by ring, ← rpow_add hX]
      norm_num
    have h3 : 17 * X σ.h σ.m ^ (0.8 : ℝ) ≤ X σ.h σ.m ^ (0.9 : ℝ) := by
      have h4 : (17 : ℝ) ≤ X σ.h σ.m ^ (0.1 : ℝ) := by
        calc (17 : ℝ) ≤ ((2 : ℝ) ^ (1900 : ℝ)) ^ (0.1 : ℝ) := by
              rw [← rpow_mul (by norm_num)]; norm_num
          _ ≤ X σ.h σ.m ^ (0.1 : ℝ) := rpow_le_rpow (by positivity) (σ.X_ge hb) (by norm_num)
      calc 17 * X σ.h σ.m ^ (0.8 : ℝ) ≤ X σ.h σ.m ^ (0.1 : ℝ) * X σ.h σ.m ^ (0.8 : ℝ) := by
            gcongr
        _ = X σ.h σ.m ^ (0.9 : ℝ) := by rw [← rpow_add hX]; norm_num
    linarith
  set m : ℝ := 18 * ((d : ℝ) * Y) ^ (-0.89 : ℝ) * σ.Ω.card
  have hm : ∀ x ∈ T, ((σ.Ω.filter (fun ω => γ ω = x)).card : ℝ) ≤ m := by
    intro x hx
    rw [mem_product] at hx
    refine σ.cell_card hj x.1 d Y ((x.2 : ℝ) / Y) hd hL1 hdL _ fun ω hω hp => ⟨?_, ?_, ?_⟩
    · show σ.A ω % d = x.1 % d
      rw [Nat.mod_eq_of_lt (mem_range.mp hx.1)]
      exact congrArg Prod.fst hp
    · have h2 : j ω = x.2 := congrArg Prod.snd hp
      have := (hjf ω hω).1
      rw [h2] at this
      rw [div_le_iff₀ (by linarith)]; exact this
    · have h2 : j ω = x.2 := congrArg Prod.snd hp
      have := (hjf ω hω).2
      rw [h2] at this
      rw [← add_div, le_div_iff₀ (by linarith)]; linarith
  have hγ : ∀ ω ∈ σ.Ω, γ ω ∈ T := fun ω hω =>
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), mem_range.mpr (hjM ω hω)⟩
  have g1 := good_pullback σ.Ω T γ hγ K (√((d : ℝ) * M)) m (Real.sqrt_nonneg _)
    (fun α β => by simpa using bil α β) hm
  have hφ1 : ∀ ω ∈ σ.Ω, |(sZ : ℝ) * j ω / M| ≤ 1 / 8 := fun ω hω => by
    rw [abs_div, abs_mul, hsZabs, one_mul, abs_of_nonneg (by positivity),
      abs_of_pos hM0, div_le_iff₀ hM0]
    have := (hjf ω hω).1; have := (hvY ω hω).2; linarith
  have hsb : ∀ ω ∈ σ.Ω, |sf ω| ≤ 1 := fun ω hω => by
    have := hs ω hω; rw [abs_le]; constructor <;> linarith
  have hφ3 : ∀ ω ∈ σ.Ω, |(sZ : ℝ) * sf ω / M| ≤ 1 / 64 := fun ω hω => by
    rw [abs_div, abs_mul, hsZabs, one_mul, abs_of_pos hM0, div_le_iff₀ hM0]
    have := hsb ω hω; nlinarith
  have g2 := good_e g1 (fun ω => (sZ : ℝ) * j ω / M) sf (1 / 8) 1 hφ1 hsb
  have g3 := good_e g2 sf (fun ω => (sZ : ℝ) * j ω / M) 1 (1 / 8) hsb hφ1
  have g4 := good_e g3 (fun ω => (sZ : ℝ) * sf ω / M) sf (1 / 64) 1 hφ3 hsb
  have hU := σ.U_le_of_good hb (θ := a / d + u / N σ.h σ.m) g4 (fun ω hω ω' hω' => by
    have hvv : u / N σ.h σ.m * ((σ.A ω * σ.A ω' : ℕ) : ℝ) =
        (sZ : ℝ) * (v ω * Y) * (v ω' * Y) / M := by
      have e1 : (sZ : ℝ) * (v ω * Y) * (v ω' * Y) / M = (sZ : ℝ) * v ω * v ω' * (Y * Y) / M := by
        ring
      rw [e1, hY2]
      simp only [v]
      rw [hb.N_eq]
      conv_lhs => rw [hsZ]
      push_cast
      field_simp
    have hvj : ∀ w ∈ σ.Ω, v w * Y = j w + sf w := fun w _ => by rw [hsf]; ring
    have hsplit : ((a : ℝ) / d + u / N σ.h σ.m) * ((σ.A ω * σ.A ω' : ℕ) : ℝ) =
        (a : ℝ) / d * ((σ.A ω * σ.A ω' : ℕ) : ℝ) +
          ((sZ : ℝ) * (j ω : ℝ) * (j ω' : ℝ) / M +
            ((sZ : ℝ) * j ω / M * sf ω' + (sf ω * ((sZ : ℝ) * j ω' / M) +
              (sZ : ℝ) * sf ω / M * sf ω'))) := by
      rw [add_mul, hvv, hvj ω hω, hvj ω' hω']
      field_simp
      ring
    rw [hsplit, decay_e_add, e_mod_d a d _ _ hd, decay_e_add, decay_e_add, decay_e_add]
    simp only [K, γ]
    ring)
  refine hU.trans ?_
  rw [div_le_iff₀ (pow_pos hc 2)]
  have hE0 : 0 ≤ Real.exp (2 * π * (1 / 8) * 1) * Real.exp (2 * π * 1 * (1 / 8)) *
      Real.exp (2 * π * (1 / 64) * 1) := by positivity
  have hn := num_large hd1 hu hY8 hMY hM0.le hE0 exp_large_le
  calc √((d : ℝ) * M) * (m * σ.Ω.card) * Real.exp (2 * π * (1 / 8) * 1) *
        Real.exp (2 * π * 1 * (1 / 8)) * Real.exp (2 * π * (1 / 64) * 1)
      = √((d : ℝ) * M) * (18 * ((d : ℝ) * Y) ^ (-0.89 : ℝ)) *
          (Real.exp (2 * π * (1 / 8) * 1) * Real.exp (2 * π * 1 * (1 / 8)) *
            Real.exp (2 * π * (1 / 64) * 1)) * (σ.Ω.card : ℝ) ^ 2 := by
        rw [show m = 18 * ((d : ℝ) * Y) ^ (-0.89 : ℝ) * σ.Ω.card from rfl]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg _)

end Setup

namespace Setup
variable (σ : Setup)

/-- smaller-full.tex (3). -/
theorem arcDecay (hb : σ.Basic) : σ.ArcDecay := by
  intro a d u hd hdQ hg hu
  have hj := σ.jointBound hb
  by_cases h : |u| < 1
  · exact σ.arcDecay_small hb hj a d u hd hdQ hg h
  · exact σ.arcDecay_large hb hj a d u hd hdQ hg (not_lt.mp h) hu

end Setup

end Young.Filler
