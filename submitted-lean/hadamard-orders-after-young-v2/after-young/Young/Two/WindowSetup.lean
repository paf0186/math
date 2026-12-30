/- Source: claude-six-products and codex-young-two, Young/Two/WindowSetup.lean. -/
import Young.Two.Replay
import Young.Two.Levels

/-!
The scale in one-window.tex. The shorter filler requires a choice of r other
than ceil(64 log t). The estimates use the lower bound on r and the fact
that b^2 is at most X. The latter also gives r below t/2.
-/

open Real Finset
open Young.Filler (t X N Q FullF t_gt' X_eq' N_eq' logb_two_pow)

namespace Young.Window

noncomputable def slots (x : ℝ) : ℕ := ⌊x / (64 * logb 2 x + 2)⌋₊
noncomputable def height (x : ℝ) : ℝ := x / slots x
noncomputable def scale (x : ℝ) : ℝ := 2 ^ height x
noncomputable def mid (x : ℝ) : ℝ := scale x - scale x / (4 * slots x)
noncomputable def index (x : ℝ) : ℕ := ⌊logb 2 (mid x)⌋₊
noncomputable def dyadic (x : ℝ) : ℕ := ⌊height x⌋₊ - 1
noncomputable def block (x : ℝ) : ℕ := if x ≤ 2 ^ 17 then dyadic x else index x
noncomputable def r (h m : ℕ) : ℕ := block (t h m)
noncomputable def P0 (h m : ℕ) : ℕ := 2 ^ r h m

theorem P0_eq {h m : ℕ} : (P0 h m : ℝ) = 2 ^ r h m := by unfold P0; push_cast; rfl

structure Setup where
  h : ℕ
  m : ℕ
  b : ℕ
  P : Finset ℕ
  h_cases : h = 3 ∨ h = 6
  large : 3900 < m.log2 + 1
  prime : ∀ p ∈ P, p.Prime
  gt : ∀ p ∈ P, P0 h m < p
  le : ∀ p ∈ P, p ≤ b
  b_le : b ≤ 2 * P0 h m
  lower : ∀ p ∈ P, (b : ℝ) * (1 - r h m / (100 * t h m)) ≤ p
  card : (P0 h m : ℝ) / (202 * t h m) ≤ P.card
  /-- The filler values: all of `[D0/2, D0]`, or a subset missing at most 1/16 of it. -/
  F : Finset ℕ
  F_sub : F ⊆ FullF h m b
  F_big : (FullF h m b).card ≤ F.card + (FullF h m b).card / 16

  fit : 2 * logb 2 b ≤ t h m
  r_lo : 64 * logb 2 (t h m) ≤ r h m
  r_ge : 690 ≤ r h m

namespace Setup
variable (σ : Setup)

run_cmd Lean.Elab.Command.liftCoreM <| Replay.check [`Young.Filler.Setup.r', `Young.Filler.Setup.D0, `Young.Filler.Setup.Ffull,
  `Young.Filler.Setup.V, `Young.Filler.Setup.Pi]

structure Basic : Prop where
  t_gt : 1900 < t σ.h σ.m
  X_eq : X σ.h σ.m = 2 ^ t σ.h σ.m
  N_eq : N σ.h σ.m = X σ.h σ.m ^ 2
  r_ge : 690 ≤ σ.r'
  r_lo : 64 * logb 2 (t σ.h σ.m) ≤ σ.r'
  r_hi : (σ.r' : ℝ) ≤ t σ.h σ.m / 2
  P0_lt_b : P0 σ.h σ.m < σ.b
  k_pos : 1 ≤ σ.k
  kr_le : (σ.k : ℝ) * σ.r' ≤ t σ.h σ.m
  b_le_D0 : (σ.b : ℝ) ≤ σ.D0
  D0_lt : σ.D0 < (σ.b : ℝ) ^ 2
  P_nonempty : σ.P.Nonempty
  F_mem : ∀ f ∈ σ.F, σ.D0 / 2 ≤ f ∧ (f : ℝ) ≤ σ.D0
  F_card : σ.D0 / 3 ≤ σ.F.card
  V_mem : ∀ q ∈ σ.Pi, 0.99 ≤ σ.V q ∧ σ.V q ≤ 1

run_cmd Lean.Elab.Command.liftCoreM <| Replay.check [`Young.Filler.Setup.logb_b_pos]

theorem two_le_q : 2 ≤ t σ.h σ.m / logb 2 σ.b :=
  (le_div_iff₀ σ.logb_b_pos).mpr σ.fit

theorem r_upper : (σ.r' : ℝ) ≤ t σ.h σ.m / 2 := by
  linarith [σ.logb_b.1, σ.fit]

run_cmd Lean.Elab.Command.liftCoreM <| Replay.check [`Young.Filler.Setup.b_le_D0', `Young.Filler.Setup.D0_lt',
  `Young.Filler.Setup.kr_le', `Young.Filler.Setup.k_pos']

theorem D0_large : 1000 ≤ σ.D0 := by
  have h : (2 : ℝ) ^ 10 ≤ 2 ^ r σ.h σ.m := pow_le_pow_right₀ (by norm_num) (by
    have := σ.r_ge; omega)
  rw [← P0_eq] at h
  have : (P0 σ.h σ.m : ℝ) < σ.b := by exact_mod_cast σ.P0_lt_b'
  linarith [σ.b_le_D0']

run_cmd Lean.Elab.Command.liftCoreM <| Replay.check [`Young.Filler.Setup.F_mem', `Young.Filler.Setup.F_card']

theorem V_mem' : ∀ q ∈ σ.Pi, 0.99 ≤ σ.V q ∧ σ.V q ≤ 1 := by
  intro q hq
  have mem : ∀ i, q i ∈ σ.P := by
    intro i; exact Fintype.mem_piFinset.mp hq i
  have bp := σ.b_pos
  have bk : (0:ℝ) < (σ.b:ℝ) ^ σ.k := by positivity
  set c := 1 - (σ.r' : ℝ) / (100 * t σ.h σ.m) with hc
  have tp := σ.t_pos
  have rt := σ.r_upper
  have c0 : 0 ≤ c := by
    rw [hc, sub_nonneg, div_le_one (by positivity)]; simp only [r'] at *; linarith
  constructor
  · have lower : (σ.b * c) ^ σ.k ≤ ∏ i, (q i : ℝ) := by
      rw [← Fin.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => σ.lower _ (mem i))
    have bern : 1 + (σ.k : ℝ) * (-((σ.r' : ℝ) / (100 * t σ.h σ.m))) ≤ c ^ σ.k := by
      have := one_add_mul_le_pow (a := -((σ.r' : ℝ) / (100 * t σ.h σ.m)))
        (by
          have : (σ.r' : ℝ) / (100 * t σ.h σ.m) ≤ 1 := by
            rw [div_le_one (by positivity)]; simp only [r'] at *; linarith
          linarith) σ.k
      simpa [hc, sub_eq_add_neg] using this
    have kr : (σ.k : ℝ) * ((σ.r' : ℝ) / (100 * t σ.h σ.m)) ≤ 0.01 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := σ.kr_le'; linarith
    unfold V
    rw [le_div_iff₀ bk]
    calc (0.99:ℝ) * σ.b ^ σ.k ≤ c ^ σ.k * σ.b ^ σ.k := by
          apply mul_le_mul_of_nonneg_right _ bk.le; nlinarith
      _ = (σ.b * c) ^ σ.k := (mul_pow _ _ _).symm.trans (by rw [mul_comm])
      _ ≤ _ := lower
  · unfold V
    rw [div_le_one bk, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => by exact_mod_cast σ.le _ (mem i))

theorem basic : σ.Basic where
  t_gt := t_gt' σ.h_cases σ.large
  X_eq := X_eq' σ.h_cases σ.large
  N_eq := N_eq' σ.h_cases σ.large
  r_ge := σ.r_ge
  r_lo := σ.r_lo
  r_hi := σ.r_upper
  P0_lt_b := σ.P0_lt_b'
  k_pos := σ.k_pos'
  kr_le := σ.kr_le'
  b_le_D0 := σ.b_le_D0'
  D0_lt := σ.D0_lt'
  P_nonempty := σ.P_nonempty'
  F_mem := σ.F_mem'
  F_card := σ.F_card'
  V_mem := σ.V_mem'

noncomputable def withFull : Setup :=
  { σ with F := σ.Ffull, F_sub := subset_refl _, F_big := Nat.le_add_right _ _ }

run_cmd Lean.Elab.Command.liftCoreM <| Replay.check [`Young.Filler.Setup.Tn]

theorem Tn_le_Q (hb : σ.Basic) : (σ.Tn : ℝ) ≤ Q σ.h σ.m := by
  have hr := hb.r_hi
  unfold Q Tn; push_cast
  rw [hb.X_eq, ← rpow_mul (by norm_num), ← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have : (σ.τ : ℝ) ≤ σ.r' / 2 := by
    have : 2 * σ.τ ≤ σ.r' := by unfold τ; omega
    have : (2 * σ.τ : ℕ) ≤ (σ.r' : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  linarith [hb.t_gt]

end Setup
end Young.Window
