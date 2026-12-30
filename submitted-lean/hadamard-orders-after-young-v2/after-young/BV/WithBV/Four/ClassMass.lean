/- Source: claude-review-four, Young/Review/ClassMass.lean. -/
import WithBV.Four.ModelAssembly

/-!
# (eq:class) of four-density.tex and the CRT summation

`ClassMass` is (eq:class): for every set `T` of odd primes with product
`d <= (log X)^B`, each residue class of `(L, q, p)` modulo `d` with
`p q (L-1)` prime to `d` has `σ`-mass `M0/φ(d)^3` up to `XY/(log X)^A`.
A class modulo `d` is given, through the Chinese remainder theorem, by its
residues modulo each `l ∈ T`. Summing over the failing classes gives
`ModelMass`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- Residues of `(L, q, p)` modulo `l`. -/
def res (l : ℕ) (t : ℕ × ℕ × ℕ) : ZMod l × ZMod l × ZMod l :=
  ((t.1 : ZMod l), (t.2.2 : ZMod l), (pval t : ZMod l))

/-- The allowed residues modulo `l`: `p q (L-1) ≠ 0`. -/
def allowed (l : ℕ) (c : ZMod l × ZMod l × ZMod l) : Prop :=
  c.2.2 ≠ 0 ∧ c.2.1 ≠ 0 ∧ c.1 - 1 ≠ 0

def ClassMass : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ A B : ℕ, ∀ᶠ X : ℝ in atTop, ∃ (σ : ℕ × ℕ × ℕ → ℝ) (M0 : ℝ),
    a*X*Yof X ≤ M0 ∧
    (∀ t ∈ omega X, 0 ≤ σ t ∧ σ t ≤ lam (pval t) * (lam (t.1-1) * lam t.2.2)) ∧
    ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime ∧ l ≠ 2) → (∏ l ∈ T, (l:ℝ)) ≤ log X ^ B →
      ∀ c : (l : T) → ZMod l × ZMod l × ZMod l, (∀ l : T, allowed (l:ℕ) (c l)) →
        |∑ t ∈ (omega X).filter (fun t => ∀ l : T, res l t = c l), σ t -
          M0 / ∏ l ∈ T, ((l:ℝ) - 1)^3| ≤ X*Yof X / log X ^ A

/-- `Local.bad l` is the set of allowed failing residues. -/
theorem mem_bad {l : ℕ} [NeZero l] (c : ZMod l × ZMod l × ZMod l) :
    c ∈ Local.bad l ↔ allowed l c ∧
      (c.2.2 - (c.2.1 - 1) * c.1 = 0 ∨ (c.2.1 + 1) * c.1 - c.2.2 - 2 = 0) := by
  unfold Local.bad allowed
  simp only [mem_filter, mem_univ, true_and, and_assoc]

/-- For a triple of the model sum, failing at `l` is a condition on residues. -/
theorem fails_iff {X : ℝ} {t : ℕ × ℕ × ℕ} (ht : t ∈ omega X) (l : ℕ) :
    fails l t ↔ ((res l t).2.2 - ((res l t).2.1 - 1) * (res l t).1 = 0 ∨
      ((res l t).2.1 + 1) * (res l t).1 - (res l t).2.2 - 2 = 0) := by
  obtain ⟨L, v, q⟩ := t
  obtain ⟨hp8, _⟩ := mem_filter.mp ht
  obtain ⟨hp, ⟨_, hq, hv⟩⟩ := mem_filter.mp hp8
  obtain ⟨-, ⟨L1, L2, v1, v2, -, -, -, -, -⟩⟩ := mem_filter.mp hp
  simp only at L1 L2 v1 v2 hq hv ⊢
  have Y0 := Yof_pos X
  have vL : v < L := by
    have : (v:ℝ) < L := by linarith
    exact_mod_cast this
  have q1 : 1 ≤ q := by omega
  have qL : L ≤ q*L := Nat.le_mul_of_pos_left L (by omega)
  have pe : pval (L, v, q) + L + 1 = q*L + 2*v := by unfold pval key; simp only; omega
  have pz : ((pval (L, v, q) : ℕ) : ZMod l) = (q:ZMod l)*L + 2*v - L - 1 := by
    have := congrArg (fun n : ℕ => (n : ZMod l)) pe
    push_cast at this; linear_combination this
  have e1 : ((2*v-1 : ℕ) : ZMod l) = 2*v - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((2*L-2*v-1 : ℕ) : ZMod l) = 2*L - 2*v - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  unfold fails res
  simp only
  rw [← ZMod.natCast_eq_zero_iff (2*v-1), ← ZMod.natCast_eq_zero_iff (2*L-2*v-1), e1, e2, pz]
  constructor <;> rintro (h | h)
  · left; linear_combination h
  · right; linear_combination h
  · left; linear_combination h
  · right; linear_combination h

/-- On a triple with `σ ≠ 0` the residues modulo a small prime are allowed. -/
theorem allowed_of {X : ℝ} {t : ℕ × ℕ × ℕ} (ht : t ∈ omega X) {l : ℕ} (hl : l.Prime)
    (w : lam (pval t) * (lam (t.1-1) * lam t.2.2) ≠ 0)
    (lp : l < pval t) (lL : l < t.1 - 1) (lq : l < t.2.2) : allowed l (res l t) := by
  have p1 := prime_of_lam_ne (left_ne_zero_of_mul w)
  have p2 := prime_of_lam_ne (left_ne_zero_of_mul (right_ne_zero_of_mul w))
  have p3 := prime_of_lam_ne (right_ne_zero_of_mul (right_ne_zero_of_mul w))
  have nd : ∀ P : ℕ, P.Prime → l < P → ((P : ℕ) : ZMod l) ≠ 0 := by
    intro P hP hlP h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := (Nat.prime_dvd_prime_iff_eq hl hP).mp h
    omega
  unfold allowed res
  refine ⟨nd _ p1 lp, nd _ p3 lq, ?_⟩
  have L1 : 1 ≤ t.1 := by omega
  have := nd _ p2 lL
  rwa [Nat.cast_sub L1, Nat.cast_one] at this

/-- Size facts: the three primes exceed every integer up to `(log X)^12`. -/
theorem sizes : ∀ᶠ X : ℝ in atTop, ∀ t ∈ omega X, ∀ l : ℕ, (l:ℝ) ≤ log X ^ 12 →
    l < pval t ∧ l < t.1 - 1 ∧ l < t.2.2 := by
  have e1 := Recip.polylog_le_exp 12 (K := 2) (c := 1) (by norm_num) (by norm_num)
  have e2 := Recip.polylog_le 12 (K := 20) (by norm_num)
  filter_upwards [e1, e2, eventually_ge_atTop (exp 1024)] with X e1 e2 big
  intro t ht l hl
  have X0 : 0 < X := (exp_pos _).trans_le big
  have lX : 1024 ≤ log X := by simpa using log_le_log (exp_pos _) big
  obtain ⟨hp8, hw⟩ := mem_filter.mp ht
  obtain ⟨hp, -⟩ := mem_filter.mp hp8
  obtain ⟨-, ⟨L1, -, -, -, q1, -, -, -, -⟩⟩ := mem_filter.mp hp
  obtain ⟨-, pX, -, -⟩ := mem_filter.mp hw
  have Y0 := Yof_pos X
  have P12 : 1 ≤ log X ^ 12 := one_le_pow₀ (by linarith)
  -- Y >= exp(sqrt(log X)) >= 2 (log X)^12
  have Ybig : 2 * log X ^ 12 ≤ Yof X := by
    have h1 : exp (1 * √(log X)) ≤ Yof X := by
      unfold Yof; apply exp_le_exp.mpr
      rw [one_mul, sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  -- Y <= sqrt X, so Q/10 >= sqrt X / 10
  have Ysmall : Yof X ≤ √X := by
    have := rpow_half lX
    unfold Yof
    rw [← exp_log (sqrt_pos.mpr X0), log_sqrt X0.le]
    exact exp_le_exp.mpr this
  have sX : √X * √X = X := mul_self_sqrt X0.le
  have s1 : 1 ≤ √X := by nlinarith [sqrt_nonneg X]
  have q2 : √X / 10 ≤ (t.2.2:ℝ) := by
    refine le_trans ?_ q1
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have lt1 : (l:ℝ) < pval t := by nlinarith
  have lt2 : (l:ℝ) + 1 < t.1 := by linarith
  have lt3 : (l:ℝ) < t.2.2 := by linarith
  refine ⟨by exact_mod_cast lt1, ?_, by exact_mod_cast lt3⟩
  have : l + 1 < t.1 := by exact_mod_cast lt2
  omega

theorem rho_eq {l : ℕ} [NeZero l] : Local.rho l = ((Local.bad l).card : ℝ) / ((l:ℝ) - 1)^3 := by
  unfold Local.rho; rw [dif_neg (NeZero.ne l)]

noncomputable def bc (l : ℕ) : ℝ := Local.rho l * ((l:ℝ) - 1)^3

theorem bc_eq {l : ℕ} [NeZero l] (hl : 2 ≤ l) : bc l = ((Local.bad l).card : ℝ) := by
  unfold bc; rw [rho_eq]
  have : (l:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  field_simp

theorem prod_fi (t : ℕ × ℕ × ℕ) (T : Finset ℕ) :
    ∏ l ∈ T, fi t l = if ∀ l ∈ T, fails l t then 1 else 0 := by
  unfold fi
  split
  · rename_i h; exact prod_eq_one fun l hl => by rw [if_pos (h l hl)]
  · rename_i h; push_neg at h
    obtain ⟨l, hl, hf⟩ := h
    exact prod_eq_zero hl (by rw [if_neg hf])

/-- The CRT summation: (eq:class) gives the masses of all failure sets. -/
theorem modelMass_of_class (h : ClassMass) : ModelMass := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨a, ha, fun A B => ?_⟩
  filter_upwards [hc (A + 3*B) B, sizes, eventually_ge_atTop (exp 1)]
    with X ⟨σ, M0, hM0, hσ, hcls⟩ hsz big
  refine ⟨σ, M0, hM0, hσ, fun T hT hprod => ?_⟩
  have X0 : 0 < X := (exp_pos 1).trans_le big
  have lX1 : 1 ≤ log X := by simpa using log_le_log (exp_pos 1) big
  have inst : ∀ l : T, NeZero (l:ℕ) := fun l => ⟨(hT l l.2).1.ne_zero⟩
  set r : ℕ × ℕ × ℕ → ((l : T) → ZMod l × ZMod l × ZMod l) := fun t l => res l t
  set S := Fintype.piFinset (fun l : T => Local.bad (l:ℕ))
  -- the sum over failing triples is the sum over residue tuples in S
  have step1 : ∑ t ∈ omega X, σ t * ∏ l ∈ T, fi t l =
      ∑ t ∈ (omega X).filter (fun t => r t ∈ S), σ t := by
    rw [sum_filter]
    refine sum_congr rfl fun t ht => ?_
    rw [prod_fi]
    by_cases hz : σ t = 0
    · simp [hz]
    · have w : lam (pval t) * (lam (t.1-1) * lam t.2.2) ≠ 0 := by
        have := hσ t ht; intro h0; rw [h0] at this; exact hz (le_antisymm this.2 this.1)
      have iff : (∀ l ∈ T, fails l t) ↔ r t ∈ S := by
        rw [Fintype.mem_piFinset]
        constructor
        · intro hf l
          have al := allowed_of ht (hT l l.2).1 w (hsz t ht l (hT l l.2).2.2).1
            (hsz t ht l (hT l l.2).2.2).2.1 (hsz t ht l (hT l l.2).2.2).2.2
          rw [mem_bad]; exact ⟨al, (fails_iff ht l).mp (hf l l.2)⟩
        · intro hS l hl
          have := hS ⟨l, hl⟩
          rw [mem_bad] at this
          exact (fails_iff ht l).mpr this.2
      by_cases hf : ∀ l ∈ T, fails l t
      · rw [if_pos hf, if_pos (iff.mp hf), mul_one]
      · rw [if_neg hf, if_neg (fun h => hf (iff.mpr h)), mul_zero]
  -- fiberwise over residue tuples
  have step2 : ∑ t ∈ (omega X).filter (fun t => r t ∈ S), σ t =
      ∑ c ∈ S, ∑ t ∈ (omega X).filter (fun t => ∀ l : T, res l t = c l), σ t := by
    rw [← sum_fiberwise_of_maps_to (g := r) (t := S) (fun t ht => (mem_filter.mp ht).2)]
    refine sum_congr rfl fun c hc => ?_
    rw [filter_filter]
    congr 1
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, fun l => by rw [← h2]⟩
    · rintro ⟨h1, h2⟩
      have e : r t = c := funext h2
      exact ⟨h1, e ▸ hc, e⟩
  set D3 := ∏ l ∈ T, ((l:ℝ) - 1)^3
  set ε := X * Yof X / log X ^ (A + 3*B)
  have each : ∀ c ∈ S, |∑ t ∈ (omega X).filter (fun t => ∀ l : T, res l t = c l), σ t -
      M0 / D3| ≤ ε := by
    intro c hc
    refine hcls T (fun l hl => ⟨(hT l hl).1, (hT l hl).2.1⟩) hprod c fun l => ?_
    have := (Fintype.mem_piFinset.mp hc) l
    exact ((mem_bad _).mp this).1
  -- the main term
  have cardS : (S.card : ℝ) = ∏ l ∈ T, bc l := by
    rw [Fintype.card_piFinset]; push_cast
    rw [← prod_coe_sort T bc]
    refine prod_congr rfl fun l _ => ?_
    haveI := inst l
    exact (bc_eq (hT l l.2).1.two_le).symm
  have D30 : 0 < D3 := prod_pos fun l hl => by
    have : (3:ℝ) ≤ l := by
      have := (hT l hl).1.two_le; have := (hT l hl).2.1
      exact_mod_cast (show 3 ≤ l by omega)
    exact pow_pos (by linarith) 3
  have main : (S.card : ℝ) * (M0 / D3) = M0 * ∏ l ∈ T, Local.rho l := by
    rw [cardS]
    have : ∏ l ∈ T, bc l = (∏ l ∈ T, Local.rho l) * D3 := by
      unfold bc; rw [prod_mul_distrib]
    rw [this]; field_simp
  -- the size of S
  have Sle : (S.card : ℝ) ≤ (∏ l ∈ T, (l:ℝ))^3 := by
    rw [cardS, ← prod_pow]
    refine prod_le_prod₀ (fun l hl => ?_) fun l hl => ?_
    · haveI : NeZero l := ⟨(hT l hl).1.ne_zero⟩
      rw [bc_eq (hT l hl).1.two_le]; exact Nat.cast_nonneg _
    haveI : NeZero l := ⟨(hT l hl).1.ne_zero⟩
    rw [bc_eq (hT l hl).1.two_le]
    have : (Local.bad l).card ≤ l^3 := by
      calc (Local.bad l).card ≤ (univ : Finset (ZMod l × ZMod l × ZMod l)).card := card_le_univ _
        _ = l^3 := by simp [ZMod.card]; ring
    exact_mod_cast this
  have P0 : 0 ≤ ∏ l ∈ T, (l:ℝ) := prod_nonneg fun _ _ => by positivity
  have Sε : (S.card : ℝ) * ε ≤ X * Yof X / log X ^ A := by
    have l0 : 0 < log X := by linarith
    have h3 : (∏ l ∈ T, (l:ℝ))^3 ≤ (log X ^ B)^3 := pow_le_pow_left₀ P0 hprod 3
    calc (S.card : ℝ) * ε ≤ (log X ^ B)^3 * ε :=
          mul_le_mul_of_nonneg_right (Sle.trans h3) (div_nonneg (mul_pos X0 (Yof_pos X)).le
            (pow_nonneg l0.le _))
      _ = X * Yof X / log X ^ A := by
          simp only [ε]; rw [pow_add, ← pow_mul]; field_simp; ring
  -- assemble
  rw [step1, step2, ← main]
  have : ∑ c ∈ S, ∑ t ∈ (omega X).filter (fun t => ∀ l : T, res l t = c l), σ t -
      (S.card : ℝ) * (M0 / D3) = ∑ c ∈ S, (∑ t ∈ (omega X).filter
        (fun t => ∀ l : T, res l t = c l), σ t - M0 / D3) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [this]
  calc _ ≤ ∑ c ∈ S, |∑ t ∈ (omega X).filter (fun t => ∀ l : T, res l t = c l), σ t - M0 / D3| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ S, ε := sum_le_sum each
    _ = (S.card : ℝ) * ε := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := Sε

end Young.Review
