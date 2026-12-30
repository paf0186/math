import Young.Widths
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp

open Matrix Finset
namespace Young
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem corr (h : ringChar F ≠ 2) (i j : F) (ne : i ≠ j) :
    ∑ k, quadraticChar F (i-k) * quadraticChar F (j-k) = -1 := by
  let e := (Equiv.subLeft j).trans ((Equiv.inv F).trans
    ((Equiv.mulLeft₀ (i-j) (sub_ne_zero.mpr ne)).trans (Equiv.addLeft 1)))
  have eq (k : F) : quadraticChar F (i-k) * quadraticChar F (j-k) =
      quadraticChar F (e k) - if k = j then 1 else 0 := by
    change _ = quadraticChar F (1 + (i-j)*(j-k)⁻¹) - _
    by_cases he : k = j
    · subst k; simp
    have hn : j-k ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    rw [if_neg he, sub_zero, ← map_mul,
      show (i-k)*(j-k) = (1 + (i-j)*(j-k)⁻¹)*(j-k)^2 by field_simp; ring,
      map_mul, quadraticChar_sq_one' hn, mul_one]
  simp_rw [eq]
  rw [sum_sub_distrib, Equiv.sum_comp e (quadraticChar F), quadraticChar_sum_zero h]
  simp

structure Conference (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ) where
  mat : Matrix ι ι ℝ
  diag : ∀ i, mat i i = 0
  sign : ∀ i j, i ≠ j → mat i j ∈ unitary ℝ
  gram : ∀ i j, ∑ k, mat i k * mat j k = if i = j then (p : ℝ) else 0

noncomputable def paley (h : ringChar F ≠ 2) : Conference (Option F) (Fintype.card F) := by
  let C : Matrix (Option F) (Option F) ℝ := Matrix.of fun i j =>
    match i,j with
    | none,none => 0
    | some a,some b => (quadraticChar F (a-b) : ℝ)
    | _,_ => 1
  have hz (i : F) : ∑ k, (quadraticChar F (i-k) : ℝ) = 0 := by
    exact_mod_cast ((Equiv.subLeft i).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero h)
  have sq (i j : F) (ne : i ≠ j) :
      (quadraticChar F (i-j) : ℝ) * quadraticChar F (i-j) = 1 := by
    rw [← pow_two]
    exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr ne)
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro (_|i) <;> simp [C]
  · rintro (_|i) (_|j) he <;> simp [C] at he ⊢
    constructor <;> simpa using sq i j he
  · rintro (_|i) (_|j) <;> simp [C, Fintype.sum_option, hz, -quadraticChar_apply]
    by_cases he : i = j
    · subst j
      have eq (k : F) : (quadraticChar F (i-k) : ℝ) * quadraticChar F (i-k) =
          1 - if k = i then 1 else 0 := by
        by_cases hk : k = i
        · subst k; simp
        simp [hk, -quadraticChar_apply, sq i k (Ne.symm hk)]
      simp [eq, sum_sub_distrib, -quadraticChar_apply]
    · have hc : ∑ k, (quadraticChar F (i-k) : ℝ) * quadraticChar F (j-k) = -1 := by
        exact_mod_cast corr h i j he
      simp [hc, he, -quadraticChar_apply]

theorem primeConference {p : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (ι : Type) [Fintype ι] [DecidableEq ι] (hc : Fintype.card ι = p+1) :
    Nonempty (Conference ι p) := by
  let : Fact p.Prime := ⟨hp⟩
  let e : ι ≃ Option (ZMod p) := Fintype.equivOfCardEq (by simp [hc, ZMod.card])
  let A := paley (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; intro he; subst p; exact (by decide : ¬Odd 2) ho)
  refine ⟨⟨Matrix.of fun i j => A.mat (e i) (e j), fun i => A.diag _, fun i j he =>
    A.sign _ _ (e.injective.ne he), ?_⟩⟩
  intro i j
  simpa [e.injective.eq_iff, ZMod.card] using
    (e.sum_comp (fun k => A.mat (e i) k * A.mat (e j) k)).trans (A.gram (e i) (e j))

end Young
