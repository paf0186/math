/- Source: claude-review-four, Young/FD/Rep.lean. -/
import WithBV.FD.Forms
import WithBV.FD.TransferG
import WithBV.FM.PwDef

/-!
# The pattern sums of the fourth moment as box sums

`Pw w z Y S` (claude-review-base, FM/Model2.lean) is the sum over
`x = (L, L', h, v_0..v_3)` in a box of `prod_j W_j(psi_j(x))`, for the
four-density forms `coef`. All constraints of `Pw` are conditions on single
form values: `L in Ls8` on `L - 1`, `v_i in Vs4` on `2v_i - 1`,
`v_i + h in Vs4` on `2(v_i + h) - 1`. The forms `2L - 2v - 1` get only
oddness and a range, which hold automatically.

`mk7`, `vi`, `prod18`, `sum_box_cons`, `box_split`, `box_mk7` are copied
from claude-young-review's Review/Lemma1/Setup.lean (generic parts).
-/

open Finset Real

namespace Young.FD
open Young.Review Young.FM Review.Lemma1

def vi (i : Fin 4) : Fin 7 := ⟨3 + i.val, by omega⟩

def mk7 (L L' h : ℤ) (v : Fin 4 → ℤ) : Fin 7 → ℤ := ![L, L', h, v 0, v 1, v 2, v 3]

theorem prod18 {M : Type*} [CommMonoid M] (f : Fin 18 → M) :
    ∏ j, f j = f 0 * f 1 * ∏ i : Fin 4,
      (f ⟨2 + 4 * i.val, by omega⟩ * f ⟨3 + 4 * i.val, by omega⟩ *
        f ⟨4 + 4 * i.val, by omega⟩ * f ⟨5 + 4 * i.val, by omega⟩) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.prod_univ_four, mul_one]
  simp only [mul_assoc]
  rfl

theorem sum_box_cons {β : Type*} [AddCommMonoid β] {n : ℕ} (S : Finset ℤ)
    (g : (Fin (n + 1) → ℤ) → β) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), g x =
      ∑ a ∈ S, ∑ t ∈ Fintype.piFinset (fun _ : Fin n => S), g (Fin.cons a t) := by
  rw [← sum_product']
  refine sum_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx
    simp [mem_product, Fintype.mem_piFinset, hx, Fin.tail]
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    simp only [Fintype.mem_piFinset]
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro x _; simp
  · intro p _; simp
  · intro x _; simp

theorem box_split {β : Type*} [CommRing β] (N1 : ℕ) (A : ℤ → ℤ → ℤ → β)
    (B : Fin 4 → ℤ → ℤ → ℤ → ℤ → β) :
    ∑ x ∈ boxZ 7 N1, A (x 0) (x 1) (x 2) * ∏ i : Fin 4, B i (x 0) (x 1) (x 2) (x (vi i)) =
      ∑ L ∈ Icc (-(N1 : ℤ)) N1, ∑ L' ∈ Icc (-(N1 : ℤ)) N1, ∑ h ∈ Icc (-(N1 : ℤ)) N1,
        A L L' h * ∏ i : Fin 4, ∑ v ∈ Icc (-(N1 : ℤ)) N1, B i L L' h v := by
  unfold boxZ
  rw [sum_box_cons]; refine sum_congr rfl fun L _ => ?_
  rw [sum_box_cons]; refine sum_congr rfl fun L' _ => ?_
  rw [sum_box_cons]; refine sum_congr rfl fun h _ => ?_
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rfl

theorem box_mk7 {β : Type*} [AddCommMonoid β] (N1 : ℕ) (g : (Fin 7 → ℤ) → β) :
    ∑ x ∈ boxZ 7 N1, g x = ∑ x ∈ boxZ 7 N1, g (mk7 (x 0) (x 1) (x 2) (fun i => x (vi i))) := by
  exact sum_congr rfl fun x _ => congrArg g (funext fun k => by fin_cases k <;> rfl)

theorem psi_slot (L L' h : ℤ) (v : Fin 4 → ℤ) (i : Fin 4) :
    psiZ coef (mk7 L L' h v) ⟨2 + 4 * i.val, by omega⟩ = 2 * v i - 1 ∧
    psiZ coef (mk7 L L' h v) ⟨3 + 4 * i.val, by omega⟩ = 2 * L - 2 * v i - 1 ∧
    psiZ coef (mk7 L L' h v) ⟨4 + 4 * i.val, by omega⟩ = 2 * (v i + h) - 1 ∧
    psiZ coef (mk7 L L' h v) ⟨5 + 4 * i.val, by omega⟩ = 2 * L' - 2 * (v i + h) - 1 := by
  simp only [psiZ, Fin.sum_univ_seven]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;> simp [coef, mk7] <;> ring

theorem psi_01 (L L' h : ℤ) (v : Fin 4 → ℤ) :
    psiZ coef (mk7 L L' h v) 0 = L - 1 ∧ psiZ coef (mk7 L L' h v) 1 = L' - 1 := by
  simp only [psiZ, Fin.sum_univ_seven]
  simp [coef, mk7]

open scoped Classical

/-- Weight on the form `L - 1`: `w(L-1)` with `L in Ls8`. -/
noncomputable def Wl (w : ℕ → ℝ) (Y : ℝ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ (n + 1).toNat ∈ Ls8 Y then (w n.toNat : ℂ) else 0

/-- Weight on a form `2v - 1`: `u(2v-1)` with `v in Vs4`. -/
noncomputable def Wv (u : ℕ → ℝ) (Y : ℝ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ Odd n ∧ ((n + 1) / 2).toNat ∈ Vs4 Y then (u n.toNat : ℂ) else 0

/-- Weight on a form `2L - 2v - 1`: `u(n)` on odd `n` in `(3Y, 5Y]`. -/
noncomputable def Wd (u : ℕ → ℝ) (Y : ℝ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ Odd n ∧ 3 * Y < n ∧ (n:ℝ) ≤ 5 * Y then (u n.toNat : ℂ) else 0

/-- The weight of slot `k`: `C_z` if `k in S`, else `w`. -/
noncomputable def uS (w : ℕ → ℝ) (z : ℝ) (S : Finset (Fin 4 × Bool)) (k : Fin 4 × Bool) :
    ℕ → ℝ := if k ∈ S then Cz z else w

/-- The eighteen weights. -/
noncomputable def Wfd (w : ℕ → ℝ) (z Y : ℝ) (S : Finset (Fin 4 × Bool)) (j : Fin 18) : ℤ → ℂ :=
  if j.val < 2 then Wl w Y else
    let i : Fin 4 := ⟨(j.val - 2) / 4, by omega⟩
    let r := (j.val - 2) % 4
    let u := uS w z S (i, decide (2 ≤ r))
    if r % 2 = 0 then Wv u Y else Wd u Y

theorem Wfd_0 (w : ℕ → ℝ) (z Y : ℝ) (S : Finset (Fin 4 × Bool)) :
    Wfd w z Y S 0 = Wl w Y ∧ Wfd w z Y S 1 = Wl w Y := by
  simp [Wfd]

theorem Wfd_slot (w : ℕ → ℝ) (z Y : ℝ) (S : Finset (Fin 4 × Bool)) (i : Fin 4) :
    Wfd w z Y S ⟨2 + 4 * i.val, by omega⟩ = Wv (uS w z S (i, false)) Y ∧
    Wfd w z Y S ⟨3 + 4 * i.val, by omega⟩ = Wd (uS w z S (i, false)) Y ∧
    Wfd w z Y S ⟨4 + 4 * i.val, by omega⟩ = Wv (uS w z S (i, true)) Y ∧
    Wfd w z Y S ⟨5 + 4 * i.val, by omega⟩ = Wd (uS w z S (i, true)) Y := by
  fin_cases i <;> simp [Wfd]

end Young.FD
