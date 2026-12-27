/- Source: claude-review-base, Young/FM/Expand.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.Four.RepAssembly

/-! The fourth moment of `Cc` as a signed sum of `2^8` pattern sums, one for
each choice of prime weights `λλ` or model weights `C_z C_z` in the eight
factors `D_z` (four-density.tex, "Expand with independent v₁,…,v₄"). -/

open Finset

namespace Young.FM
open Young.Review

noncomputable def Aw (L v : ℕ) : ℝ := lam (2*v-1) * lam (2*L-2*v-1)
noncomputable def Bw (z : ℝ) (L v : ℕ) : ℝ := Cz z (2*v-1) * Cz z (2*L-2*v-1)

lemma Dd_eq (z : ℝ) (L v : ℕ) : Dd z L v = Aw L v - Bw z L v := rfl

/-- The factor at position `(i, b)`: `b = false` is `D_z(L, v_i)`,
`b = true` is `D_z(L', v'_i)`. -/
noncomputable def sel (z : ℝ) (S : Finset (Fin 4 × Bool)) (L L' : ℕ) (q : Fin 4 → ℕ × ℕ)
    (k : Fin 4 × Bool) : ℝ :=
  let LL := if k.2 then L' else L
  let v := if k.2 then (q k.1).2 else (q k.1).1
  if k ∈ S then Bw z LL v else Aw LL v

noncomputable def ind (h : ℤ) (q : Fin 4 → ℕ × ℕ) : ℝ :=
  ∏ i, if ((q i).2 : ℤ) - (q i).1 = h then 1 else 0

/-- The pattern sum for the choice `S` of model factors. -/
noncomputable def P (z Y : ℝ) (S : Finset (Fin 4 × Bool)) : ℝ :=
  ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y, lam (L-1) * lam (L'-1) *
    ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y), ind h q * ∏ k, sel z S L L' q k

lemma Cc_pow (z Y : ℝ) (L L' : ℕ) (h : ℤ) :
    Cc z Y L L' h ^ 4 = ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y),
      ind h q * ∏ k : Fin 4 × Bool, (Dd z (if k.2 then L' else L)
        (if k.2 then (q k.1).2 else (q k.1).1)) := by
  have e : Cc z Y L L' h = ∑ x ∈ Vs4 Y ×ˢ Vs4 Y,
      (if ((x.2 : ℤ) - x.1 = h) then 1 else 0) * (Dd z L x.1 * Dd z L' x.2) := by
    unfold Cc
    rw [sum_product]
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    split_ifs <;> simp
  rw [e, ← Fin.prod_const, Finset.prod_univ_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [ind, Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

lemma prod_sub_expand (a b : Fin 4 × Bool → ℝ) :
    ∏ k, (a k - b k) = ∑ S ∈ (univ : Finset (Fin 4 × Bool)).powerset,
      (-1:ℝ) ^ S.card * ∏ k, (if k ∈ S then b k else a k) := by
  have := prod_add (s := (univ : Finset (Fin 4 × Bool))) (f := fun k => -b k) (g := a)
  simp only [neg_add_eq_sub] at this
  rw [show (fun k => a k - b k) = (fun k => -b k + a k) by funext k; ring] at *
  rw [this]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_ite, prod_neg]
  have e1 : (univ : Finset (Fin 4 × Bool)).filter (fun k => k ∈ S) = S := by ext; simp
  have e2 : (univ : Finset (Fin 4 × Bool)).filter (fun k => k ∉ S) = univ \ S := by ext; simp
  rw [e1, e2]; ring

theorem moment_point (z Y : ℝ) (L L' : ℕ) (h : ℤ) :
    lam (L-1) * lam (L'-1) * Cc z Y L L' h ^ 4 =
      ∑ S ∈ (univ : Finset (Fin 4 × Bool)).powerset, (-1:ℝ) ^ S.card *
        (lam (L-1) * lam (L'-1) * ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y),
          ind h q * ∏ k, sel z S L L' q k) := by
  rw [Cc_pow]
  simp_rw [Dd_eq, prod_sub_expand, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun q _ => ?_
  unfold sel
  ring

theorem moment_expand (z Y : ℝ) :
    ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y, lam (L-1) * lam (L'-1) * Cc z Y L L' h ^ 4 =
      ∑ S ∈ (univ : Finset (Fin 4 × Bool)).powerset, (-1:ℝ) ^ S.card * P z Y S := by
  simp_rw [moment_point]
  unfold P
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun L _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun L' _ => ?_
  conv_rhs => rw [Finset.sum_comm]

end Young.FM
