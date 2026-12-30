import Masks.Upper
import Masks.Combine
import Masks.Pack
import Masks.BandChoice
import Masks.Distance

/-! Fixed observation masks for labelled real Hadamard matrices. -/

namespace Masks

/-- Agreement of the matrix convention with the one in the note. -/
theorem signed_gram_iff {n : Nat} (hn : 0 < n) (H : Mat n) :
    H.IsHadamard <->
      (forall i j, H i j = 1 \/ H i j = -1) /\
        H * H.transpose = HSMul.hSMul (n : Real) (1 : Mat n) := by
  constructor
  . intro h
    exact And.intro (fun i j => sq_eq_one_iff.mp (by
      simpa [sq] using (h.apply_mem i j).1)) (by simpa using h.mul_conjTranspose)
  . intro h
    apply Matrix.IsHadamard.of_mul_conjTranspose
    . intro i j
      rcases h.1 i j with a | a <;> simp [a, Unitary.mem_iff]
    . simpa using h.2
    . apply IsRegular.of_ne_zero
      simp [hn.ne']

/-- Lemma 7, with the row degree bound written without division. -/
theorem band_bound :
    exists N : Nat, forall n, N <= n -> 1 < n -> PowTwo n -> Degree.BandBound n := by
  cases bandChoices
  rename_i N hc
  refine Exists.intro N ?_
  intro n hn h1 ht M hno R hR hu E S T hEM hE hs ht' hcap
  have hpos := maskScale_pos h1
  have hr0 : 0 < R := by exact_mod_cast (hpos.trans_le hR)
  have hx : 1 <= bandScale n R := (one_le_div hpos).mpr hR
  let dr := 2 * M.card / R
  have hdeg : forall i, (rowEdges E i).card <= dr := by
    intro i
    apply (Nat.le_div_iff_mul_le hr0).mpr
    rw [mul_comm]
    exact hcap i
  have hdr : (R : Real) * dr <= 2 * M.card := by
    exact_mod_cast Nat.mul_div_le (2 * M.card) R
  rw [mul_comm (bandCoefficient n R)]
  exact band_card_le (hc n hn h1 ht) h1 (e := M.card) hx hu hE hs ht' hdeg hdr
    (fun h => hno (packed_mono hEM h))

/-- Proposition 8, using ranks to assign edges to bands. -/
theorem dyadic_packing :
    exists C : Real, 0 < C /\ forall n : Nat, 2 <= n -> PowTwo n ->
      forall M : Mask n, C * (n : Real)^2 / (Real.log n)^2 < M.card -> Packed M := by
  cases packing bandChoices bandSummation
  rename_i B h
  cases h
  rename_i N hp
  exact all_order_packing hp.1 hp.2

/-- The alternative proof by degree thresholds also works without sorting. -/
theorem dyadic_packing_threshold :
    exists C : Real, 0 < C /\ forall n : Nat, 2 <= n -> PowTwo n ->
      forall M : Mask n, C * (n : Real)^2 / (Real.log n)^2 < M.card -> Packed M := by
  cases band_bound
  rename_i N hb
  cases Degree.packing_of_band_bound hb
  rename_i B h
  cases h
  rename_i N' hp
  exact all_order_packing hp.1 hp.2

/-- The constants do not depend on the target or the order. -/
theorem fixed_masks :
    exists c C : Real, 0 < c /\ 0 < C /\
      (forall n : Nat, 2 <= n -> Young.H n ->
        c * (n : Real)^2 / (Real.log n)^2 <= U n /\ U n <= Umin n) /\
      (forall n : Nat, 2 <= n -> PowTwo n ->
        (Umin n : Real) <= C * n^2 / (Real.log n)^2) := by
  cases dyadic_packing
  rename_i C h
  have hC := h.1
  have hp := h.2
  refine Exists.intro (1/4608) (Exists.intro C (And.intro (by norm_num)
    (And.intro hC (And.intro ?_ (upper_of_packing hp)))))
  intro n hn _
  refine And.intro ?_ (U_le_Umin n)
  apply le_trans _ (U_lower hn)
  exact le_of_eq (by ring)

end Masks
