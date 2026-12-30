/- Source: claude-six-products, Young/Three/Bridge.lean. -/
import Young.Filler.Bridge

/-!
# three.tex: from (2) with three products to `Products 3`

`Products3` is the body of `Young.Explicit.Products 3` in the current
`~/young-lean` (PacketStep.lean), written out because this copy of the
library predates `Products`.
-/

open Real Finset

namespace Young.Filler

/-- The statement of `Young.Explicit.Products 3`. -/
def Products3 : Prop :=
  ∀ j n : ℕ, 0 < n → Explicit.bits j < n.log2+1 → n.log2+1 ≤ Explicit.bits (j+1) →
    ∃ (k : ℕ) (t r : ℝ) (L : List (List ℕ)),
      (((n.log2+1:ℕ):ℝ)-3)/2 < t ∧ 2*t < ((n.log2+1:ℕ):ℝ) ∧
      64*Real.logb 2 t ≤ r ∧ (k:ℝ)*r ≤ t ∧
      L.length = 3 ∧ (L.map List.prod).sum = n ∧
      ∀ l ∈ L, l.length = 2*k+2 ∧ l.prod ≤ n ∧ ∀ a ∈ l, 0 < a ∧ a < 2^(Explicit.bits j)

namespace Setup
variable (σ : Setup)

theorem integral_eq_pow (q n : ℕ) :
    (∫ x : Explicit.CircleOne, Explicit.exponentialSum σ.S σ.w x ^ q * AddCircle.fourier (-(n:ℤ)) x
      ∂AddCircle.haarAddCircle) = ∫ θ in (0:ℝ)..1, σ.U θ ^ q * e (-(n * θ)) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [σ.expSum_eq, fourier_eq]
  push_cast
  ring_nf

end Setup

theorem products3_of_circlePos (H : ∀ σ : Setup, σ.h = 3 → σ.F = σ.Ffull → σ.CirclePos) :
    Products3 := by
  intro j n hn lo hi
  have large : 3900 < n.log2 + 1 := lt_of_le_of_lt (Explicit.min_bits j) lo
  obtain ⟨σ, h3, rfl, hF⟩ := exists_setup 3 n (Or.inl rfl) large
  have hh := σ.h_cases
  have B := σ.basic
  have rb := r_bits hh large hi
  have pos := H σ h3 hF
  unfold Setup.CirclePos at pos
  rw [h3] at pos
  obtain ⟨L, len, eq, mem⟩ := Explicit.fourier_support σ.S σ.w 3 (-(σ.m : ℤ)) (by
    intro hz
    rw [σ.integral_eq_pow 3 σ.m] at hz
    rw [hz, Complex.zero_re] at pos
    exact lt_irrefl _ pos)
  refine ⟨σ.k, t σ.h σ.m, σ.r', L, t_lo hh large, t_hi hh large, r_lo', B.kr_le, len,
    by omega, fun l hl => ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem l hl)
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  refine ⟨by simp [Setup.pairList, Setup.toList_length]; ring, ?_, ?_⟩
  · rw [σ.pairList_prod]; exact σ.pair_le p hp
  · intro a ha
    simp only [Setup.pairList, List.mem_append] at ha
    have key : 0 < a ∧ a < 2 ^ (2 * σ.r' + 2) := by
      rcases ha with ha | ha
      · exact σ.factor_lt _ h1 a ha
      · exact σ.factor_lt _ h2 a ha
    exact ⟨key.1, key.2.trans_le (Nat.pow_le_pow_right (by norm_num) rb)⟩

end Young.Filler
