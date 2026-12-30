import Young.CompressedPaley

/-! Skew conference matrices of order `q + 1` for primes `q ≡ 3 [MOD 4]`. -/

open Matrix

namespace Young

/-- The Paley matrix with its infinity row negated is skew when `q ≡ 3 [MOD 4]`. -/
theorem skewPrime {q : ℕ} (pq : q.Prime) (mq : q ≡ 3 [MOD 4]) :
    ∃ C : Conference (Fin (q+1)) q, ∀ i j, C.mat j i = -C.mat i j := by
  have : Fact q.Prime := ⟨pq⟩
  have m : q % 4 = 3 := mq
  have h : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hm : quadraticChar (ZMod q) (-1) = -1 := by
    rw [quadraticChar_neg_one h, ZMod.card, ZMod.χ₄_nat_three_mod_four m]
  have neg (a b : ZMod q) :
      (quadraticChar (ZMod q) (b - a) : ℝ) = -quadraticChar (ZMod q) (a - b) := by
    rw [show b - a = -1 * (a - b) by ring, map_mul, hm]
    simp
  let e : Fin (q+1) ≃ Option (ZMod q) := Fintype.equivOfCardEq (by simp [ZMod.card])
  let s (i : Option (ZMod q)) : ℝ := if i = none then -1 else 1
  have unit (i : Option (ZMod q)) : s i * s i = 1 := by
    simp only [s]
    split_ifs <;> norm_num
  have skew (i j : Option (ZMod q)) :
      s j * (paley h).mat j i = -(s i * (paley h).mat i j) := by
    cases i <;> cases j <;> simp [s, paley, -quadraticChar_apply]
    exact neg _ _
  refine ⟨⟨Matrix.of fun i j => s (e i) * (paley h).mat (e i) (e j), fun i => ?_,
    fun i j ne => ?_, fun i j => ?_⟩, fun i j => skew _ _⟩
  · simp [(paley h).diag]
  · exact mul_mem (by constructor <;> exact unit _) ((paley h).sign _ _ (e.injective.ne ne))
  · have g : ∑ k, (paley h).mat (e i) (e k) * (paley h).mat (e j) (e k) =
        if i = j then (q : ℝ) else 0 := by
      simpa [e.injective.eq_iff, ZMod.card] using
        (e.sum_comp fun k => (paley h).mat (e i) k * (paley h).mat (e j) k).trans
          ((paley h).gram (e i) (e j))
    have r (k : Fin (q+1)) : s (e i) * (paley h).mat (e i) (e k) *
        (s (e j) * (paley h).mat (e j) (e k)) =
        s (e i) * s (e j) * ((paley h).mat (e i) (e k) * (paley h).mat (e j) (e k)) := by ring
    simp only [of_apply, r]
    rw [← Finset.mul_sum, g]
    by_cases ij : i = j
    · subst ij
      simp [unit]
    · simp [ij]

end Young
