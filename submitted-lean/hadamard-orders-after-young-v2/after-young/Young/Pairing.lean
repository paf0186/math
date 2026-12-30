import Young.Widths

namespace Young

/-- A pair has one entry per label. owner records which row has it. -/
structure Pairs (ι : Type) (N b : ℕ) where
  owner : ι → Fin (2*N) → Bool
  pos : ι → Fin (2*N) → Fin b
  sign : ι → Fin (2*N) → ℝ
  unit : ∀ i k, sign i k ∈ unitary ℝ
  weight : ∀ i a, ∑ k, (if owner i k = a then (1 : ℝ) else 0) = N
  orth : ∀ i j, i ≠ j → ∀ a c : Bool,
    ∑ k, (if owner i k = a ∧ owner j k = c ∧ pos i k = pos j k
      then sign i k * sign j k else 0) = 0

private def coeff (r a : Bool) : ℝ := if r && a then -1 else 1

theorem Pairs.combine {ι : Type} {N b : ℕ} (P : Pairs ι N b)
    (e : Fin (2*N*b) ≃ ι × Bool) : R (2*N) b := by
  refine Rows.toR (ι := ι × Bool)
    ⟨fun x => P.pos x.1, fun x k => coeff x.2 (P.owner x.1 k) * P.sign x.1 k, ?_, ?_⟩ e
  · intro x k
    apply Submonoid.mul_mem _ _ (P.unit x.1 k)
    unfold coeff
    split <;> constructor <;> simp
  · rintro ⟨i,r⟩ ⟨j,s⟩ h
    dsimp only
    by_cases hij : i = j
    · subst j
      have sq (k) : P.sign i k * P.sign i k = 1 := by simpa using (P.unit i k).1
      have eq (k) : coeff r (P.owner i k) * P.sign i k *
          (coeff s (P.owner i k) * P.sign i k) =
          (if P.owner i k = false then (1 : ℝ) else 0) -
          (if P.owner i k = true then (1 : ℝ) else 0) := by
        cases r <;> cases s <;> cases P.owner i k <;> simp_all [coeff]
      simp only [if_true, eq, Finset.sum_sub_distrib, P.weight, sub_self]
    · let f (a c : Bool) (k : Fin (2*N)) :=
        if P.owner i k = a ∧ P.owner j k = c ∧ P.pos i k = P.pos j k
        then P.sign i k * P.sign j k else 0
      have hz (a c) : ∑ k, f a c k = 0 := P.orth i j hij a c
      trans ∑ k, ∑ a : Bool, ∑ c : Bool, coeff r a * coeff s c * f a c k
      · apply Finset.sum_congr rfl
        intro k _
        cases hi : P.owner i k <;> cases hj : P.owner j k <;>
          by_cases he : P.pos i k = P.pos j k <;>
          simp [f, hi, hj, he] <;> ring
      · rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro a _
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, hz]

end Young
