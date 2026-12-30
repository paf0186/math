import Young.SieveTruncate

open Finset
namespace Young.Sieve

noncomputable def localWeight (j p : ℕ) := (j:ℝ)/((p:ℝ)-j)

noncomputable def test (bad : ℕ → Finset ℕ) (j p a : ℕ) : ℝ :=
  if a ∈ bad p then -1 else localWeight j p

noncomputable def probe (bad : ℕ → Finset ℕ) (j : ℕ) (S : Finset ℕ) (a : ℕ) :=
  ∏ p ∈ S, test bad j p (a%p)

def Allowed (bad : ℕ → Finset ℕ) (j p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ bad p ⊆ range p ∧ (bad p).card = j

variable {bad : ℕ → Finset ℕ} {j p : ℕ}

theorem probe_value {S : Finset ℕ} {a : ℕ} (ha : ∀ p ∈ S, a%p ∉ bad p) :
    probe bad j S a = W j S := by
  exact prod_congr rfl (fun p hp => if_neg (ha p hp))

theorem probe_abs {S : Finset ℕ} (ok : ∀ p ∈ S, Allowed bad j p) (hi : j ≤ 2) (a : ℕ) :
    |probe bad j S a| ≤ 1 := by
  rw [probe, Finset.abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro p hp
  have big := (ok p hp).2.1
  have le : 2*(j:ℝ) ≤ p := by exact_mod_cast (show 2*j ≤ p by omega)
  have pos : (j:ℝ) < p := by exact_mod_cast (show j < p by omega)
  unfold test localWeight
  split
  · norm_num
  rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith)),div_le_iff₀ (by linarith)]
  linarith

theorem test_moments (ok : Allowed bad j p) (hi : j ≤ 2) :
    (∑ a ∈ range p, test bad j p a) = 0 ∧
    (∑ a ∈ range p, test bad j p a * test bad j p a) = p*localWeight j p := by
  obtain ⟨_,big,sub,card⟩ := ok
  have pos : (j:ℝ) < p := by exact_mod_cast (show j < p by omega)
  have den := (sub_pos.mpr pos).ne'
  have split (f : ℝ → ℝ) : (∑ a ∈ range p, f (test bad j p a)) =
      j*f (-1) + ((p:ℝ)-j)*f (localWeight j p) := by
    rw [← sum_sdiff sub,add_comm]
    have rest : #(range p \ bad p) = p-j := by rw [card_sdiff_of_subset sub,card_range,card]
    rw [sum_congr (s₂ := bad p) rfl (g := fun _ => f (-1))
          (fun a ha => by simp [test,ha]),
        sum_congr (s₂ := range p \ bad p) rfl (g := fun _ => f (localWeight j p))
          (fun a ha => by simp [test,(mem_sdiff.mp ha).2])]
    simp [rest,card,Nat.cast_sub (show j ≤ p by omega)]
  constructor
  · rw [split (fun x => x)]
    unfold localWeight
    field_simp
    ring
  · rw [split (fun x => x*x)]
    unfold localWeight
    field_simp
    ring

end Young.Sieve
