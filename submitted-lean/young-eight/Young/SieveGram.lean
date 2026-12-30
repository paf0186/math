import Young.SieveLocal
import Young.SieveCRT
import Young.SievePeriodic

open Finset
namespace Young.Sieve

variable {bad : ℕ → Finset ℕ} {j : ℕ} {S T : Finset ℕ}

def period (S : Finset ℕ) := ∏ p ∈ S, p

theorem probe_period {m : ℕ} (h : period S ∣ m) (a : ℕ) :
    probe bad j S (a+m) = probe bad j S a := by
  apply prod_congr rfl
  intro p hp
  have dv : p ∣ m := (dvd_prod_of_mem (fun x => x) hp).trans h
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,add_zero,Nat.mod_mod]

theorem probe_extend (bad : ℕ → Finset ℕ) (j a : ℕ) (sub : S ⊆ T) :
    probe bad j S a = ∏ p ∈ T, if p ∈ S then test bad j p (a%p) else 1 := by
  rw [← prod_filter,show T.filter (· ∈ S) = S by ext p; simp; exact fun h => sub h]
  rfl

theorem probe_mean (hs : ∀ p ∈ S, Allowed bad j p) (ht : ∀ p ∈ T, Allowed bad j p)
    (hi : j ≤ 2) :
    ∑ a ∈ range (period (S ∪ T)), probe bad j S a * probe bad j T a =
      (period (S ∪ T):ℝ) * (if S = T then W j S else 0) := by
  have pr : ∀ p ∈ S ∪ T, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact (hs p h).1
    · exact (ht p h).1
  let f (p a : ℕ) := (if p ∈ S then test bad j p a else 1) *
    (if p ∈ T then test bad j p a else 1)
  have row (a : ℕ) : probe bad j S a * probe bad j T a =
      ∏ p ∈ S ∪ T, f p (a%p) := by
    rw [probe_extend bad j a (subset_union_left (s₁ := S) (s₂ := T)),
        probe_extend bad j a (subset_union_right (s₁ := S) (s₂ := T)),← prod_mul_distrib]
  simp_rw [row]
  rw [period,crt_sum _ pr f]
  by_cases eq : S = T
  · subst T
    rw [if_pos rfl,union_idempotent,Nat.cast_prod,W,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    simpa [f,hp,localWeight] using (test_moments (hs p hp) hi).2
  rw [if_neg eq,mul_zero]
  have diff : ∃ p, ¬(p ∈ S ↔ p ∈ T) := by
    by_contra! h
    exact eq (Finset.ext h)
  obtain ⟨p,hp⟩ := diff
  by_cases h : p ∈ S
  · have no : p ∉ T := fun t => hp (iff_of_true h t)
    apply prod_eq_zero (mem_union_left T h)
    simpa [f,h,no] using (test_moments (hs p h) hi).1
  · have yes : p ∈ T := by by_contra no; exact hp (iff_of_false h no)
    apply prod_eq_zero (mem_union_right S yes)
    simpa [f,h,yes] using (test_moments (ht p yes) hi).1

theorem probe_gram (hs : ∀ p ∈ S, Allowed bad j p) (ht : ∀ p ∈ T, Allowed bad j p)
    (hi : j ≤ 2) {D : ℕ} (ds : period S ≤ D) (dt : period T ≤ D) (N : ℕ) :
    (∑ a ∈ range N, probe bad j S a * probe bad j T a) ≤
      (if S = T then (N:ℝ)*W j S else 0) + (D:ℝ)^2 := by
  have pr : ∀ p ∈ S ∪ T, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact (hs p h).1
    · exact (ht p h).1
  have pos := prod_pos (s := S ∪ T) (f := fun p => p) (fun p hp => (pr p hp).pos)
  have bound : period (S ∪ T) ≤ D^2 := by
    have dv : period (S ∪ T) ∣ period S * period T :=
      ⟨period (S ∩ T), (prod_union_inter (f := fun x => x)).symm⟩
    have pos' : 0 < period S * period T :=
      Nat.mul_pos (prod_pos fun p hp => (hs p hp).1.pos) (prod_pos fun p hp => (ht p hp).1.pos)
    rw [sq]
    exact (Nat.le_of_dvd pos' dv).trans (Nat.mul_le_mul ds dt)
  have ws : 0 ≤ W j S := W_nonneg (fun p hp => by have := (hs p hp).2.1; omega)
  have h := periodic_sum_le pos (fun a => probe bad j S a * probe bad j T a)
    (fun a => by
      rw [probe_period (S := S) (prod_dvd_prod_of_subset _ _ _ subset_union_left),
          probe_period (S := T) (prod_dvd_prod_of_subset _ _ _ subset_union_right)])
    (fun a => by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_one₀ (probe_abs hs hi a) (abs_nonneg _) (probe_abs ht hi a))
    _ (by split <;> simp [ws]) (probe_mean hs ht hi) N
  rw [mul_ite,mul_zero] at h
  exact h.trans (add_le_add_right (by exact_mod_cast bound) _)

end Young.Sieve
