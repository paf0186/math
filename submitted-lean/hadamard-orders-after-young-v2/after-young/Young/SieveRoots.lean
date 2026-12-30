import Young.ElementarySieve

open Finset
namespace Young.Sieve

theorem root {p A : ℕ} (a : ℕ) (pr : p.Prime) (ha : ¬p ∣ A) :
    ∃ r < p, ∀ t : ℕ, t%p = r ↔ p ∣ a+A*t := by
  let f : Fin p → Fin p := fun t => ⟨(a+A*t.val)%p,Nat.mod_lt _ pr.pos⟩
  have inj : Function.Injective f := by
    intro t u eq
    have mod : a+A*t.val ≡ a+A*u.val [MOD p] := congrArg Fin.val eq
    have tu := Nat.ModEq.cancel_left_of_coprime (pr.coprime_iff_not_dvd.mpr ha).gcd_eq_one
      (Nat.ModEq.add_left_cancel' a mod)
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt t.isLt,Nat.mod_eq_of_lt u.isLt] using tu)
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective inj ⟨0,pr.pos⟩
  refine ⟨r.val,r.isLt,fun t => ?_⟩
  have eq : (a+A*r.val)%p = 0 := congrArg Fin.val hr
  rw [Nat.dvd_iff_mod_eq_zero,← eq]
  constructor
  · intro h
    have m : t ≡ r.val [MOD p] := h.trans (Nat.mod_eq_of_lt r.isLt).symm
    exact (m.mul_left A).add_left a
  · intro h
    have m := Nat.ModEq.cancel_left_of_coprime (pr.coprime_iff_not_dvd.mpr ha).gcd_eq_one
      (Nat.ModEq.add_left_cancel' a (show a+A*t ≡ a+A*r.val [MOD p] from h))
    exact Eq.trans m (Nat.mod_eq_of_lt r.isLt)

theorem roots_pair {p A B a b : ℕ} (pr : p.Prime) (ha : ¬p ∣ A) (hb : ¬p ∣ B)
    (det : ¬ (A*b ≡ B*a [MOD p])) :
    ∃ S : Finset ℕ, S ⊆ range p ∧ S.card = 2 ∧ ∀ t : ℕ, t%p ∈ S ↔ p ∣ a+A*t ∨ p ∣ b+B*t := by
  obtain ⟨r,rl,hr⟩ := root a pr ha
  obtain ⟨s,sl,hs⟩ := root b pr hb
  have ne : r ≠ s := by
    intro e
    subst s
    have x := (hr r).mp (Nat.mod_eq_of_lt rl)
    have y := (hs r).mp (Nat.mod_eq_of_lt rl)
    have u : A*(b+B*r) ≡ B*(a+A*r) [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right y A)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right x B)).symm
    rw [mul_add,mul_add,mul_left_comm A B r] at u
    exact det (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) u)
  refine ⟨{r,s},?_,by simp [ne],fun t => by simp [hr t,hs t]⟩
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact mem_range.mpr rl
  · exact mem_range.mpr sl

theorem affine_pair {n N K a b A B : ℕ} (hn : 5 ≤ n) (kp : 0 < K) (room : n^32 ≤ N)
    (regular : ∀ p ∈ sievePrimes n, ¬p ∣ K →
      ¬p ∣ A ∧ ¬p ∣ B ∧ ¬ (A*b ≡ B*a [MOD p]))
    (U : Finset ℕ) (sub : U ⊆ range N)
    (good : ∀ t ∈ U, (a+A*t).Prime ∧ n < a+A*t ∧ (b+B*t).Prime ∧ n < b+B*t) :
    (U.card:ℝ)*(Real.log n/3)^2 ≤ 4*N*G K := by
  have roots (p : ℕ) (hp : p ∈ sievePrimes n) (nd : ¬p ∣ K) := by
    obtain ⟨ha,hb,det⟩ := regular p hp nd
    exact roots_pair (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2 ha hb det
  choose! bad subB size char using roots
  refine elementary_sieve hn kp (by decide) (by decide) room bad ?_ U sub ?_
  · exact fun p hp nd => ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2,subB p hp nd,size p hp nd⟩
  intro t ht p hp nd he
  obtain ⟨pa,la,pb,lb⟩ := good t ht
  obtain ⟨pn,pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  rcases (char p hp nd t).mp he with h|h
  · exact (pn.trans_lt la).ne ((Nat.prime_dvd_prime_iff_eq pr pa).mp h)
  · exact (pn.trans_lt lb).ne ((Nat.prime_dvd_prime_iff_eq pr pb).mp h)

end Young.Sieve
