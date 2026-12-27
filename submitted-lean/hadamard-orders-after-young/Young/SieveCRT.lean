import Mathlib

namespace Young.Sieve

/-- Chinese remainder factorization of a full-period sum for two coprime moduli. -/
theorem crt_sum_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) (g k : ℕ → ℝ) :
    (∑ a ∈ Finset.range (m * n), g (a % m) * k (a % n)) =
      (∑ a ∈ Finset.range m, g a) * ∑ a ∈ Finset.range n, k a := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij (fun a => (a % m, a % n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    simp [Nat.mod_lt, hm, hn]
  · intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Prod.mk.injEq] at hab
    exact ((Nat.modEq_and_modEq_iff_modEq_mul h).1 hab).eq_of_lt_of_lt ha hb
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hxy
    refine ⟨Nat.chineseRemainder h x y, ?_, ?_⟩
    · simpa using Nat.chineseRemainder_lt_mul h x y hm.ne' hn.ne'
    · have hc := (Nat.chineseRemainder h x y).2
      exact Prod.ext (Eq.trans hc.1 (Nat.mod_eq_of_lt hxy.1))
        (Eq.trans hc.2 (Nat.mod_eq_of_lt hxy.2))

/-- Full-period factorization over a finite set of primes. -/
theorem crt_sum (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ → ℝ) :
    (∑ a ∈ Finset.range (∏ p ∈ S, p), ∏ p ∈ S, f p (a % p)) =
      ∏ p ∈ S, ∑ a ∈ Finset.range p, f p a := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hpp := hp p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpp (hT q hq)).2 fun e => hpT (e ▸ hq)
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT, ← ih hT,
      ← crt_sum_two hpp.pos (Finset.prod_pos fun q hq => (hT q hq).pos) hc (f p)
        (fun a => ∏ q ∈ T, f q (a % q))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_insert hpT]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [Nat.mod_mod_of_dvd a (Finset.dvd_prod_of_mem (fun q => q) hq)]

end Young.Sieve
