/- Source: claude-young-review, Review/Almost/CRTCount.lean. -/
import Mathlib

/-!
# Counting residue pairs by the Chinese remainder theorem

For a finite set `s` of primes with product `W`, the number of pairs
`(a, b)` modulo `W` whose reductions modulo each `p in s` satisfy a local
condition `P p` is the product of the local counts. This is the count
`prod_p K_p(n)` of allowed class pairs in almost.tex Section 5.
-/

open Finset

namespace Review.Almost

theorem crt_count (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (P : ℕ → ℕ → ℕ → Prop)
    [∀ p a b, Decidable (P p a b)] :
    ((range (∏ p ∈ s, p) ×ˢ range (∏ p ∈ s, p)).filter
        (fun ab => ∀ p ∈ s, P p (ab.1 % p) (ab.2 % p))).card =
      ∏ p ∈ s, ((range p ×ˢ range p).filter (fun ab => P p ab.1 ab.2)).card := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert p0 s hp0 ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have pp0 : p0.Prime := hs p0 (mem_insert_self p0 s)
    rw [prod_insert hp0, prod_insert hp0, ← ih hs']
    set W := ∏ p ∈ s, p
    have Wpos : 0 < W := prod_pos fun p hp => (hs' p hp).pos
    have cop : Nat.Coprime p0 W := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes pp0 (hs' q hq)).mpr (fun h => hp0 (h ▸ hq))
    set A := (range p0 ×ˢ range p0).filter (fun ab => P p0 ab.1 ab.2)
    set B := (range W ×ˢ range W).filter (fun ab => ∀ p ∈ s, P p (ab.1 % p) (ab.2 % p))
    rw [← card_product]
    -- the CRT bijection on each coordinate
    have dvdW : ∀ q ∈ s, q ∣ W := fun q hq => dvd_prod_of_mem _ hq
    refine card_bij' (fun ab _ => ((ab.1 % p0, ab.2 % p0), (ab.1 % W, ab.2 % W)))
      (fun cd _ => ((Nat.chineseRemainder cop cd.1.1 cd.2.1 : ℕ),
        (Nat.chineseRemainder cop cd.1.2 cd.2.2 : ℕ))) ?_ ?_ ?_ ?_
    · intro ab hab
      obtain ⟨hr, hP⟩ := mem_filter.mp hab
      have h0 := hP p0 (mem_insert_self p0 s)
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ pp0.pos),
        mem_range.mpr (Nat.mod_lt _ pp0.pos)⟩, h0⟩, mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ Wpos), mem_range.mpr (Nat.mod_lt _ Wpos)⟩, ?_⟩⟩
      intro q hq
      rw [Nat.mod_mod_of_dvd _ (dvdW q hq), Nat.mod_mod_of_dvd _ (dvdW q hq)]
      exact hP q (mem_insert_of_mem hq)
    · intro cd hcd
      obtain ⟨hA, hB⟩ := mem_product.mp hcd
      obtain ⟨hAr, hAP⟩ := mem_filter.mp hA
      obtain ⟨hBr, hBP⟩ := mem_filter.mp hB
      obtain ⟨a0, b0⟩ := mem_product.mp hAr
      obtain ⟨a1, b1⟩ := mem_product.mp hBr
      have hW : p0 * W ≠ 0 := Nat.mul_ne_zero pp0.ne_zero Wpos.ne'
      have c1 := Nat.chineseRemainder_lt_mul cop cd.1.1 cd.2.1 pp0.ne_zero Wpos.ne'
      have c2 := Nat.chineseRemainder_lt_mul cop cd.1.2 cd.2.2 pp0.ne_zero Wpos.ne'
      have m1 := (Nat.chineseRemainder cop cd.1.1 cd.2.1).2
      have m2 := (Nat.chineseRemainder cop cd.1.2 cd.2.2).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr c1, mem_range.mpr c2⟩, ?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · rw [m1.1, m2.1, Nat.mod_eq_of_lt (mem_range.mp a0), Nat.mod_eq_of_lt (mem_range.mp b0)]
        exact hAP
      · have e1 : (Nat.chineseRemainder cop cd.1.1 cd.2.1 : ℕ) % q = cd.2.1 % q := by
          rw [← Nat.mod_mod_of_dvd _ (dvdW q hq), m1.2, Nat.mod_eq_of_lt (mem_range.mp a1)]
        have e2 : (Nat.chineseRemainder cop cd.1.2 cd.2.2 : ℕ) % q = cd.2.2 % q := by
          rw [← Nat.mod_mod_of_dvd _ (dvdW q hq), m2.2, Nat.mod_eq_of_lt (mem_range.mp b1)]
        rw [e1, e2]; exact hBP q hq
    · intro ab hab
      obtain ⟨hr, -⟩ := mem_filter.mp hab
      obtain ⟨ha, hb⟩ := mem_product.mp hr
      have e : ∀ x, x < p0 * W → (Nat.chineseRemainder cop (x % p0) (x % W) : ℕ) = x := by
        intro x hx
        have h := Nat.chineseRemainder_modEq_unique cop (a := x % p0) (b := x % W) (z := x)
          (Nat.mod_modEq x p0).symm (Nat.mod_modEq x W).symm
        have := Nat.chineseRemainder_lt_mul cop (x % p0) (x % W) pp0.ne_zero Wpos.ne'
        exact Nat.ModEq.eq_of_lt_of_lt h.symm this hx
      simp only
      rw [e _ (mem_range.mp ha), e _ (mem_range.mp hb)]
    · intro cd hcd
      obtain ⟨hA, hB⟩ := mem_product.mp hcd
      obtain ⟨a0, b0⟩ := mem_product.mp (mem_filter.mp hA).1
      obtain ⟨a1, b1⟩ := mem_product.mp (mem_filter.mp hB).1
      have m1 := (Nat.chineseRemainder cop cd.1.1 cd.2.1).2
      have m2 := (Nat.chineseRemainder cop cd.1.2 cd.2.2).2
      simp only
      rw [m1.1, m1.2, m2.1, m2.2, Nat.mod_eq_of_lt (mem_range.mp a0),
        Nat.mod_eq_of_lt (mem_range.mp b0), Nat.mod_eq_of_lt (mem_range.mp a1),
        Nat.mod_eq_of_lt (mem_range.mp b1)]

end Review.Almost
