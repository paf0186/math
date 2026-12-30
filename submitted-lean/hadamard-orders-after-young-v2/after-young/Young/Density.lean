import Young.Counting

open Finset
namespace Young
open scoped Classical

noncomputable def oddOrders (x : ℕ) :=
  (Icc 1 x).filter fun m => Odd m ∧ H (64*m)

noncomputable def orders (x : ℕ) := (Icc 1 x).filter H

/-- Finite input to the last counting step, with the scale already chosen. -/
def Supply (c : ℝ) (x : ℕ) : Prop :=
  ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P, Nat.Prime p ∧ Odd p ∧ H (8*p) ∧
    ∃ S : Finset ℕ, c * x * (1 / (p:ℝ)) ≤ S.card ∧
      ∀ n ∈ S, Odd n ∧ 64*(p*n) ≤ x ∧
        ∃ b j : ℕ, R (8*n) b ∧ ¬16 ∣ b ∧ R (8*n) (2^j) ∧ b*2^j ≤ 8*p

theorem gcd_width {b j : ℕ} (hb : ¬16 ∣ b) : b.gcd (2^j) ∣ 8 := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right b (2^j))
  rw [hk]
  have h : k ≤ 3 := by
    by_contra! h
    apply hb
    have hd := Nat.gcd_dvd_left b (2^j)
    rw [hk] at hd
    exact (Nat.pow_dvd_pow 2 (show 4 ≤ k by omega)).trans hd
  exact Nat.pow_dvd_pow 2 h

theorem finite_density {c : ℝ} {x : ℕ} (hc : 0 < c) (hx : 0 < x) (hs : Supply c x) :
    c^2 / 2 * x ≤ (oddOrders x).card ∧ c^2 / 2 * x ≤ (orders x).card := by
  obtain ⟨P, hsum, hp⟩ := hs
  let T := (oddOrders x).filter fun m => 64*m ≤ x
  have sub : T ⊆ Icc 1 x := (filter_subset _ _).trans (filter_subset _ _)
  have lower : c^2 / 2 * x ≤ T.card := by
    apply count sub (fun p h => (hp p h).1) hsum hc hx
    intro p h
    obtain ⟨prime, po, ph, S, size, good⟩ := hp p h
    have incl : S.image (p * ·) ⊆ T.filter (p ∣ ·) := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      obtain ⟨no, le, b, j, wb, val, wd, fit⟩ := good n hn
      have odd := po.mul no
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨odd.pos, by omega⟩, odd, order64 wb wd (gcd_width val) fit ph⟩, le⟩,
        dvd_mul_right p n⟩
    have card := card_le_card incl
    rw [card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left prime.pos he)] at card
    exact size.trans (by exact_mod_cast card)
  have incl : T.image (64 * ·) ⊆ orders x := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hv
    obtain ⟨ho, le⟩ := mem_filter.mp hm
    obtain ⟨_, odd, hh⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by decide) odd.pos, le⟩, hh⟩
  have card := card_le_card incl
  rw [card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) he)] at card
  have sub' : T ⊆ oddOrders x := filter_subset _ _
  exact ⟨lower.trans (by exact_mod_cast card_le_card sub'), lower.trans (by exact_mod_cast card)⟩

theorem density_of_supply (hs : ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, Supply c x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      δ * x ≤ (oddOrders x).card ∧ δ * x ≤ (orders x).card := by
  obtain ⟨c, hc, x₀, h⟩ := hs
  exact ⟨c^2 / 2, by positivity, x₀ + 1,
    fun x hx => finite_density hc (by omega) (h x (by omega))⟩

end Young
