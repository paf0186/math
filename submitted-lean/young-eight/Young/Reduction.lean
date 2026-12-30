import Young.Triples

open Finset
namespace Young
namespace Triple
variable {t s : Triple} {k : ℕ}

theorem Valid.common (h : t.Valid (2^k)) (g : s.Valid (2^k)) (eq : t.value = s.value) :
    t.u ≡ s.u [MOD 2 * (t.L.gcd s.L) * 2^k] := by
  let d := t.L.gcd s.L
  have dt : d ∣ t.L := Nat.gcd_dvd_left _ _
  have ds : d ∣ s.L := Nat.gcd_dvd_right _ _
  have odd := (h.ou.add_even (even_two_mul t.v)).of_dvd_nat dt
  have same : t.q*t.L ≡ s.q*s.L [MOD d] := by
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dt t.q)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ds s.q)).symm
  have v : 2*t.v ≡ 2*s.v [MOD d] := same.add_left_cancel (by rw [show t.q*t.L + 2*t.v = s.q*s.L + 2*s.v from eq])
  have u : t.u ≡ s.u [MOD d] := v.add_right_cancel
    ((Nat.modEq_zero_iff_dvd.mpr dt).trans (Nat.modEq_zero_iff_dvd.mpr ds).symm)
  have res (a : Triple) (ha : a.Valid (2^k)) : a.u ≡ a.value [MOD 2*2^k] :=
    (Nat.modEq_iff_dvd' (by have := ha.sideEq; omega)).mpr ha.residue
  have two : t.u ≡ s.u [MOD 2*2^k] := (res t h).trans (eq ▸ (res s g).symm)
  rw [show 2 * (t.L.gcd s.L) * 2^k = d * (2*2^k) by unfold d; ring]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.coprime_two_right.mpr odd).mul_right ((Nat.coprime_two_right.mpr odd).pow_right k))).mp ⟨u,two⟩

end Triple

/-- Every length through x has a dyadic width at most 2^k. -/
def WidthsThrough (x k : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ x → ∃ j ≤ k, R (2*m) (2^j)

theorem WidthsThrough.hadamard {x k v : ℕ} (h : WidthsThrough x k)
    (pos : 0 < v) (le : v ≤ x) (div : 2*2^k ∣ v) : H v := by
  obtain ⟨m, rfl⟩ := div
  have hm := Nat.pos_of_mul_pos_left pos
  obtain ⟨j,hj,A⟩ := h m hm ((Nat.le_mul_of_pos_left _ (by positivity)).trans le)
  rw [mul_comm 2, ← pow_succ]
  exact largePower A (by omega)

/-- Specialization of the four-matrix construction to the three small primes. -/
def PairConstruction : Prop :=
  ∀ (t : Triple) (Δ : ℕ), t.Valid Δ → H t.side → R (8*t.value) t.width

def PrimeData (c : ℝ) (x k : ℕ) : Prop :=
  ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P, Nat.Prime p ∧ Odd p ∧ p ≤ x ∧
    2*2^k ∣ p-1 ∧ ∃ (l : ℕ) (T : Finset Triple), k ≤ l ∧ 0 < T.card ∧
      (c*x*(1/(p:ℝ))) * (T.card + (collisions T).card : ℝ) ≤ (T.card : ℝ)^2 ∧
      ∀ t ∈ T, t.Valid (2^l) ∧ 64*(p*t.value) ≤ x ∧ t.width*2^k ≤ 8*p

theorem supply_of_primeData {x k : ℕ} {c : ℝ} (pair : PairConstruction)
    (pk : WidthsThrough x k) (data : PrimeData c x k) : Supply c x := by
  obtain ⟨P,hs,hp⟩ := data
  refine ⟨P,hs,?_⟩
  intro p h
  obtain ⟨pr,od,px,d,l,T,kl,sz,bd,ok⟩ := hp p h
  have pp := pr.two_le
  have hh := pk.hadamard (v := p-1) (by omega) (by omega) d
  refine ⟨pr,od,eightPrime pr od hh,T.image Triple.value,
    distinctValues (Δ := 2^l) (fun t ht => (ok t ht).1) sz bd, ?_⟩
  intro n hn
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
  obtain ⟨valid,cut,fit⟩ := ok t ht
  have lo := Nat.le_mul_of_pos_left t.value pr.pos
  have pos := valid.odd.pos
  have side : 0 < t.side := by
    have hL : t.L ≤ t.q*t.L := Nat.le_mul_of_pos_left _ valid.pq.pos
    have hv := valid.ov.pos
    unfold Triple.side Triple.value
    unfold Triple.L at *
    omega
  have ha := pk.hadamard side (by have := valid.sideEq; omega)
    ((Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 kl)).trans valid.residue)
  obtain ⟨j,hj,A⟩ := pk (4*t.value) (by omega) (by omega)
  refine ⟨valid.odd,cut,t.width,j,pair t _ valid ha,valid.widthVal,?_,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans fit⟩
  rw [show 8*t.value = 2*(4*t.value) by ring]
  exact A

theorem density_of_primeData (pair : PairConstruction)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, ∃ k, WidthsThrough x k ∧ PrimeData c x k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      δ*x ≤ (oddOrders x).card ∧ δ*x ≤ (orders x).card := by
  obtain ⟨c,hc,x₀,hx⟩ := h
  refine density_of_supply ⟨c,hc,x₀,fun x le => ?_⟩
  obtain ⟨k,pk,prime⟩ := hx x le
  exact supply_of_primeData pair pk prime
end Young
