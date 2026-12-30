import Young.CollisionSieve

open Finset
namespace Young.Sieve

theorem largeDivisor_mem {Y l h : ℕ} {z : Pair}
    (hz : z ∈ (admissible Y l).filter fun z => commonDivisor z = h) :
    z.1.1 ∈ Icc Y (2*Y) ∧ z.1.2 ∈ Icc (2*Y) (3*Y) ∧
    z.2.1 ∈ Icc Y (2*Y) ∧ z.2.2 ∈ Icc (2*Y) (3*Y) ∧
    z.1.1 % h = z.2.1 % h ∧ h ∣ slope z.1 ∧ h ∣ slope z.2 := by
  obtain ⟨ha,rfl⟩ := mem_filter.mp hz
  obtain ⟨hp,-,hm⟩ := mem_filter.mp ha
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  obtain ⟨h1,-⟩ := mem_filter.mp h1
  obtain ⟨h2,-⟩ := mem_filter.mp h2
  obtain ⟨a1,b1⟩ := mem_product.mp h1
  obtain ⟨a2,b2⟩ := mem_product.mp h2
  refine ⟨a1,b1,a2,b2,?_,Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
  exact Nat.ModEq.of_dvd ⟨2*2^l, by ring⟩ hm

theorem largeDivisorCount (Y l h : ℕ) (hp : 0 < h) :
    (((admissible Y l).filter fun z => commonDivisor z = h).card:ℝ) ≤
      4096*(Y:ℝ)^4/(h:ℝ)^3 := by
  set S := (admissible Y l).filter fun z => commonDivisor z = h
  rcases S.eq_empty_or_nonempty with he | ⟨z0,hz0⟩
  · rw [he]; simp; positivity
  obtain ⟨a1,b1,-,-,-,d1,-⟩ := largeDivisor_mem hz0
  simp only [mem_Icc, slope] at a1 b1 d1
  have hY : 1 ≤ Y := by
    by_contra hY
    have : z0.1.1 + 2*z0.1.2 = 0 := by omega
    rw [this] at d1
    obtain ⟨ha,rfl⟩ := mem_filter.mp hz0
    obtain ⟨hp',-,-⟩ := mem_filter.mp ha
    obtain ⟨-,h2⟩ := mem_product.mp hp'
    obtain ⟨h2,-⟩ := mem_filter.mp h2
    obtain ⟨a2,b2⟩ := mem_product.mp h2
    simp only [mem_Icc] at a2 b2
    have : slope z0.2 = 0 := by simp only [slope]; omega
    simp [commonDivisor, slope, ‹z0.1.1 + 2*z0.1.2 = 0›] at hp
    omega
  have h8 : h ≤ 8*Y := le_trans (Nat.le_of_dvd (by omega) d1) (by omega)
  set N := 8*Y/h
  have key : S.card ≤ (Icc 0 (2*Y) ×ˢ Icc 0 N ×ˢ Icc 1 N ×ˢ Icc 1 N).card := by
    apply card_le_card_of_injOn
      (fun z : Pair => (z.1.1, z.2.1/h, slope z.1/h, slope z.2/h))
    · intro z hz
      obtain ⟨a1,b1,a2,b2,-,d1,d2⟩ := largeDivisor_mem hz
      simp only [mem_Icc, slope] at a1 b1 a2 b2 d1 d2
      have l1 : 1 ≤ (z.1.1 + 2*z.1.2)/h :=
        (Nat.one_le_div_iff hp).mpr (Nat.le_of_dvd (by omega) d1)
      have l2 : 1 ≤ (z.2.1 + 2*z.2.2)/h :=
        (Nat.one_le_div_iff hp).mpr (Nat.le_of_dvd (by omega) d2)
      have m1 : (z.1.1 + 2*z.1.2)/h ≤ N := Nat.div_le_div_right (by omega)
      have m2 : (z.2.1 + 2*z.2.2)/h ≤ N := Nat.div_le_div_right (by omega)
      have m3 : z.2.1/h ≤ N := Nat.div_le_div_right (by omega)
      simp only [mem_coe, mem_product, mem_Icc, slope]
      exact ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, m3⟩, ⟨l1, m1⟩, ⟨l2, m2⟩⟩
    · intro z hz w hw he
      obtain ⟨-,-,-,-,mz,dz1,dz2⟩ := largeDivisor_mem hz
      obtain ⟨-,-,-,-,mw,dw1,dw2⟩ := largeDivisor_mem hw
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1,e2,e3,e4⟩ := he
      have s1 : slope z.1 = slope w.1 := by
        rw [← Nat.div_mul_cancel dz1, ← Nat.div_mul_cancel dw1, e3]
      have s2 : slope z.2 = slope w.2 := by
        rw [← Nat.div_mul_cancel dz2, ← Nat.div_mul_cancel dw2, e4]
      have u2 : z.2.1 = w.2.1 := by
        rw [← Nat.div_add_mod z.2.1 h, ← Nat.div_add_mod w.2.1 h, e2, ← mz, ← mw, e1]
      simp only [slope] at s1 s2
      obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := z
      obtain ⟨⟨a',b'⟩,⟨c',d'⟩⟩ := w
      simp only at e1 u2 s1 s2
      simp only [Prod.mk.injEq]
      omega
  simp only [card_product, Nat.card_Icc] at key
  have hN : (N:ℝ) ≤ 8*Y/h := by
    have := Nat.cast_div_le (α := ℝ) (m := 8*Y) (n := h)
    simpa using this
  have hh : (0:ℝ) < h := by exact_mod_cast hp
  have hY' : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have h8' : (h:ℝ) ≤ 8*Y := by exact_mod_cast h8
  have hN1 : (N:ℝ) + 1 ≤ 16*Y/h := by
    have : (1:ℝ) ≤ 8*Y/h := by rw [le_div_iff₀ hh]; linarith
    calc (N:ℝ) + 1 ≤ 8*Y/h + 8*Y/h := by linarith
      _ = 16*Y/h := by ring
  have key' : (S.card:ℝ) ≤ (2*Y+1)*((N:ℝ)+1)*((N:ℝ)*N) := by
    have : S.card ≤ (2*Y+1-0)*((N+1-0)*((N+1-1)*(N+1-1))) := key
    simp only [Nat.sub_zero, Nat.add_sub_cancel] at this
    have := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at this
    linarith
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  calc (S.card:ℝ) ≤ (2*Y+1)*((N:ℝ)+1)*((N:ℝ)*N) := key'
    _ ≤ (3*Y)*(16*Y/h)*((8*Y/h)*(8*Y/h)) := by
      gcongr
      · linarith
    _ = 3072*(Y:ℝ)^4/(h:ℝ)^3 := by field_simp; ring
    _ ≤ 4096*(Y:ℝ)^4/(h:ℝ)^3 := by gcongr; norm_num

end Young.Sieve
