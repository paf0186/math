/- Source: claude-review-base, Young/WS/Lemma52.lean. -/
import Young.WS.Final

/-! Young 2612.08633, Lemma 5.2 for integer linear forms: the weighted sum
of `G(|x - z|)^J` over `x` in a residue class, `|x| ≤ R0`, with one or two
forms prime and above `n`. Shift to naturals and apply `weighted_sum`. -/

open Finset

namespace Young.Sieve

lemma lin_pos {a b : ℤ} {R0 X x : ℕ} (ha : 0 < a) (h : 0 < a * ((X:ℤ) - R0) + b) (hx : X ≤ x) :
    0 < a * ((x:ℤ) - R0) + b := by
  have : a * (X:ℤ) ≤ a * x := mul_le_mul_of_nonneg_left (by exact_mod_cast hx) ha.le
  nlinarith

lemma affine_toNat {a b : ℤ} {R0 X : ℕ} (ha : 0 < a) (h : 0 < a * ((X:ℤ) - R0) + b) :
    Affine (fun x : ℕ => (a * ((x:ℤ) - R0) + b).toNat) a.toNat X := by
  intro x t hx
  have p1 := lin_pos ha h hx
  have p2 := lin_pos ha h (show X ≤ x + t by omega)
  apply Int.ofNat_inj.mp
  simp only
  rw [Int.toNat_of_nonneg p2.le]
  push_cast
  rw [Int.toNat_of_nonneg p1.le, Int.toNat_of_nonneg ha.le]
  ring

/-- Shift `x ↦ x + R0` from integers to naturals. -/
lemma shift_facts {S : Finset ℤ} {R0 m : ℕ} {z : ℤ}
    (inside : ∀ x ∈ S, -(R0:ℤ) ≤ x ∧ x ≤ R0) (hz : -(R0:ℤ) ≤ z ∧ z ≤ R0)
    (cong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [ZMOD m]) (J : ℕ) :
    (∑ x ∈ S, G (x - z).natAbs ^ J =
      ∑ x' ∈ S.image (fun x : ℤ => (x + R0).toNat), G (dist' x' (z + R0).toNat) ^ J) ∧
    (∀ x' ∈ S.image (fun x : ℤ => (x + R0).toNat), ∀ y' ∈ S.image (fun x : ℤ => (x + R0).toNat),
      x' ≡ y' [MOD m]) ∧
    (∀ x' ∈ S.image (fun x : ℤ => (x + R0).toNat), x' ≤ 2 * R0 ∧ dist' x' (z + R0).toNat ≤ 2 * R0 + 1) ∧
    (S.image (fun x : ℤ => (x + R0).toNat)).card = S.card := by
  have inj : Set.InjOn (fun x : ℤ => (x + R0).toNat) S := by
    intro x hx y hy e; have := inside x hx; have := inside y hy; simp only at e; omega
  refine ⟨?_, ?_, ?_, card_image_of_injOn inj⟩
  · rw [sum_image inj]
    refine sum_congr rfl fun x hx => ?_
    have := inside x hx
    congr 2; simp only [dist']; omega
  · intro x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    have := inside x hx; have := inside y hy
    apply Int.natCast_modEq_iff.mp
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact (cong x hx y hy).add_right _
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    have := inside x hx
    constructor
    · omega
    · simp only [dist']; omega

/-- Lemma 5.2, two forms, on a symmetric integer interval. -/
theorem core_two {J : ℕ} {Cw : ℝ} {kw : ℕ} (ws : WSProp J Cw kw) (hCw : 0 ≤ Cw)
    {n m E R0 : ℕ} {a1 a2 b1 b2 z : ℤ} (hn : 5 ≤ n) (hm : 0 < m) (hE : 0 < E)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hD : a2 * b1 - a1 * b2 ≠ 0)
    (room : n^32 * (m*E) ≤ 2*R0) (S : Finset ℤ)
    (inside : ∀ x ∈ S, -(R0:ℤ) ≤ x ∧ x ≤ R0) (hz : -(R0:ℤ) ≤ z ∧ z ≤ R0)
    (cong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [ZMOD m])
    (good : ∀ x ∈ S, (a1*x+b1).natAbs.Prime ∧ (n:ℤ) < a1*x+b1 ∧
      (a2*x+b2).natAbs.Prime ∧ (n:ℤ) < a2*x+b2) :
    ∑ x ∈ S, G (x - z).natAbs ^ J ≤
      1 + Cw * (36 * (G a1.toNat * G a2.toNat * G (a2*b1 - a1*b2).natAbs) * G m ^ 3 /
          Real.log n ^ 2) * (((2*R0 : ℕ):ℝ)/m * G m ^ kw + E) +
        Cw * (((2*R0 : ℕ):ℝ)/m + 1) * (((2*R0+1 : ℕ)):ℝ)^(1/4:ℝ) / E := by
  classical
  obtain ⟨sumEq, cong', bnd, cardEq⟩ := shift_facts inside hz cong J
  set S' := S.image (fun x : ℤ => (x + R0).toNat)
  set Q := 36 * (G a1.toNat * G a2.toNat * G (a2*b1 - a1*b2).natAbs) * G m ^ 3 / Real.log n ^ 2
  have Q0 : 0 ≤ Q := by
    have := G_nonneg a1.toNat; have := G_nonneg a2.toNat
    have := G_nonneg (a2*b1 - a1*b2).natAbs; have := G_nonneg m; positivity
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]
    have : 0 ≤ Cw * Q * (((2*R0 : ℕ):ℝ)/m * G m ^ kw + E) := by have := G_nonneg m; positivity
    have : 0 ≤ Cw * (((2*R0 : ℕ):ℝ)/m + 1) * (((2*R0+1 : ℕ)):ℝ)^(1/4:ℝ) / E := by positivity
    linarith
  have hne' : S'.Nonempty := hne.image _
  set X := S'.min' hne'
  obtain ⟨x0, hx0, hX⟩ := mem_image.mp (S'.min'_mem hne')
  have Xle : ∀ x' ∈ S', X ≤ x' := fun x' h => S'.min'_le x' h
  have hXe : X = (x0 + R0).toNat := hX.symm
  have cast_phi : ∀ x ∈ S, (((x + R0).toNat : ℕ) : ℤ) = x + R0 := fun x hx =>
    Int.toNat_of_nonneg (by have := inside x hx; omega)
  have n0 : (0:ℤ) ≤ n := by positivity
  have pos1 : 0 < a1 * ((X:ℤ) - R0) + b1 := by
    rw [hXe, cast_phi x0 hx0]; have := (good x0 hx0).2.1; ring_nf; linarith
  have pos2 : 0 < a2 * ((X:ℤ) - R0) + b2 := by
    rw [hXe, cast_phi x0 hx0]; have := (good x0 hx0).2.2.2; ring_nf; linarith
  have aff1 := affine_toNat (R0 := R0) ha1 pos1
  have aff2 := affine_toNat (R0 := R0) ha2 pos2
  have det : ∀ x, X ≤ x → ((a2.toNat : ℕ):ℤ) * ((fun x : ℕ => (a1 * ((x:ℤ) - R0) + b1).toNat) x : ℕ)
      - (a1.toNat : ℕ) * ((fun x : ℕ => (a2 * ((x:ℤ) - R0) + b2).toNat) x : ℕ) = a2*b1 - a1*b2 := by
    intro x hx
    simp only
    rw [Int.toNat_of_nonneg (lin_pos ha1 pos1 hx).le, Int.toNat_of_nonneg (lin_pos ha2 pos2 hx).le,
      Int.toNat_of_nonneg ha1.le, Int.toNat_of_nonneg ha2.le]
    ring
  have inside' : ∀ x' ∈ S', X ≤ x' ∧ x' ≤ X + 2 * R0 := fun x' h => ⟨Xle x' h, by have := (bnd x' h).1; omega⟩
  have good' : ∀ x' ∈ S', ((a1 * ((x':ℤ) - R0) + b1).toNat).Prime ∧ n < (a1 * ((x':ℤ) - R0) + b1).toNat ∧
      ((a2 * ((x':ℤ) - R0) + b2).toNat).Prime ∧ n < (a2 * ((x':ℤ) - R0) + b2).toNat := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    rw [cast_phi x hx]
    obtain ⟨p1, l1, p2, l2⟩ := good x hx
    have e1 : a1 * (x + R0 - R0) + b1 = a1 * x + b1 := by ring
    have e2 : a2 * (x + R0 - R0) + b2 = a2 * x + b2 := by ring
    rw [e1, e2]
    have t1 : (a1 * x + b1).toNat = (a1 * x + b1).natAbs := by omega
    have t2 : (a2 * x + b2).toNat = (a2 * x + b2).natAbs := by omega
    rw [t1, t2]
    exact ⟨p1, by omega, p2, by omega⟩
  have counts := pair_counts (z := (z + R0).toNat) hn hm (by omega : 0 < a1.toNat)
    (by omega : 0 < a2.toNat) hD aff1 aff2 det room S' inside' cong' good'
  have card : (S'.card : ℝ) ≤ ((2*R0 : ℕ):ℝ)/m + 1 := card_real hm S' inside' cong'
  have bound := ws S' ((z + R0).toNat) m E (2*R0) (2*R0+1) Q hm hE Q0
    (fun x' h => (bnd x' h).2) (by omega) card counts
  rw [sumEq]
  exact bound

/-- Lemma 5.2, one form, on a symmetric integer interval. -/
theorem core_one {J : ℕ} {Cw : ℝ} {kw : ℕ} (ws : WSProp J Cw kw) (hCw : 0 ≤ Cw)
    {n m E R0 : ℕ} {a1 b1 z : ℤ} (hn : 5 ≤ n) (hm : 0 < m) (hE : 0 < E)
    (ha1 : 0 < a1) (room : n^32 * (m*E) ≤ 2*R0) (S : Finset ℤ)
    (inside : ∀ x ∈ S, -(R0:ℤ) ≤ x ∧ x ≤ R0) (hz : -(R0:ℤ) ≤ z ∧ z ≤ R0)
    (cong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [ZMOD m])
    (good : ∀ x ∈ S, (a1*x+b1).natAbs.Prime ∧ (n:ℤ) < a1*x+b1) :
    ∑ x ∈ S, G (x - z).natAbs ^ J ≤
      1 + Cw * (12 * G a1.toNat * G m ^ 3 / Real.log n) * (((2*R0 : ℕ):ℝ)/m * G m ^ kw + E) +
        Cw * (((2*R0 : ℕ):ℝ)/m + 1) * (((2*R0+1 : ℕ)):ℝ)^(1/4:ℝ) / E := by
  classical
  obtain ⟨sumEq, cong', bnd, cardEq⟩ := shift_facts inside hz cong J
  set S' := S.image (fun x : ℤ => (x + R0).toNat)
  set Q := 12 * G a1.toNat * G m ^ 3 / Real.log n
  have ln0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have Q0 : 0 ≤ Q := by
    have := G_nonneg a1.toNat; have := G_nonneg m; positivity
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]
    have : 0 ≤ Cw * Q * (((2*R0 : ℕ):ℝ)/m * G m ^ kw + E) := by have := G_nonneg m; positivity
    have : 0 ≤ Cw * (((2*R0 : ℕ):ℝ)/m + 1) * (((2*R0+1 : ℕ)):ℝ)^(1/4:ℝ) / E := by positivity
    linarith
  have hne' : S'.Nonempty := hne.image _
  set X := S'.min' hne'
  obtain ⟨x0, hx0, hX⟩ := mem_image.mp (S'.min'_mem hne')
  have Xle : ∀ x' ∈ S', X ≤ x' := fun x' h => S'.min'_le x' h
  have hXe : X = (x0 + R0).toNat := hX.symm
  have cast_phi : ∀ x ∈ S, (((x + R0).toNat : ℕ) : ℤ) = x + R0 := fun x hx =>
    Int.toNat_of_nonneg (by have := inside x hx; omega)
  have n0 : (0:ℤ) ≤ n := by positivity
  have pos1 : 0 < a1 * ((X:ℤ) - R0) + b1 := by
    rw [hXe, cast_phi x0 hx0]; have := (good x0 hx0).2; ring_nf; linarith
  have aff1 := affine_toNat (R0 := R0) ha1 pos1
  have inside' : ∀ x' ∈ S', X ≤ x' ∧ x' ≤ X + 2 * R0 := fun x' h => ⟨Xle x' h, by have := (bnd x' h).1; omega⟩
  have good' : ∀ x' ∈ S', ((a1 * ((x':ℤ) - R0) + b1).toNat).Prime ∧ n < (a1 * ((x':ℤ) - R0) + b1).toNat := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    rw [cast_phi x hx]
    obtain ⟨p1, l1⟩ := good x hx
    have e1 : a1 * (x + R0 - R0) + b1 = a1 * x + b1 := by ring
    rw [e1]
    have t1 : (a1 * x + b1).toNat = (a1 * x + b1).natAbs := by omega
    rw [t1]
    exact ⟨p1, by omega⟩
  have counts := single_counts (z := (z + R0).toNat) hn hm (by omega : 0 < a1.toNat) aff1 room S'
    inside' cong' good'
  have card : (S'.card : ℝ) ≤ ((2*R0 : ℕ):ℝ)/m + 1 := card_real hm S' inside' cong'
  have bound := ws S' ((z + R0).toNat) m E (2*R0) (2*R0+1) Q hm hE Q0
    (fun x' h => (bnd x' h).2) (by omega) card counts
  rw [sumEq]
  exact bound

end Young.Sieve
