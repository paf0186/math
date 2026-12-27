/- Source: claude-review-base, Count.lean. -/
import Young.SieveRoots

/-! Young 2612.08633, Lemma 5.1 on a residue class: one or two affine forms
taking prime values above `n`. -/

open Finset
namespace Young.Sieve

theorem affine_single {n N K a A : ℕ} (hn : 5 ≤ n) (kp : 0 < K) (room : n^32 ≤ N)
    (regular : ∀ p ∈ sievePrimes n, ¬p ∣ K → ¬p ∣ A)
    (U : Finset ℕ) (sub : U ⊆ range N)
    (good : ∀ t ∈ U, (a+A*t).Prime ∧ n < a+A*t) :
    (U.card:ℝ)*(Real.log n/3)^1 ≤ 4*N*G K := by
  have roots (p : ℕ) (hp : p ∈ sievePrimes n) (nd : ¬p ∣ K) :=
    root a (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2 (regular p hp nd)
  choose! r rl hr using roots
  refine elementary_sieve hn kp (by decide) (by decide) room (fun p => {r p}) ?_ U sub ?_
  · exact fun p hp nd => ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2, by simpa using rl p hp nd, by simp⟩
  intro t ht p hp nd he
  obtain ⟨pa, la⟩ := good t ht
  obtain ⟨pn, pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have h := (hr p hp nd t).mp (by simpa using he)
  exact (pn.trans_lt la).ne ((Nat.prime_dvd_prime_iff_eq pr pa).mp h)

/-- An affine form on ℕ beyond `X`, with slope `a`. -/
def Affine (f : ℕ → ℕ) (a X : ℕ) : Prop := ∀ x t, X ≤ x → f (x + t) = f x + a*t

/-- Points of `T ⊆ [X, X+R]`, pairwise congruent modulo `l`, at which one
affine form is a prime above `n`. -/
theorem class_single {n l X R a : ℕ} {f : ℕ → ℕ} (hn : 5 ≤ n) (hl : 0 < l) (ha : 0 < a)
    (aff : Affine f a X) (room : n^32 ≤ R/l + 1)
    (T : Finset ℕ) (inside : ∀ x ∈ T, X ≤ x ∧ x ≤ X + R)
    (cong : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD l])
    (good : ∀ x ∈ T, (f x).Prime ∧ n < f x) :
    (T.card:ℝ)*(Real.log n/3) ≤ 4*((R/l + 1 : ℕ):ℝ)*G (a*l) := by
  rcases T.eq_empty_or_nonempty with h | ne
  · subst h; simp; have := G_nonneg (a*l); positivity
  set x0 := T.min' ne
  have x0T := T.min'_mem ne
  have x0le : ∀ x ∈ T, x0 ≤ x := fun x hx => T.min'_le x hx
  -- every point is x0 + l*t
  have rep : ∀ x ∈ T, x = x0 + l*((x - x0)/l) := by
    intro x hx
    have c := (cong x0 x0T x hx)
    have dv : l ∣ x - x0 := (Nat.modEq_iff_dvd' (x0le x hx)).mp c
    rw [Nat.mul_div_cancel' dv]; have := x0le x hx; omega
  let U := T.image fun x => (x - x0)/l
  have inj : Set.InjOn (fun x => (x - x0)/l) T := by
    intro x hx y hy e
    rw [rep x hx, rep y hy]; simp only at e; rw [e]
  have card : U.card = T.card := card_image_of_injOn inj
  have X0 : X ≤ x0 := (inside x0 x0T).1
  have sub : U ⊆ range (R/l + 1) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_))
    have := (inside x hx).2; omega
  have bound := affine_single (a := f x0) (A := a*l) (K := a*l) (N := R/l + 1) hn
    (Nat.mul_pos ha hl) room (fun p _ nd hd => nd hd) U sub ?_
  · rw [card, pow_one] at bound
    exact_mod_cast bound
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  have e := aff x0 (l*((x - x0)/l)) X0
  rw [← rep x hx] at e
  rw [show f x0 + a*l*((x - x0)/l) = f x by rw [e]; ring]
  exact good x hx

/-- Two affine forms with constant determinant `a₂ f₁ - a₁ f₂ = D ≠ 0`. -/
theorem class_pair {n l X R a₁ a₂ : ℕ} {f₁ f₂ : ℕ → ℕ} {D : ℤ}
    (hn : 5 ≤ n) (hl : 0 < l) (h1 : 0 < a₁) (h2 : 0 < a₂) (hD : D ≠ 0)
    (aff₁ : Affine f₁ a₁ X) (aff₂ : Affine f₂ a₂ X)
    (det : ∀ x, X ≤ x → (a₂:ℤ)*f₁ x - a₁*f₂ x = D) (room : n^32 ≤ R/l + 1)
    (T : Finset ℕ) (inside : ∀ x ∈ T, X ≤ x ∧ x ≤ X + R)
    (cong : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD l])
    (good : ∀ x ∈ T, (f₁ x).Prime ∧ n < f₁ x ∧ (f₂ x).Prime ∧ n < f₂ x) :
    (T.card:ℝ)*(Real.log n/3)^2 ≤ 4*((R/l + 1 : ℕ):ℝ)*G (a₁*l*(a₂*l)*(l*D.natAbs)) := by
  rcases T.eq_empty_or_nonempty with h | ne
  · subst h; simp; have := G_nonneg (a₁*l*(a₂*l)*(l*D.natAbs)); positivity
  set x0 := T.min' ne
  have x0T := T.min'_mem ne
  have x0le : ∀ x ∈ T, x0 ≤ x := fun x hx => T.min'_le x hx
  have rep : ∀ x ∈ T, x = x0 + l*((x - x0)/l) := by
    intro x hx
    have c := (cong x0 x0T x hx)
    have dv : l ∣ x - x0 := (Nat.modEq_iff_dvd' (x0le x hx)).mp c
    rw [Nat.mul_div_cancel' dv]; have := x0le x hx; omega
  let U := T.image fun x => (x - x0)/l
  have inj : Set.InjOn (fun x => (x - x0)/l) T := by
    intro x hx y hy e
    rw [rep x hx, rep y hy]; simp only at e; rw [e]
  have card : U.card = T.card := card_image_of_injOn inj
  have X0 : X ≤ x0 := (inside x0 x0T).1
  have sub : U ⊆ range (R/l + 1) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_))
    have := (inside x hx).2; omega
  have Dn : 0 < D.natAbs := Int.natAbs_pos.mpr hD
  have kp : 0 < a₁*l*(a₂*l)*(l*D.natAbs) := by positivity
  have bound := affine_pair (a := f₁ x0) (b := f₂ x0) (A := a₁*l) (B := a₂*l)
    hn kp room ?_ U sub ?_
  · rw [card] at bound
    exact_mod_cast bound
  · intro p _ nd
    refine ⟨fun hd => nd (Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _),
      fun hd => nd (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd _) _), fun hm => nd ?_⟩
    have hz := (Nat.modEq_iff_dvd.mp hm.symm)
    have dd : ((a₂*l*f₁ x0 : ℕ):ℤ) - ((a₁*l*f₂ x0 : ℕ):ℤ) = l*D := by
      push_cast; rw [← det x0 X0]; ring
    have : (p:ℤ) ∣ l*D := by
      have e2 : (l:ℤ)*D = -((l:ℤ) * (a₁ * (f₂ x0:ℤ)) - (l:ℤ) * (a₂ * (f₁ x0:ℤ))) := by
        rw [← dd]; push_cast; ring
      rw [e2, dvd_neg]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hz
    have : p ∣ l*D.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr this
      simpa [Int.natAbs_mul] using this
    exact Dvd.dvd.mul_left this _
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  have e₁ := aff₁ x0 (l*((x - x0)/l)) X0
  have e₂ := aff₂ x0 (l*((x - x0)/l)) X0
  rw [← rep x hx] at e₁ e₂
  rw [show f₁ x0 + a₁*l*((x - x0)/l) = f₁ x by rw [e₁]; ring,
    show f₂ x0 + a₂*l*((x - x0)/l) = f₂ x by rw [e₂]; ring]
  exact good x hx

end Young.Sieve
