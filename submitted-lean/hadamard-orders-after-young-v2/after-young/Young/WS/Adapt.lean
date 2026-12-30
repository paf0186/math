/- Source: claude-review-base, Adapt.lean. -/
import Young.WS.Count
import Young.WS.Sum

/-! Per-class counts in the form required by `weighted_sum`. -/

open Finset
namespace Young.Sieve

lemma lcm_le_mul {M e : ℕ} (hM : 0 < M) (he : 0 < e) : M.lcm e ≤ M*e :=
  Nat.le_of_dvd (Nat.mul_pos hM he) (Nat.lcm_dvd_mul M e)

lemma G_lcm_le {M e : ℕ} (hM : 0 < M) (he : 0 < e) : G (M.lcm e) ≤ G M * G e :=
  (G_le_of_dvd (Nat.lcm_dvd_mul M e) (Nat.mul_pos hM he).ne').trans (G_mul_le M e)

lemma room_lcm {n M E R e : ℕ} (hM : 0 < M) (he : 0 < e) (heE : e ≤ E)
    (room : n^32 * (M*E) ≤ R) : n^32 ≤ R / M.lcm e + 1 := by
  have l1 : M.lcm e ≤ M*E := (lcm_le_mul hM he).trans (Nat.mul_le_mul_left M heE)
  have lp : 0 < M.lcm e := Nat.lcm_pos hM he
  have : n^32 ≤ R / M.lcm e := by
    rw [Nat.le_div_iff_mul_le lp]
    exact (Nat.mul_le_mul_left _ l1).trans room
  omega

lemma cong_lcm {S : Finset ℕ} {M z e : ℕ} (cong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD M]) :
    ∀ x ∈ S.filter (fun x => x ≡ z [MOD e]), ∀ y ∈ S.filter (fun x => x ≡ z [MOD e]),
      x ≡ y [MOD M.lcm e] := by
  intro x hx y hy
  obtain ⟨hx, cx⟩ := mem_filter.mp hx
  obtain ⟨hy, cy⟩ := mem_filter.mp hy
  exact Nat.mod_lcm (cong x hx y hy) (cx.trans cy.symm)

/-- Two forms: the hypothesis of `weighted_sum` with
`Q = 36 G(a₁) G(a₂) G(|D|) G(M)^3 / (log n)^2`. -/
theorem pair_counts {n M E X R a₁ a₂ z : ℕ} {f₁ f₂ : ℕ → ℕ} {D : ℤ}
    (hn : 5 ≤ n) (hM : 0 < M) (h1 : 0 < a₁) (h2 : 0 < a₂) (hD : D ≠ 0)
    (aff₁ : Affine f₁ a₁ X) (aff₂ : Affine f₂ a₂ X)
    (det : ∀ x, X ≤ x → (a₂:ℤ)*f₁ x - a₁*f₂ x = D) (room : n^32 * (M*E) ≤ R)
    (S : Finset ℕ) (inside : ∀ x ∈ S, X ≤ x ∧ x ≤ X + R)
    (cong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD M])
    (good : ∀ x ∈ S, (f₁ x).Prime ∧ n < f₁ x ∧ (f₂ x).Prime ∧ n < f₂ x) :
    ∀ e ∈ Icc 1 E, Squarefree e →
      (#{x ∈ S | x ≡ z [MOD e]} : ℝ) ≤
        (36 * (G a₁ * G a₂ * G D.natAbs) * G M ^ 3 / Real.log n ^ 2) *
          ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) * G e ^ 3 := by
  intro e he _
  have e0 : 0 < e := (mem_Icc.mp he).1
  set l := M.lcm e
  have lp : 0 < l := Nat.lcm_pos hM e0
  have b := class_pair hn lp h1 h2 hD aff₁ aff₂ det (room_lcm hM e0 (mem_Icc.mp he).2 room)
    (S.filter fun x => x ≡ z [MOD e]) (fun x hx => inside x (mem_filter.mp hx).1)
    (cong_lcm cong) (fun x hx => good x (mem_filter.mp hx).1)
  have logpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have GK : G (a₁*l*(a₂*l)*(l*D.natAbs)) ≤ (G a₁ * G a₂ * G D.natAbs) * (G M * G e)^3 := by
    have gl := G_lcm_le hM e0
    have g1 := G_mul_le (a₁*l*(a₂*l)) (l*D.natAbs)
    have g2 := G_mul_le (a₁*l) (a₂*l)
    have g3 := G_mul_le a₁ l
    have g4 := G_mul_le a₂ l
    have g5 := G_mul_le l D.natAbs
    have n1 := G_nonneg a₁; have n2 := G_nonneg a₂; have n3 := G_nonneg D.natAbs
    have nl := G_nonneg l
    have ge := (G_nonneg M); have ge' := G_nonneg e
    calc _ ≤ G (a₁*l*(a₂*l)) * G (l*D.natAbs) := g1
      _ ≤ (G (a₁*l) * G (a₂*l)) * (G l * G D.natAbs) :=
          mul_le_mul g2 g5 (G_nonneg _) (mul_nonneg (G_nonneg _) (G_nonneg _))
      _ ≤ ((G a₁ * G l) * (G a₂ * G l)) * (G l * G D.natAbs) := by
          have := G_nonneg (a₂*l); have := G_nonneg (a₁*l); gcongr
      _ = (G a₁ * G a₂ * G D.natAbs) * G l ^ 3 := by ring
      _ ≤ _ := by gcongr
  have Rl := div_lcm_le R M e hM e0
  have cardT : (#{x ∈ S | x ≡ z [MOD e]} : ℝ) * (Real.log n)^2
      ≤ 36 * (((R / l : ℕ):ℝ) + 1) * G (a₁*l*(a₂*l)*(l*D.natAbs)) := by
    have : (#{x ∈ S | x ≡ z [MOD e]} : ℝ) * (Real.log n / 3)^2
        ≤ 4 * (((R / l + 1 : ℕ)):ℝ) * G (a₁*l*(a₂*l)*(l*D.natAbs)) := b
    push_cast at this
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have Gpos : 0 ≤ G (a₁*l*(a₂*l)*(l*D.natAbs)) := G_nonneg _
  calc (#{x ∈ S | x ≡ z [MOD e]} : ℝ) * (Real.log n)^2
      ≤ 36 * (((R / l : ℕ):ℝ) + 1) * G (a₁*l*(a₂*l)*(l*D.natAbs)) := cardT
    _ ≤ 36 * ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) *
          ((G a₁ * G a₂ * G D.natAbs) * (G M * G e)^3) := by gcongr
    _ = _ := by ring

/-- One form of slope `a`: `Q = 12 G(a) G(M)^3 / log n`. -/
theorem single_counts {n M E X R a z : ℕ} {f : ℕ → ℕ}
    (hn : 5 ≤ n) (hM : 0 < M) (ha : 0 < a) (aff : Affine f a X) (room : n^32 * (M*E) ≤ R)
    (S : Finset ℕ) (inside : ∀ x ∈ S, X ≤ x ∧ x ≤ X + R)
    (cong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD M])
    (good : ∀ x ∈ S, (f x).Prime ∧ n < f x) :
    ∀ e ∈ Icc 1 E, Squarefree e →
      (#{x ∈ S | x ≡ z [MOD e]} : ℝ) ≤
        (12 * G a * G M ^ 3 / Real.log n) *
          ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) * G e ^ 3 := by
  intro e he _
  have e0 : 0 < e := (mem_Icc.mp he).1
  set l := M.lcm e
  have lp : 0 < l := Nat.lcm_pos hM e0
  have b := class_single hn lp ha aff (room_lcm hM e0 (mem_Icc.mp he).2 room)
    (S.filter fun x => x ≡ z [MOD e]) (fun x hx => inside x (mem_filter.mp hx).1)
    (cong_lcm cong) (fun x hx => good x (mem_filter.mp hx).1)
  have logpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have GK : G (a*l) ≤ G a * (G M * G e) ^ 3 := by
    have gl := G_lcm_le hM e0
    have g := G_mul_le a l
    have ge := one_le_G e; have gm := one_le_G M
    have : G M * G e ≤ (G M * G e)^3 := by
      have h1 : 1 ≤ G M * G e := one_le_mul_of_one_le_of_one_le gm ge
      calc G M * G e = (G M * G e)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
    calc G (a*l) ≤ G a * G l := g
      _ ≤ G a * (G M * G e) := by gcongr; exact G_nonneg a
      _ ≤ _ := by gcongr; exact G_nonneg a
  have Rl := div_lcm_le R M e hM e0
  have cardT : (#{x ∈ S | x ≡ z [MOD e]} : ℝ) * Real.log n
      ≤ 12 * (((R / l : ℕ):ℝ) + 1) * G (a*l) := by
    have : (#{x ∈ S | x ≡ z [MOD e]} : ℝ) * (Real.log n / 3)
        ≤ 4 * (((R / l + 1 : ℕ)):ℝ) * G (a*l) := b
    push_cast at this
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ logpos]
  have Gpos : 0 ≤ G (a*l) := G_nonneg _
  have Gm := G_nonneg M; have Ga := G_nonneg a
  calc (#{x ∈ S | x ≡ z [MOD e]} : ℝ) * Real.log n
      ≤ 12 * (((R / l : ℕ):ℝ) + 1) * G (a*l) := cardT
    _ ≤ 12 * ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) * (G a * (G M * G e)^3) := by gcongr
    _ = _ := by ring

end Young.Sieve
