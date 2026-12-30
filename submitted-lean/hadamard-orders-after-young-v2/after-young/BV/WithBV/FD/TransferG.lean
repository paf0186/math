/- Source: claude-review-four, Young/FD/TransferG.lean. -/
import WithBV.Review.Lemma1.Tera2

/-!
# The transfer inequality with the target slot not required odd

A copy of claude-young-review's `Review.Lemma1.lift_forms` and `transfer`
(Young/RL1/Transfer.lean), changed only so that oddness is assumed for the
slots `j != j0`, and the left inverse `R` (with `R M = 2 I`) does not use the
form `j0`. Then the target slot may carry `Lambda - Lambda~_w`, which is not
supported on odd numbers.
-/

open Finset Real ComplexConjugate

namespace Review.Lemma1

variable {d nf : ℕ}

/-- The sum over `Z^d` (in the box) equals the sum over `(Z/P)^d`. -/
theorem lift_forms' {P N N1 : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (M : Fin nf → Fin d → ℤ)
    (R : Fin d → Fin nf → ℤ) (hR : ∀ k l, ∑ j, R k j * M j l = if k = l then 2 else 0)
    (F : Fin nf → ℤ → ℂ) (j0 : Fin nf) (hR0 : ∀ k, R k j0 = 0)
    (hF : ∀ j u, F j u ≠ 0 → 0 ≤ u ∧ u < N) (hodd : ∀ j u, j ≠ j0 → F j u ≠ 0 → Odd u)
    (hN1 : ∀ k, (∑ j, |R k j|) * N ≤ 2 * N1) (hP1 : 2 * N1 < P)
    (hPM : ∀ j, (∑ l, |M j l|) * N1 + 1 + N ≤ P) :
    ∑ x ∈ boxZ d N1, ∏ j, F j (psiZ M x j) =
      ∑ x : Fin d → ZMod P, ∏ j, F j (((psiP M x j).val : ℕ) : ℤ) := by
  classical
  set red : (Fin d → ℤ) → (Fin d → ZMod P) := fun x l => (x l : ZMod P)
  have two : (2 : ZMod P) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod P) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hP2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this)
  -- termwise agreement on the box
  have agree : ∀ x ∈ boxZ d N1, ∏ j, F j (((psiP M (red x) j).val : ℕ) : ℤ) =
      ∏ j, F j (psiZ M x j) := by
    intro x hx
    refine prod_congr rfl fun j _ => ?_
    have hx' : ∀ l, |x l| ≤ N1 := fun l => abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hx l))
    have e : psiP M (red x) j = ((psiZ M x j : ℤ) : ZMod P) := by
      simp only [psiP, psiZ, red]; push_cast; rfl
    rw [e]
    have bd := abs_sum_mul_le (M j) x N1 hx'
    have hPj : ((∑ l, |M j l|) * N1 + 1 + N : ℤ) ≤ P := by exact_mod_cast hPM j
    have hA : 0 ≤ (∑ l, |M j l|) * (N1 : ℤ) + 1 := by positivity
    refine val_cast_eq' (A := ((∑ l, |M j l|) * (N1 : ℤ) + 1).toNat) (F j)
      (fun n hn => ⟨(hF j n hn).1, (hF j n hn).2⟩) ?_ _ ?_ ?_
    · have := Int.toNat_of_nonneg hA
      zify; rw [this]; linarith
    · rw [Int.toNat_of_nonneg hA]; simp only [psiZ]; linarith [(abs_le.mp bd).1]
    · simp only [psiZ]; linarith [(abs_le.mp bd).2]
  -- injectivity
  have inj : Set.InjOn red (boxZ d N1) := by
    intro x hx y hy e
    funext l
    have e1 : (x l : ZMod P) = y l := congrFun e l
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (y l) (x l) P).mp e1.symm
    have bx := mem_Icc.mp (Fintype.mem_piFinset.mp hx l)
    have bY := mem_Icc.mp (Fintype.mem_piFinset.mp hy l)
    have hP1' : (2 * N1 : ℤ) < P := by exact_mod_cast hP1
    have : c = 0 := by
      by_contra hc0
      have h1 : 1 ≤ |c| := Int.one_le_abs hc0
      have : |x l - y l| = (P : ℤ) * |c| := by
        rw [show x l - y l = (P : ℤ) * c by linarith, abs_mul, abs_of_nonneg (by positivity)]
      have : |x l - y l| ≤ 2 * N1 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    subst this; linarith
  rw [← sum_subset (subset_univ ((boxZ d N1).image red)) ?_]
  · rw [sum_image inj]
    exact (sum_congr rfl agree).symm
  · intro y _ hy
    by_contra hne
    apply hy
    have hv : ∀ j, F j (((psiP M y j).val : ℕ) : ℤ) ≠ 0 := fun j h0 =>
      hne (prod_eq_zero (mem_univ j) h0)
    set u : Fin nf → ℤ := fun j => (((psiP M y j).val : ℕ) : ℤ)
    have hu : ∀ j, 0 ≤ u j ∧ u j < N := fun j => hF j _ (hv j)
    have ev : ∀ k, Even (∑ j, R k j * (u j + 1)) := by
      intro k
      apply Finset.even_sum
      intro j _
      by_cases hj : j = j0
      · subst hj; rw [hR0 k, zero_mul]; exact ⟨0, rfl⟩
      · exact (Odd.add_one (hodd j _ hj (hv j))).mul_left _
    set x : Fin d → ℤ := fun k => (∑ j, R k j * (u j + 1)) / 2
    have hx2 : ∀ k, 2 * x k = ∑ j, R k j * (u j + 1) := fun k => Int.mul_ediv_cancel' (even_iff_two_dvd.mp (ev k))
    refine mem_image.mpr ⟨x, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr ?_
      have b : |2 * x k| ≤ (∑ j, |R k j|) * N := by
        rw [hx2]
        refine abs_sum_mul_le _ _ _ fun j => ?_
        rw [abs_le]; constructor <;> linarith [(hu j).1, (hu j).2]
      have := hN1 k
      have : |2 * x k| ≤ 2 * N1 := b.trans (by exact_mod_cast this)
      rw [abs_mul, abs_two] at this
      exact abs_le.mp (by linarith)
    · funext k
      simp only [red]
      apply mul_left_cancel₀ two
      have e1 : (2 : ZMod P) * (x k : ZMod P) = ∑ j, (R k j : ZMod P) * ((u j : ZMod P) + 1) := by
        have := congrArg (fun z : ℤ => (z : ZMod P)) (hx2 k)
        push_cast at this; exact this
      rw [e1]
      have e2 : ∀ j, (u j : ZMod P) = psiP M y j := fun j => by simp [u]
      simp only [e2, psiP, sub_add_cancel, mul_sum]
      rw [sum_comm]
      have : ∀ l, ∑ j, (R k j : ZMod P) * ((M j l : ZMod P) * y l) =
          ((∑ j, R k j * M j l : ℤ) : ZMod P) * y l := fun l => by
        push_cast; rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
      simp only [this, hR]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · simp

/-- The transfer inequality: LEMMA1.md Proposition 6.1 for one telescoping
term, in the odd-valued setting. -/
theorem transfer' {P N N1 m : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (M : Fin (m + 2) → Fin d → ℤ)
    (R : Fin d → Fin (m + 2) → ℤ) (hR : ∀ k l, ∑ j, R k j * M j l = if k = l then 2 else 0)
    (F : Fin (m + 2) → ℤ → ℂ) (j0 : Fin (m + 2)) (hR0 : ∀ k, R k j0 = 0)
    (hF : ∀ j u, F j u ≠ 0 → 0 ≤ u ∧ u < N) (hodd : ∀ j u, j ≠ j0 → F j u ≠ 0 → Odd u)
    (hN1 : ∀ k, (∑ j, |R k j|) * N ≤ 2 * N1) (hP1 : 2 * N1 < P)
    (hPM : ∀ j, (∑ l, |M j l|) * N1 + 1 + N ≤ P) (hPN : (m + 2) * N ≤ P)
    (hmin : ∀ j ≠ j0, ∃ a b, ((M j0 a : ZMod P) * M j b - M j0 b * M j a) ≠ 0)
    (B : ℝ) (hB : 0 < B) (hFB : ∀ j ≠ j0, ∀ u, ‖F j u‖ ≤ B) :
    ‖∑ x ∈ boxZ d N1, ∏ j, F j (psiZ M x j)‖ ^ (2 ^ (m + 1)) ≤
      ((P : ℝ) ^ d * B ^ (m + 1)) ^ (2 ^ (m + 1)) * ((P : ℝ) ^ (m + 2))⁻¹ *
        (gZ (m + 1) (F j0)).re := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  rw [lift_forms' hP2 M R hR F j0 hR0 hF hodd hN1 hP1 hPM]
  set e0 := Equiv.swap (0 : Fin (m + 2)) j0
  set Ft : ZMod P → ℂ := fun u => F j0 ((u.val : ℕ) : ℤ)
  set G : Fin (m + 2) → ZMod P → ℂ := fun i u =>
    if i = 0 then F j0 ((u.val : ℕ) : ℤ) else (B : ℂ)⁻¹ * F (e0 i) ((u.val : ℕ) : ℤ)
  have e00 : e0 0 = j0 := Equiv.swap_apply_left _ _
  have ea : ∀ (x : Fin d → ZMod P) i,
      aff (fun l => (M (e0 i) l : ZMod P)) (-1) x = psiP M x (e0 i) := fun x i => by
    simp [aff, psiP, sub_eq_add_neg]
  have prodG : ∀ x : Fin d → ZMod P, ∏ j, F j (((psiP M x j).val : ℕ) : ℤ) =
      (B : ℂ) ^ (m + 1) * ∏ i, G i (aff (fun l => (M (e0 i) l : ZMod P)) (-1) x) := by
    intro x
    have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have h1 : ∀ i : Fin (m + 1), G i.succ (aff (fun l => (M (e0 i.succ) l : ZMod P)) (-1) x) =
        (B : ℂ)⁻¹ * F (e0 i.succ) (((psiP M x (e0 i.succ)).val : ℕ) : ℤ) := by
      intro i; simp only [G, Fin.succ_ne_zero, if_false, ea]
    have h0 : G 0 (aff (fun l => (M (e0 0) l : ZMod P)) (-1) x) =
        F j0 (((psiP M x j0).val : ℕ) : ℤ) := by
      simp only [G, if_pos rfl]; rw [ea, e00]
    rw [Fin.prod_univ_succ (f := fun i => G i _), h0, prod_congr rfl (fun i _ => h1 i),
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Equiv.prod_comp e0,
      Fin.prod_univ_succ, e00]
    rw [inv_pow]
    field_simp
  have hG : ∀ (i : Fin (m + 1)) u, ‖G i.succ u‖ ≤ 1 := by
    intro i u
    simp only [G, Fin.succ_ne_zero, if_false, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hB]
    have hne : e0 i.succ ≠ j0 := by
      intro h
      have : i.succ = 0 := by
        have := congrArg e0 h
        rw [Equiv.swap_apply_self] at this
        simpa [e0, Equiv.swap_apply_right] using this
      exact Fin.succ_ne_zero i this
    rw [inv_mul_le_iff₀ hB, mul_one]
    exact hFB _ hne _
  have he : ∀ i : Fin (m + 1), ∃ e : Fin d → ZMod P,
      ∑ k, (fun l => (M (e0 i.succ) l : ZMod P)) k * e k = 0 ∧
        ∑ k, (fun l => (M (e0 0) l : ZMod P)) k * e k = 1 := by
    intro i
    have hne : e0 i.succ ≠ j0 := by
      intro h
      have : i.succ = 0 := by
        have := congrArg e0 h
        rw [Equiv.swap_apply_self] at this
        simpa [e0, Equiv.swap_apply_right] using this
      exact Fin.succ_ne_zero i this
    obtain ⟨a, b, hab⟩ := hmin _ hne
    have : e0 0 = j0 := Equiv.swap_apply_left _ _
    simp only [this]
    exact exists_dir _ _ a b hab
  have key := gvn (fun i l => (M (e0 i) l : ZMod P)) (fun _ => -1) G he hG
  have G0 : G 0 = Ft := by funext u; simp [G, Ft]
  rw [G0, gS_eq_cube] at key
  -- the Z/P Gowers average is P^(-(m+2)) times the integer Gowers sum
  have lift := cube_lift (P := P) (N := N) (k := m + 1) (F j0)
    (fun n hn => ⟨(hF j0 n hn).1, (hF j0 n hn).2⟩) hPN (by nlinarith)
  have avgcube : (avg fun n : ZMod P => avg fun h : Fin (m + 1) → ZMod P => cubeProd Ft n h) =
      ((P : ℂ) ^ (m + 2))⁻¹ * gZ (m + 1) (F j0) := by
    unfold gZ; rw [← lift]
    unfold avg
    simp only [mul_sum, ZMod.card, Fintype.card_fun, Fintype.card_fin]
    refine sum_congr rfl fun n _ => sum_congr rfl fun h _ => ?_
    simp only [Ft]; push_cast; ring
  rw [avgcube] at key
  have hsum : ∑ x : Fin d → ZMod P, ∏ j, F j (((psiP M x j).val : ℕ) : ℤ) =
      ((P : ℂ) ^ d * (B : ℂ) ^ (m + 1)) *
        avg (fun x : Fin d → ZMod P => ∏ i, G i (aff (fun l => (M (e0 i) l : ZMod P)) (-1) x)) := by
    simp only [prodG]
    unfold avg
    rw [← mul_sum]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have : (P : ℂ) ^ d ≠ 0 := by
      have : (P : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : P.Prime).ne_zero
      exact pow_ne_zero _ this
    push_cast
    field_simp
  rw [hsum, norm_mul, mul_pow]
  have nPB : ‖(P : ℂ) ^ d * (B : ℂ) ^ (m + 1)‖ = (P : ℝ) ^ d * B ^ (m + 1) := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hB]
  rw [nPB]
  have re_eq : (((P : ℂ) ^ (m + 2))⁻¹ * gZ (m + 1) (F j0)).re =
      ((P : ℝ) ^ (m + 2))⁻¹ * (gZ (m + 1) (F j0)).re := by
    rw [show ((P : ℂ) ^ (m + 2))⁻¹ = (((P : ℝ) ^ (m + 2))⁻¹ : ℝ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [re_eq] at key
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end Review.Lemma1
