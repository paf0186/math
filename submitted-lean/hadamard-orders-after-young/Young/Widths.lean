import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Data.Real.Star
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-! Column classes in Caden Young, A Positive Lower Density of Real Hadamard
Orders, v1, sections 2 and 7. A row stores the position and sign of its
unique nonzero entry in each class. -/
open Matrix
namespace Young

def H (n : ℕ) : Prop := ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsHadamard

structure Rows (ι : Type) (t b : ℕ) where
  pos : ι → Fin t → Fin b
  sign : ι → Fin t → ℝ
  unit : ∀ i k, sign i k ∈ unitary ℝ
  orth : ∀ i j, i ≠ j →
    ∑ k, (if pos i k = pos j k then sign i k * sign j k else 0) = 0

def R (t b : ℕ) : Prop := Nonempty (Rows (Fin (t*b)) t b)

variable {t b d : ℕ}

theorem Rows.toR {ι : Type} (A : Rows ι t b) (e : Fin (t*b) ≃ ι) : R t b :=
  ⟨⟨fun i => A.pos (e i), fun i => A.sign (e i), fun i => A.unit (e i),
    fun i j h => A.orth (e i) (e j) (e.injective.ne h)⟩⟩

theorem R.add (hb : R t b) (hd : R t d) : R t (b+d) := by
  obtain ⟨A⟩ := hb
  obtain ⟨B⟩ := hd
  let e : Fin b ⊕ Fin d ≃ Fin (b+d) := finSumFinEquiv
  refine Rows.toR (ι := Fin (t*b) ⊕ Fin (t*d))
    ⟨Sum.elim (fun i k => e (.inl (A.pos i k))) (fun i k => e (.inr (B.pos i k))),
      Sum.elim A.sign B.sign, ?_, ?_⟩
    ((finCongr (Nat.mul_add t b d)).trans finSumFinEquiv.symm)
  · rintro (i|i) k
    · exact A.unit i k
    · exact B.unit i k
  · rintro (i|i) (j|j) h
    · simpa using A.orth i j (fun hij => h (congrArg Sum.inl hij))
    · simp
    · simp
    · simpa using B.orth i j (fun hij => h (congrArg Sum.inr hij))

theorem R.multiple (h : R t b) (a : ℕ) : R t (a*b) := by
  induction a with
  | zero =>
    simp only [Nat.zero_mul]
    exact Rows.toR (ι := Fin 0)
      ⟨Fin.elim0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0)⟩ (finCongr (Nat.mul_zero t))
  | succ a ih => rw [Nat.succ_mul]; exact ih.add h

theorem R.fit (hb : R t b) (hd : R t d) {w : ℕ}
    (hg : b.gcd d ∣ w) (hle : b*d ≤ w) : R t w := by
  obtain ⟨i,j,rfl⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le b d w hg
    ((Nat.mul_le_mul (Nat.pred_le _) (Nat.pred_le _)).trans hle)
  exact (hb.multiple i).add (hd.multiple j)

private theorem dot {A : Matrix (Fin b) (Fin b) ℝ} (ha : A.IsHadamard)
    (i j : Fin b) : ∑ k, A i k * A j k = if i = j then (b : ℝ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
    congrArg (fun M : Matrix (Fin b) (Fin b) ℝ => M i j) ha.mul_conjTranspose

theorem R.fill (hr : R t b) (hh : H b) : H (t*b) := by
  obtain ⟨W⟩ := hr
  obtain ⟨A,ha⟩ := hh
  by_cases hz : t*b = 0
  · rw [hz]
    exact ⟨0, fun i => Fin.elim0 i, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let e : Fin (t*b) ≃ Fin t × Fin b := finProdFinEquiv.symm
  let M : Matrix (Fin (t*b)) (Fin (t*b)) ℝ :=
    Matrix.of fun i j => W.sign i (e j).1 * A (W.pos i (e j).1) (e j).2
  refine ⟨M, IsHadamard.of_mul_conjTranspose
    (fun i j => Submonoid.mul_mem _ (W.unit i _) (ha.apply_mem _ _)) ?_ ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, M, of_apply]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have inner (k : Fin t) :
        ∑ l, W.sign i k * A (W.pos i k) l * (W.sign j k * A (W.pos j k) l) =
        (if W.pos i k = W.pos j k then W.sign i k * W.sign j k else 0) * b := by
      simp_rw [show ∀ l, W.sign i k * A (W.pos i k) l * (W.sign j k * A (W.pos j k) l) =
        W.sign i k * W.sign j k * (A (W.pos i k) l * A (W.pos j k) l) from fun l => by ring]
      rw [← Finset.mul_sum, dot ha]
      split <;> simp
    simp_rw [inner]
    rw [← Finset.sum_mul]
    by_cases hij : i = j
    · subst j
      have sq (k : Fin t) : W.sign i k * W.sign i k = 1 := by
        simpa using (W.unit i k).1
      simp [sq]
    · simp [W.orth i j hij, hij]
  · apply IsRegular.of_ne_zero
    simpa using hz

theorem order64 {n p : ℕ} (hb : R (8*n) b) (hd : R (8*n) d)
    (hg : b.gcd d ∣ 8) (hle : b*d ≤ 8*p) (hp : H (8*p)) : H (64*(p*n)) := by
  rw [show 64*(p*n) = 8*n*(8*p) by ring]
  exact (hb.fit hd (dvd_mul_of_dvd_left hg p) hle).fill hp

end Young
