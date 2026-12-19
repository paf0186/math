module

public import TwoPair.Construction
public import TwoPair.Cover

/-!
# Necessity for a fixed assignment of the labels

Sign inputs are assumed throughout. Orthogonality recovers the required
autocorrelation sums. Reading one cell for each edge recovers the mask equalities.
-/

@[expose] public section

namespace TwoPair

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {f : Fin 4 → G → ℤ} {h : G} {n : ℕ} [NeZero n] {t : ℤ} {T : Table n}

/-- If every within-pair edge occurs, both conditions are forced by this matrix. -/
theorem certified_iff (ht : Certified T t) (hn : (n : ℤ) = 4 * t)
    (hc : Covers T) (hs : ∀ i x, f i x = 1 ∨ f i x = -1) :
    (assemble T (channel h f)).IsHadamard ↔ Hyp h f := by
  refine ⟨fun hm => ⟨hs, ?_, ?_⟩, certified_hadamard ht hn⟩
  · intro d hd
    have hrow := congrFun (congrFun hm.mul_conjTranspose (0, d)) (0, 0)
    have hu : Parity h (channel h f) := channel_neg h f
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, row_inner ht hu, sub_zero,
      channel_total hs h] at hrow
    have ht0 : t ≠ 0 := by
      have hn0 : n ≠ 0 := NeZero.ne n
      omega
    exact (mul_eq_zero.mp (by simpa [hd] using hrow :
      t * (∑ i, corr (f i) (f i) d) = 0)).resolve_left ht0
  · intro e o heo x
    obtain ⟨i, j, rfl, rfl⟩ := hc e o heo
    apply cell_mask hs h (T i j) (ht.valid i j) x
    have entry := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hm.apply_mem (i, -x) (j, 0))
    simpa [assemble, orient] using entry

end TwoPair
