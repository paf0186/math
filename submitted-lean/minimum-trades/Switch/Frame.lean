module

public import Switch.Pattern

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j k p q : Fin n}

variable {S : Mask n} {s : ℤ}

theorem side_point (h : H.IsHadamard) (ij : i ≠ j) (hs : Sign s) :
    ∃ p, H i p * H j p = s := by
  have hz := half h ij hs
  have := i.isLt
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (side H i j s).card by unfold side; omega)
  exact ⟨p,mem_side.mp hp⟩

def frame (H : Mat n) (i j p q : Fin n) (Y : Mat n) : Bool × Bool :=
  (decide (Y i p = H i p),decide (Y j q = H j q))

theorem sign_unique {x y z : ℤ} (a : Sign x) (b : Sign y) (c : Sign z)
    (eq : decide (y = x) = decide (z = x)) : y = z := by
  by_cases e : y = x
  · have f : z = x := of_decide_eq_true (eq.symm.trans (decide_eq_true e))
    exact e.trans f.symm
  · exact same_of_two a b c (Ne.symm e) (fun f => e (of_decide_eq_true
      (eq.trans (decide_eq_true f.symm))))

theorem one_row_eq (a : Y.IsHadamard) (b : Z.IsHadamard)
    (out : ∀ k, k ≠ i → ∀ u, Y k u = Z k u) (same : Y i p = Z i p) : Y = Z := by
  by_contra ne
  have d := distance a b ne
  have e : dist Y Z = (dif Y Z i).card := by
    unfold dist
    rw [sum_eq_single i]
    · intro k _ ki
      simp [dif,out k ki]
    · simp
  have all : dif Y Z i = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa [e] using d)
  exact mem_dif.mp (show p ∈ dif Y Z i by rw [all]; simp) same

theorem frame_inj (h : H.IsHadamard) (a : Y.IsHadamard) (b : Z.IsHadamard)
    (ij : i ≠ j) (opp : H j p * H i p ≠ H j q * H i q)
    (ya : rows H Y ⊆ {i,j}) (za : rows H Z ⊆ {i,j})
    (yp : Y j p = H j p) (zp : Z j p = H j p)
    (e : frame H i j p q Y = frame H i j p q Z) : Y = Z := by
  have same := sign_unique (signs h i p) (signs a i p) (signs b i p) (congrArg Prod.fst e)
  have same' := sign_unique (signs h j q) (signs a j q) (signs b j q) (congrArg Prod.snd e)
  refine one_row_eq a b ?_ same
  intro k ki u
  by_cases kj : k = j
  · subst k
    rw [pair_comm] at ya za
    have eq (M : Mat n) (g : M.IsHadamard) (sub : rows H M ⊆ {j,i})
        (hp : M j p = H j p) (hu : u ∈ dif H M j) : q ∈ dif H M j := by
      have r := mem_side.mp (fixed_entry h g (Ne.symm ij) sub (p := p)
        (by simp [hp]) hu)
      apply constant_on_side h g (Ne.symm ij) sub hu
      have x := (signs h j p).mul (signs h i p)
      have y := (signs h j q).mul (signs h i q)
      unfold Sign at x y
      omega
    have iff : (u ∈ dif H Y j ↔ u ∈ dif H Z j) := by
      have trans (M : Mat n) (g : M.IsHadamard) (sub : rows H M ⊆ {j,i})
          (hp : M j p = H j p) : u ∈ dif H M j ↔
            q ∈ dif H M j ∧ H j u * H i u = H j q * H i q := by
        refine ⟨fun hu => ⟨eq M g sub hp hu,?_⟩,
          fun f => constant_on_side h g (Ne.symm ij) sub f.1 f.2⟩
        have fix := fixed_entry h g (Ne.symm ij) sub (p := p) (by simp [hp])
        exact (mem_side.mp (fix hu)).trans (mem_side.mp (fix (eq M g sub hp hu))).symm
      rw [trans Y a ya yp,trans Z b za zp, mem_dif,mem_dif,same']
    simp only [mem_dif,ne_eq,not_iff_not] at iff
    by_cases d : H j u = Y j u
    · exact d.symm.trans (iff.mp d)
    · exact same_of_two (signs h j u) (signs a j u) (signs b j u) d (mt iff.mpr d)
  · have nk : k ∉ ({i,j} : Finset _) := by simp [ki,kj]
    exact (outside (fun hk => nk (ya hk)) u).trans (outside (fun hk => nk (za hk)) u).symm

theorem Fits.pair (a : Fits H (pattern H i j s) Y) : rows H Y ⊆ {i,j} := by
  intro k hk
  obtain ⟨p,hp⟩ := mem_rows.mp hk
  have := a.sub k hp
  by_contra bad
  simp only [mem_insert,mem_singleton,not_or] at bad
  simp [pattern,bad.1,bad.2] at this

theorem Fits.fixed (a : Fits H S Y) (hp : p ∉ S i) : Y i p = H i p :=
  Eq.symm (by by_contra ne; exact hp (a.sub i (mem_dif.mpr ne)))

end Switch
