module

public import Switch.Count

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j k p q : Fin n}

variable {S : Mask n} {s : ℤ}

theorem cost_outside (h : H.IsHadamard) (a : Fits H S Y) (ij : i ≠ j) (hs : Sign s)
    (inc : ∀ k, pattern H i j s k ⊆ S k) (small : holes S < 2 * n) :
    2 * (∑ k ∈ rows H Y \ {i,j}, (dif H Y k).card) < n := by
  let R : Finset (Fin n) := rows H Y \ {i,j}
  let T := pattern H i j s
  have budget : ∑ k, ((S k).card - (T k).card) = holes S - holes T :=
    sum_tsub_distrib univ (fun k _ => card_le_card (inc k))
  have le : ∑ k ∈ R, (dif H Y k).card ≤ holes S - holes T := by
    rw [← budget]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro k hk
    have nk := (mem_sdiff.mp hk).2
    simp only [mem_insert,mem_singleton,not_or] at nk
    simpa [T,pattern,nk.1,nk.2] using card_le_card (a.sub k)
  have size : 2 * holes T = 3 * n := pattern_size h ij hs
  change 2 * (∑ k ∈ R, (dif H Y k).card) < n
  omega

theorem stay_inside (h : H.IsHadamard) (a : Fits H S Y) (ij : i ≠ j) (hs : Sign s)
    (inc : ∀ k, pattern H i j s k ⊆ S k) (small : holes S < 2 * n) :
    rows H Y ⊆ {i,j} := by
  let R : Finset (Fin n) := rows H Y \ {i,j}
  let m := ∑ k ∈ R, (dif H Y k).card
  have budget : 2 * m < n := cost_outside h a ij hs inc small
  have sub : rows H Y ⊆ R ∪ {i,j} := by
    intro k hk
    by_cases b : k ∈ ({i,j} : Finset _)
    · exact mem_union_right _ b
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,b⟩)
  have size : (rows H Y).card ≤ R.card + 2 := by
    simpa [ij] using (card_le_card sub).trans (card_union_le _ _)
  have tot := sum_le_sum (s := R) (fun k hk => row_bound h a.had (mem_sdiff.mp hk).1)
  rw [sum_const,smul_eq_mul,← mul_sum] at tot
  have bound : R.card * n ≤ (R.card + 2) * m := tot.trans (Nat.mul_le_mul_right _ size)
  have lt : R.card < 2 := by
    by_contra! ge
    have := Nat.mul_lt_mul_of_pos_left budget (show 0 < R.card by omega)
    nlinarith
  intro k hk
  by_contra bad
  have kr : k ∈ R := mem_sdiff.mpr ⟨hk,bad⟩
  have eq : R = {k} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr kr)
    (by rw [card_singleton]; omega)).symm
  have triple : rows H Y ⊆ {k,i,j} := by rw [eq,singleton_union] at sub; exact sub
  simp only [mem_insert,mem_singleton,not_or] at bad
  have hh := three_rows h a.had bad.1 bad.2 ij triple hk
  unfold m at budget
  rw [eq,sum_singleton] at budget
  omega

structure Five (H : Mat n) (S : Mask n) (f : Fin 5 → Mat n) : Prop where
  inj : Function.Injective f
  fits : ∀ x, Fits H S (f x)

variable {f : Fin 5 → Mat n}

theorem Five.transpose (a : Five H S f) : Five Hᵀ (tr S) (fun x => (f x)ᵀ) :=
  ⟨fun _ _ e => a.inj (by simpa using congrArg Matrix.transpose e),fun x => (a.fits x).transpose⟩

theorem Five.center (a : Five H S f) (x) : Five (f x) S f :=
  ⟨a.inj,fun y => (a.fits x).rebase (a.fits y)⟩

theorem five_rows (h : H.IsHadamard) (a : Five H S f) (ij : i ≠ j) (hs : Sign s)
    (inc : ∀ k, pattern H i j s k ⊆ S k) (small : holes S < 2 * n) : False := by
  obtain ⟨p,hp⟩ : ∃ p, p ∉ S j := by
    by_contra! all
    have ei : S i = univ := (eq_univ_of_forall (fun p => inc i (by simp [pattern])))
    have ej : S j = univ := eq_univ_of_forall all
    have le := sum_le_sum_of_subset_of_nonneg (f := fun k => (S k).card)
      (subset_univ ({i,j} : Finset _)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ij,ei,ej,card_univ,Fintype.card_fin] at le
    unfold holes at small
    omega
  obtain ⟨q,hq⟩ := side_point h (Ne.symm ij) ((signs h j p).mul (signs h i p)).neg
  have opp : H j p * H i p ≠ H j q * H i q := by
    have := (signs h j p).mul (signs h i p)
    unfold Sign at this
    omega
  have sub (x) := stay_inside h (a.fits x) ij hs inc small
  have inj : Function.Injective (fun x => frame H i j p q (f x)) := by
    intro x y e
    exact a.inj (frame_inj h (a.fits x).had (a.fits y).had ij opp (sub x) (sub y)
      ((a.fits x).fixed hp) ((a.fits y).fixed hp) e)
  have le := Fintype.card_le_of_injective _ inj
  simp at le

theorem Five.no_triangle (a : Five H S f) (small : holes S < 2 * n) (x y z) :
    ¬ Triangle (f x) (f y) (f z) := by
  intro t
  have b := a.center x
  have sub := vary_sub (b.fits y) (b.fits z)
  rcases triangle_pattern t with ⟨i,j,s,ij,hs,e⟩ | ⟨i,j,s,ij,hs,e⟩
  · rw [e] at sub
    exact five_rows t.h b ij hs sub small
  · refine five_rows t.h.transpose b.transpose ij hs ?_ (by simpa)
    rw [← e]
    exact fun k u hu => mem_tr.mpr (sub u (mem_tr.mp hu))

end Switch
