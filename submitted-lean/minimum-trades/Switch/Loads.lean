module

public import Switch.Classification

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y : Mat n}

theorem four (h : H.IsHadamard) (hn : 8 ≤ n) : 4 ∣ n := by
  simpa using h.four_dvd_card (by simp; omega)

theorem dif_parity (h : H.IsHadamard) (g : Y.IsHadamard) (i j) :
    (dif H Y i).card % 2 = (dif H Y j).card % 2 := by
  have a := dot_change (signs h) (signs g) i j
  rw [dot_univ h, dot_univ g, dot_count h, dot_count h] at a
  omega

theorem dist_even (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 8 ≤ n) :
    2 ∣ dist H Y := by
  let i : Fin n := ⟨0,by omega⟩
  have a : ∑ j, (dif H Y j).card % 2 = n * ((dif H Y i).card % 2) := by
    rw [sum_congr rfl (fun j _ => dif_parity h g j i)]
    simp
  have b : 2 ∣ n := by have := four h hn; omega
  have hv : 2 ∣ ∑ j, ((dif H Y j).card - (dif H Y j).card % 2) :=
    dvd_sum fun _ _ => by omega
  rw [sum_tsub_distrib univ (fun j _ => Nat.mod_le (dif H Y j).card 2), a] at hv
  have lb : n * ((dif H Y i).card % 2) ≤ dist H Y := by
    rw [← a]
    exact sum_le_sum fun _ _ => Nat.mod_le _ _
  have := dvd_mul_of_dvd_left b ((dif H Y i).card % 2)
  unfold dist at *
  omega

/-- With total excess two, a nonsaturated minimum strip has width two. -/
theorem deficit_two (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 8 ≤ n)
    {i} (he : (rows H Y).card * (dif H Y i).card = n + 2) :
    (dif H Y i).card = 2 := by
  let s := dif H Y i
  have hr : rows H Y ≠ univ := by
    intro hall
    rw [hall, card_univ, Fintype.card_fin] at he
    rcases le_or_gt (dif H Y i).card 1 with a|a <;> nlinarith
  have ev := even_dif h g hr i
  have kp : 0 < s.card := by
    have hh : 0 < (rows H Y).card * s.card := by unfold s; rw [he]; omega
    exact Nat.pos_of_mul_pos_left hh
  let loss := fun j => (s.card : ℤ)^2 - dot H i j s ^ 2
  have total : ∑ j ∈ rows H Y, loss j = 2 * (s.card : ℤ) := by
    have eq : ((rows H Y).card : ℤ) * s.card = n + 2 := by exact_mod_cast he
    unfold loss s
    rw [sum_sub_distrib, restricted_sum h g, sum_const, nsmul_eq_mul]
    unfold s at eq
    have := congrArg (fun x : ℤ => x * (dif H Y i).card) eq
    nlinarith
  have nonneg (j) (_ : j ∈ rows H Y) : 0 ≤ loss j := sub_nonneg.mpr (dot_le h i j s)
  obtain ⟨j,hj,hpos⟩ : ∃ j ∈ rows H Y, 0 < loss j := by
    by_contra! bad
    have hh := sum_nonpos bad
    rw [total] at hh
    omega
  have le := single_le_sum nonneg hj
  rw [total] at le
  unfold loss at hpos le
  rw [dot_count h] at hpos le
  let a : ℤ := (s.filter fun k => H i k * H j k = -1).card
  change 0 < (s.card:ℤ)^2 - ((s.card:ℤ) - 2*a)^2 at hpos
  change (s.card:ℤ)^2 - ((s.card:ℤ) - 2*a)^2 ≤ 2 * s.card at le
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≥ 1 := by
    by_contra! hbad
    have : a = 0 := by omega
    rw [this] at hpos
    nlinarith
  have hb : a ≤ (s.card:ℤ)-1 := by
    by_contra! hbad
    have : (s.card:ℤ) ≤ a := by omega
    nlinarith
  have bound : (s.card:ℤ) ≤ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb)]
  change 2 ∣ s.card at ev
  change s.card = _
  omega

def Pairs (H Y : Mat n) : Prop :=
  (rows H Y).card * 2 = n + 2 ∧ ∀ i ∈ rows H Y, (dif H Y i).card = 2

structure Exceptional (H Y : Mat n) (k : ℕ) (u : Fin n) : Prop where
  pos : 0 < k
  area : (rows H Y).card * k = n
  big : (dif H Y u).card = k + 2
  rest : ∀ i ∈ rows H Y, i ≠ u → (dif H Y i).card = k

theorem loads (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 8 ≤ n)
    (he : dist H Y = n + 2) : Pairs H Y ∨ ∃ k u, Exceptional H Y k u := by
  let R := rows H Y
  let f := fun i => (dif H Y i).card
  have hsum : ∑ i ∈ R, f i = n + 2 := (sum_rows H Y).trans he
  have hne : R.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hr
    rw [hr,sum_empty] at hsum
    omega
  obtain ⟨i,hi,min⟩ := exists_min_image R f hne
  have lo : n ≤ R.card * f i := row_bound h g hi
  have eq : ∑ j ∈ R, (f j - f i) = n + 2 - R.card * f i := by
    rw [sum_tsub_distrib R min, hsum, sum_const, smul_eq_mul]
  have ev : 2 ∣ ∑ j ∈ R, (f j - f i) := by
    apply dvd_sum
    intro j _
    have : f j % 2 = f i % 2 := dif_parity h g j i
    omega
  have ub := sum_le_sum min
  rw [sum_const, smul_eq_mul, hsum] at ub
  by_cases heq : R.card * f i = n + 2
  · left
    have two : f i = 2 := deficit_two h g hn heq
    refine ⟨by rw [two] at heq; exact heq, fun j hj => ?_⟩
    have a := (sum_eq_sum_iff_of_le min).mp
      (by rw [sum_const, smul_eq_mul, hsum, heq]) j hj
    exact a.symm.trans two
  have area : R.card * f i = n := by omega
  have tot : ∑ j ∈ R, (f j - f i) = 2 := by omega
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ R, f u ≠ f i := by
    by_contra! bad
    rw [sum_congr rfl bad,sum_const, smul_eq_mul,area] at hsum
    omega
  have rest := sum_erase_add _ (fun j => f j - f i) hu
  rw [tot] at rest
  have par : f u % 2 = f i % 2 := dif_parity h g u i
  have hmin := min u hu
  refine .inr ⟨f i,u,card_pos.mpr (mem_rows.mp hi),area,show f u = f i + 2 by omega,?_⟩
  intro j hj hj'
  have b := single_le_sum (f := fun k => f k - f i) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hj',show j ∈ R from hj⟩)
  have := min j hj
  change f j = _
  omega

end Switch
