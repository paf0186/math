module

public import Switch.Outside

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j k p q : Fin n}

variable {S : Mask n} {f : Fin 5 → Mat n}

def ten (d : Fin 5 → Fin 5 → ℕ) :=
  d 0 1 + d 0 2 + d 0 3 + d 0 4 + d 1 2 + d 1 3 + d 1 4 + d 2 3 + d 2 4 + d 3 4

def sep (x y : ℤ) : ℕ := if x ≠ y then 1 else 0

theorem at_most_six (x : Fin 5 → ℤ) (h : ∀ i, Sign (x i)) :
    ten (fun i j => sep (x i) (x j)) ≤ 6 := by
  rcases h 0 with a|a <;> rcases h 1 with b|b <;> rcases h 2 with c|c <;>
    rcases h 3 with d|d <;> rcases h 4 with e|e <;> simp [ten,sep,a,b,c,d,e]

theorem dist_cells (H Y : Mat n) :
    dist H Y = ∑ i, ∑ j, sep (H i j) (Y i j) := by
  unfold dist dif sep
  exact sum_congr rfl (fun i _ => by simpa only [Nat.cast_id] using
    (sum_boole (R := ℕ) (fun j => H i j ≠ Y i j) univ).symm)

theorem Five.upper (a : Five H S f) :
    ten (fun x y => dist (f x) (f y)) ≤ 6 * holes S := by
  have e : holes S = ∑ i, ∑ j, if j ∈ S i then (1 : ℕ) else 0 := by simp [holes]
  rw [e]
  simp only [ten,dist_cells,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ S i
  · rw [ite_eq_left hj,mul_one]
    exact at_most_six (fun x => f x i j) (fun x => signs (a.fits x).had i j)
  · simp [fun x => (a.fits x).fixed hj,sep,hj]

def excess (H Y : Mat n) : ℕ := if dist H Y = n then 0 else 1

theorem Five.triple (a : Five H S f) (hn : n % 8 = 4) (big : 8 ≤ n)
    (small : holes S < 2 * n) (x y z : Fin 5) :
    1 ≤ excess (f x) (f y) + excess (f x) (f z) + excess (f y) (f z) := by
  by_contra! lt
  apply a.no_triangle small x y z
  unfold excess at lt
  exact ⟨(a.fits x).had,(a.fits y).had,(a.fits z).had,by split_ifs at lt <;> omega,
    by split_ifs at lt <;> omega,by split_ifs at lt <;> omega,hn,big⟩

theorem four_missing (d : Fin 5 → Fin 5 → ℕ)
    (h : ∀ x y z, 1 ≤ d x y + d x z + d y z) : 4 ≤ ten d := by
  have := h 0 1 2
  have := h 0 1 3
  have := h 0 1 4
  have := h 0 2 3
  have := h 0 2 4
  have := h 0 3 4
  have := h 1 2 3
  have := h 1 2 4
  have := h 1 3 4
  have := h 2 3 4
  unfold ten
  omega

theorem Five.lower (a : Five H S f) (hn : n % 8 = 4) (big : 8 ≤ n)
    (small : holes S < 2 * n) : 10 * n + 16 ≤ ten (fun x y => dist (f x) (f y)) := by
  have total := four_missing _ (a.triple hn big small)
  have cost (x y : Fin 5) (ne : x ≠ y) : n + 4 * excess (f x) (f y) ≤ dist (f x) (f y) := by
    have u := (a.fits x).had
    have v := (a.fits y).had
    have d := distance u v (a.inj.ne ne)
    unfold excess
    split
    · omega
    · have := gap u v big (by omega)
      omega
  have := cost 0 1 (by decide)
  have := cost 0 2 (by decide)
  have := cost 0 3 (by decide)
  have := cost 0 4 (by decide)
  have := cost 1 2 (by decide)
  have := cost 1 3 (by decide)
  have := cost 1 4 (by decide)
  have := cost 2 3 (by decide)
  have := cost 2 4 (by decide)
  have := cost 3 4 (by decide)
  simp only [ten] at total ⊢
  omega

theorem five_bound (a : Five H S f) (hn : n % 8 = 4) (big : 8 ≤ n) :
    5 * n + 8 ≤ 3 * holes S := by
  by_cases small : holes S < 2 * n
  · have := (a.lower hn big small).trans a.upper
    omega
  · omega

end Switch
