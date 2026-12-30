module

public import Levels.Twenty.Checks
public import Levels.Twenty.Edits
public import Levels.Twenty.Sound

/-! First restrict the number of changed large rows, then apply the
same result to the transpose to bound the long part of each row. -/
@[expose] public section
namespace NearMiss.Levels.Twenty
open Finset Cutoff Tight _root_.Levels

variable {X H : Mat 20} {R C : Finset (Fin 20)} {i : Fin 20}

theorem Candidate.parity (f : Candidate X H R C) (i) :
    k X H i % 2 = if Membership.mem R i then 1 else 0 := by
  cases f.hall.odd_part f.target
  rename_i U hu
  rcases hu.1 with e|e
  . simpa [e] using hu.2 i
  have odd (j) (hj : Membership.mem (compl R) j) : k X H j % 2 = 1 := by
    simpa [e,hj] using hu.2 j
  have even (j) (hj : Membership.mem R j) : k X H j % 2 = 0 := by
    simpa [e,hj] using hu.2 j
  have size : (moved X H R).card = 16 := by
    rw [moved,filter_true_of_mem (fun j hj => by have := odd j hj; omega),f.large]
  have h := f.fits (stage := 0) (fun j _ => k_nonneg X H j)
    (fun j hj => show 1 <= k X H j by
      have := odd j (mem_filter.mp hj).1
      have := k_nonneg X H j
      omega) even (fun j hj => odd j (mem_filter.mp hj).1)
    (by intro; omega) (by intro; omega) (by intro; omega) (by intro; omega)
  rw [size,odd_large] at h
  contradiction

theorem Candidate.odd (f : Candidate X H R C) (i) (hi : Membership.mem R i) :
    k X H i % 2 = 1 := by rw [f.parity,ite_eq_left hi]

theorem Candidate.even (f : Candidate X H R C) (i) (hi : Membership.mem (moved X H R) i) :
    k X H i % 2 = 0 := by rw [f.parity,ite_eq_right (mem_compl.mp (mem_filter.mp hi).1)]

theorem Candidate.small_lo (f : Candidate X H R C) (i) (hi : Membership.mem R i) :
    1 <= k X H i := by have := f.odd i hi; have := k_nonneg X H i; omega

theorem Candidate.large_lo (f : Candidate X H R C) (i) (hi : Membership.mem (moved X H R) i) :
    2 <= k X H i := by
  have := f.even i hi
  have := k_nonneg X H i
  have := (mem_filter.mp hi).2
  omega

theorem Candidate.at_most_six (f : Candidate X H R C) : (moved X H R).card <= 6 := by
  have a := (charge f.small_lo).1
  have b := (charge f.large_lo).1
  rw [f.hall.row_card] at a
  have := f.budget
  have h := f.fits (stage := 1) f.small_lo f.large_lo f.odd f.even
    (by intro; omega) (by intro; omega) (by intro; omega) (by intro; omega)
  by_contra hne
  rcases (show Or ((moved X H R).card = 7) ((moved X H R).card = 8) by omega) with e|e
  . rw [e,seven] at h
    contradiction
  rw [e,eight] at h
  contradiction

theorem Candidate.at_most_five (f : Candidate X H R C) : (moved X H R).card <= 5 := by
  have a := f.at_most_six
  have h := f.fits (stage := 2) f.small_lo f.large_lo f.odd f.even
    (fun _ _ hi hk => (f.double a hi hk).2)
    (fun _ _ hi hk => (f.singleton a hi hk).2)
    (by intro; omega) (by intro; omega)
  by_contra he
  rw [show (moved X H R).card = 6 by omega,six] at h
  contradiction

theorem Candidate.large_four (f : Candidate X H R C)
    (i) (hi : Membership.mem (moved X H R) i) : 4 <= k X H i := by
  have := f.even i hi
  have := f.large_lo i hi
  have := f.at_most_five
  by_contra he
  have := (f.double f.at_most_six hi (by omega)).1
  omega

theorem Candidate.at_most_three (f : Candidate X H R C) : (moved X H R).card <= 3 := by
  have a := (charge f.small_lo).1
  have b := (charge f.large_four).1
  rw [f.hall.row_card] at a
  have := f.budget
  have h := f.fits (stage := 3) f.small_lo f.large_four f.odd f.even
    (fun _ _ hi hk => (f.double f.at_most_six hi hk).2)
    (fun _ _ hi hk => (f.singleton f.at_most_six hi hk).2)
    (by intro; omega) (by intro; omega)
  by_contra he
  rw [show (moved X H R).card = 4 by omega,four] at h
  contradiction

theorem Candidate.small_three (f : Candidate X H R C) (i) (hi : Membership.mem R i) :
    3 <= k X H i := by
  have := f.odd i hi
  have := f.small_lo i hi
  have := f.at_most_three
  by_contra he
  have := (f.singleton f.at_most_six hi (by omega)).1
  omega

theorem Candidate.at_most_two (f : Candidate X H R C) : (moved X H R).card <= 2 := by
  have a := (charge f.small_three).1
  have b := (charge f.large_four).1
  rw [f.hall.row_card] at a
  have := f.budget
  omega

theorem Candidate.wing (f : Candidate X H R C) (i) : portion X H (compl C) i <= 2 := by
  let S := moved X.transpose H.transpose C
  have he : portion X H (compl C) i = portion X H S i := by
    symm
    apply sum_subset (filter_subset _ _)
    intro c hc h
    have hk : k X.transpose H.transpose c = 0 := by
      by_contra hn
      exact h (mem_filter.mpr (And.intro hc hn))
    have ht : X i c = H i c := clean hk i
    simp [ht]
  rw [he]
  have h := portion_le X H S i
  have hs : S.card <= 2 := f.transpose.at_most_two
  omega

theorem Candidate.impossible (f : Candidate X H R C) : False := by
  have h := f.fits (stage := 4) f.small_lo f.large_four f.odd f.even
    (fun _ _ hi hk => (f.double f.at_most_six hi hk).2)
    (fun _ _ hi hk => (f.singleton f.at_most_six hi hk).2)
    (fun _ => f.small_three) (fun _ => f.wing)
  have := f.at_most_two
  rcases (show Or ((moved X H R).card = 0)
      (Or ((moved X H R).card = 1) ((moved X H R).card = 2)) by omega) with e|e|e
  . rw [e,none] at h
    contradiction
  . rw [e,one] at h
    contradiction
  rw [e,two] at h
  contradiction

end NearMiss.Levels.Twenty
