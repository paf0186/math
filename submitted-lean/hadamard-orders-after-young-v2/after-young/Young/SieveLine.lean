import Young.SieveProgression

open Finset
namespace Young.Sieve

def line (a b A B M : ℕ) :=
  (Icc 0 M).filter fun t => (a+A*t).Prime ∧ (b+B*t).Prime

def step (l : ℕ) (z : Pair) := 2*2^l*(slope z.2 / commonDivisor z)

theorem step_pos {Y l : ℕ} {z : Pair} (hz : z ∈ admissible Y l) : 0 < step l z := by
  have h := (mem_product.mp (mem_filter.mp hz).1).2
  have pos := ((mem_filter.mp h).2.1.add_even (even_two_mul z.2.2)).pos
  have dv : commonDivisor z ∣ slope z.2 := Nat.gcd_dvd_right _ _
  exact Nat.mul_pos (by positivity) (Nat.div_pos (Nat.le_of_dvd pos dv)
    (Nat.pos_of_dvd_of_pos dv pos))

theorem primePairs_line {Y Q l : ℕ} {z : Pair} (hz : z ∈ admissible Y l)
    (somePair : (primePairs Q l z).Nonempty) :
    ∃ a b : ℕ, (a,b) ∈ primePairs Q l z ∧
      (primePairs Q l z).card ≤ (line a b (step l z) (step l z.swap) (Q/step l z)).card := by
  obtain ⟨⟨a,b⟩,hab,least⟩ := exists_min_image (primePairs Q l z) Prod.fst somePair
  refine ⟨a,b,hab,?_⟩
  let A := step l z
  let B := step l z.swap
  let T := line a b A B (Q/A)
  have sub : primePairs Q l z ⊆ T.image (fun t => (a+A*t,b+B*t)) := by
    rintro ⟨c,d⟩ h
    obtain ⟨t,eq,eq'⟩ := primePairs_step hz hab h (least _ h)
    have ec : c = a+A*t := eq
    have ed : d = b+B*t := by simpa [B,step,commonDivisor,Nat.gcd_comm] using eq'
    obtain ⟨ma,mb⟩ := mem_product.mp (mem_filter.mp h).1
    have al := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hab).1).1).1).1
    have cl := (mem_Icc.mp (mem_filter.mp ma).1).2
    have lim : t ≤ Q/A := (Nat.le_div_iff_mul_le (step_pos hz)).mpr
      (by rw [mul_comm]; change A*t ≤ Q; simp only at al cl; omega)
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,lim⟩,?_,?_⟩,
      Prod.ext ec.symm ed.symm⟩
    · rw [← ec]; exact (mem_filter.mp ma).2.1
    · rw [← ed]; exact (mem_filter.mp mb).2.1
  exact (card_le_card sub).trans card_image_le

end Young.Sieve
