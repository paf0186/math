import WithBV.FourKhale

#print axioms Young.Review.classMass_of_short
#print axioms Young.Review.short_of_gen
#print axioms Young.Review.shortFour_of_gen
#print axioms Young.Review.shortGen_of_yr
#print axioms Young.Review.shortFour_of_khale
#print axioms Young.FM.fourthMoment_of_forms
#print axioms Young.Review.four_doublings_final_two
#print axioms Young.Review.four_doublings_of_khale
#check Young.Review.four_doublings_final_two
#check Young.Review.four_doublings_of_khale

open scoped Classical in
example (hF : Young.FM.FormsHyp) (hK : ShortKhale.KhaleThm11) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in Filter.atTop,
      δ*x ≤ ((Finset.Icc 1 x).filter fun m =>
        Odd m ∧ ∃ A : Matrix (Fin (16*m)) (Fin (16*m)) ℝ, A.IsHadamard).card :=
  Young.Review.four_doublings_of_khale hF hK
