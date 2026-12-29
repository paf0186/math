import OddPart

open OddPart OddPart.Masks

#print YJ
#print K
#print H
#print Anti
#print Apart
#print Ternary
#print Weight
#print Skew
#print Pair
#print HasPair
#print Columns

#check K_gram_raw
#check K_gram
#check K_skew
#check K_anti_H
#check H_symm
#check H_hadamard
#check K_anti
#check K_ternary
#check K_apart
#check K_empty
#check K_full
#check term_swap
#check families
#print axioms K_gram_raw
#print axioms K_gram
#print axioms K_skew
#print axioms K_anti_H
#print axioms H_symm
#print axioms H_hadamard
#print axioms K_anti
#print axioms K_ternary
#print axioms K_apart
#print axioms K_empty
#print axioms K_full
#print axioms term_swap
#print axioms families

#check dyadic
#print axioms dyadic

#check Pair.assemble
#print axioms Pair.assemble

#check Split.weigh
#print axioms Split.weigh

#check digits
#print axioms digits

#check chooseWeight
#print axioms chooseWeight

#check split_of_covers
#print axioms split_of_covers

#check Correlation.gram
#print axioms Correlation.gram

#check Column.block
#print axioms Column.block

#check Columns.cover
#print axioms Columns.cover

#check Columns.split
#print axioms Columns.split

#check Columns.weigh
#print axioms Columns.weigh

#check column_of_taps
#print axioms column_of_taps


#check Masks.skew
#print axioms Masks.skew

section
variable {a r : Nat} {I : Type} [Fintype I] [DecidableEq I]
  (m : Masks a r) (s : Family I r)

example : m.K s {} * (m.K s {})^T = 0 := by rw [K_empty, zero_mul]
example : m.K s Finset.univ = m.Y s - (m.Y s)^T := rfl
end
