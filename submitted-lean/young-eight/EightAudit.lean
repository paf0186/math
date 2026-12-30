import Eight.Results
import Eight.CharacterBound

set_option pp.unicode false

/- Young 2612.10047, Theorem 1.1 and consequences. -/
#print Young.H
#print Young.missing8
#print Young.AlmostAllEightRate
#print Young.AlmostAllEight
#print Young.orders
#print Young.missing64
#check Young.almostAllEightRate
#print axioms Young.almostAllEightRate
#check Young.almostAllEight
#print axioms Young.almostAllEight
#check Young.densityEight
#print axioms Young.densityEight
#check Young.almostAll64_from_eight
#print axioms Young.almostAll64_from_eight

/- Theorem 2.1, Lemmas 3.1, 4.1 and 5.1, and Section 8. -/
#print Young.Eight.OtherWidth
#print Young.Eight.SectionEight
#print Young.Eight.Original
#check Young.Eight.otherWidth
#print axioms Young.Eight.otherWidth
#check Young.Eight.Packets.skew
#print axioms Young.Eight.Packets.skew
#check Young.Eight.Packets.weighted
#print axioms Young.Eight.Packets.weighted
#check Young.Eight.squareFactors
#print axioms Young.Eight.squareFactors
#check Young.Eight.Rows.Exchange.rectangles
#print axioms Young.Eight.Rows.Exchange.rectangles
#check Young.Eight.Rows.Exchange.doubles
#print axioms Young.Eight.Rows.Exchange.doubles
#check Young.Eight.finishRowsBound
#print axioms Young.Eight.finishRowsBound
#check Young.R.fit
#print axioms Young.R.fit
#check Young.Eight.sectionEight
#print axioms Young.Eight.sectionEight

/- Variant of Lemma 9.1 and the count by cofactors. -/
#print Young.PrimeOrders.Sized
#print Young.PrimeOrders.UniformReplacement
#check Young.PrimeOrders.Removal.replacement_pow
#print axioms Young.PrimeOrders.Removal.replacement_pow
#check Young.PrimeOrders.uniformReplacement
#print axioms Young.PrimeOrders.uniformReplacement
#print Young.Eight.PrimeTests
#check Young.Eight.primeTests
#print axioms Young.Eight.primeTests

/- The character and prime estimates. -/
#print DirichletLNonvanishingRightOfHalf
#check LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_ne_zero_of_half_lt_re
#print Young.PrimeOrders.starts
#print Young.PrimeOrders.psi
#print Young.PrimeOrders.main
#check Young.PrimeOrders.characterSix
#print axioms Young.PrimeOrders.characterSix
#print Young.PrimeOrders.theta
#print Young.PrimeOrders.Sliding
#print Young.PrimeOrders.SI
#check Young.PrimeOrders.package_si
#print axioms Young.PrimeOrders.package_si
