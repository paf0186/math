# A Lean proof of Young's theorem that almost all multiples of eight are Hadamard orders

This standalone project accompanies Patrick Farrell's note. The snapshot
stays fixed at the commit cited in the note.

## Result

Write $E_8(X)$ for the number of positive integers $m$ through $X$ for
which no real Hadamard matrix of order $8m$ exists. The proof of
[Young 2612.10047v1](https://hexagonmath.org/2612.10047v1), Theorem 1.1,
gives, for every real $\eta>0$ and all sufficiently large natural $X$,

$$E_8(X) \le X (\log\log X)^{-1+\eta}.$$

The count includes both odd and even multipliers. The proportion of
exceptions tends to zero. Real Hadamard orders have lower density at
least $1/8$. Three doublings also give the almost all assertion for
multiples of 64. All cutoffs are natural numbers.

The main results have no unproved hypotheses. The formal proof checks
Young's matrix construction and the implication in Section 8. For the
count it uses other scales and a variant of Lemma 9.1. It counts failed
cofactors separately for each prime divisor. This replaces Lemmas 9.2,
10.1 and 10.2 and the second moment in Section 11.

The argument uses the Lean proof of nonvanishing of Dirichlet
$L$-functions to the right of the critical line, apart from the
principal pole. Young's count in Sections 9 to 11 does not use GRH.
For a power of two $q\le N$ and an integer $h\ge 1$ with $100h^2\le N$,
sum squared errors on $(n,n+h]$ over all integer starts from
$\lfloor N/4\rfloor$ to $4N$. For each character modulo $q$, the
von Mangoldt sum has main term $h$ for the principal character and
zero otherwise. Its squared errors sum to $O(Nh(\log N)^6)$.
For the sum of $\log p$ over primes in one reduced class the main term
is $h/\varphi(q)$ and the audited bound is $O(Nh(\log N)^7)$.
Both bounds hold uniformly for all sufficiently large natural $N$.

## Build and audit

Use Bash, Git, curl and elan. Run these commands here. No sibling
project or previously built library is required.

```sh
./prepare.sh
lake build
lake env lean -j1 -DElab.async=false EightAudit.lean
```

The [toolchain](lean-toolchain) selects Lean v4.38.0-rc2. Keep the
[manifest](lake-manifest.json), which pins all dependencies, including
Mathlib at `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, GRH at
`cd181234705059a5719c24808d66945e79a23cab`, Tau Ceti at `234714a` and
BombieriVinogradov at `7a17483`.

[prepare.sh](prepare.sh) selects Mathlib's cache executable with
`lake exe mathlib/cache get` because GRH also defines a cache executable.
The script checks that Mathlib requires no compilation and applies
[compatibility patches](compat/README.md) to three arithmetic libraries.
Lake can report local changes in those packages. The build compiles the
remaining dependencies, including Tau Ceti and GRH, from source.

## Declarations

[EightAudit.lean](EightAudit.lean) prints the following results and
their axiom dependencies. The table also identifies definitions used
in the statements. Each local name has the prefix `Young.`.

| Result or definition | Name after `Young.` | File |
| --- | --- | --- |
| Real Hadamard orders and width addition | `H`, `R.fit` | [Young/Widths.lean](Young/Widths.lean) |
| Orders through a cutoff | `orders` | [Young/Density.lean](Young/Density.lean) |
| Exceptions for multiples of 64 | `missing64` | [Young/Density64.lean](Young/Density64.lean) |
| Exceptions and rate for multiples of eight | `missing8`, `AlmostAllEightRate`, `AlmostAllEight` | [Eight/Statements.lean](Eight/Statements.lean) |
| Young, Theorem 1.1 and consequences | `almostAllEightRate`, `almostAllEight`, `densityEight`, `almostAll64_from_eight` | [Eight/Results.lean](Eight/Results.lean) |
| Second width | `Eight.OtherWidth` | [Eight/Construction.lean](Eight/Construction.lean) |
| Theorem 2.1 | `Eight.otherWidth` | [Eight/Finite.lean](Eight/Finite.lean) |
| Lemma 3.1 | `Eight.Packets.skew`, `Eight.Packets.weighted` | [Eight/TwoSkew.lean](Eight/TwoSkew.lean) |
| Lemma 4.1 | `Eight.squareFactors` | [Eight/SquareFactors.lean](Eight/SquareFactors.lean) |
| Lemma 5.1, rectangles | `Eight.Rows.Exchange.rectangles` | [Eight/Rectangles.lean](Eight/Rectangles.lean) |
| Lemma 5.1, doubles | `Eight.Rows.Exchange.doubles` | [Eight/Differences.lean](Eight/Differences.lean) |
| Row construction in Sections 4 to 7 | `Eight.finishRowsBound` | [Eight/FinishRows.lean](Eight/FinishRows.lean) |
| Prime test at the scales of Section 8 | `Eight.Original`, `Eight.SectionEight` | [Eight/Original.lean](Eight/Original.lean) |
| Construction from that test | `Eight.sectionEight` | [Eight/Results.lean](Eight/Results.lean) |
| Size conditions | `PrimeOrders.Sized` | [PrimeOrders/Scales.lean](PrimeOrders/Scales.lean) |
| Replacement estimate | `PrimeOrders.UniformReplacement` | [Eight/PrimeReplacement.lean](Eight/PrimeReplacement.lean) |
| Variant of Lemma 9.1 | `PrimeOrders.Removal.replacement_pow`, `PrimeOrders.uniformReplacement` | [Eight/Young91.lean](Eight/Young91.lean) |
| Arithmetic conditions for the count | `Eight.PrimeTests` | [Eight/Reduction.lean](Eight/Reduction.lean) |
| Count by cofactors | `Eight.primeTests` | [Eight/PrimeTests.lean](Eight/PrimeTests.lean) |
| Interval sums and errors | `PrimeOrders.starts`, `PrimeOrders.psi`, `PrimeOrders.main`, `PrimeOrders.theta`, `PrimeOrders.Sliding`, `PrimeOrders.SI` | [PrimeOrders/Intervals.lean](PrimeOrders/Intervals.lean) |
| Character bound, exponent six | `PrimeOrders.characterSix` | [Eight/CharacterBound.lean](Eight/CharacterBound.lean) |
| Prime bound, exponent seven | `PrimeOrders.package_si` | [PrimeOrders/Closed.lean](PrimeOrders/Closed.lean) |

Mathlib defines `Matrix.IsHadamard` in
[HadamardMatrix.lean](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/LinearAlgebra/Matrix/HadamardMatrix.lean).
The GRH project defines `DirichletLNonvanishingRightOfHalf` in
[src/Statements.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Statements.lean)
and proves `LFunction_ne_zero_of_half_lt_re` in
[src/Main.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean).

## Verification

The following lines are the axiom reports from a fresh build with
only the Mathlib cache.

```text
'Young.almostAllEightRate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.almostAllEight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.densityEight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.almostAll64_from_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.otherWidth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.Packets.skew' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.Packets.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.squareFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.Rows.Exchange.rectangles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.Rows.Exchange.doubles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.finishRowsBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.R.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.sectionEight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimeOrders.Removal.replacement_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimeOrders.uniformReplacement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Eight.primeTests' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimeOrders.characterSix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimeOrders.package_si' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Sources

The snapshot contains the audit and precisely its local imports.
We followed the imports from `EightAudit.lean`, compared the resulting
file list with all Lean files in the snapshot and compared each file
byte for byte with its development source after the change of namespace
to `PrimeOrders`.

The [ButsonTowers](ButsonTowers/) modules retain the
[MIT license](ButsonTowers/LICENSE) of
[Butson Towers](https://github.com/sashakolpakov/butson_towers/tree/1ce1912378fd0c484cc33978ca0757cf19c70bc6/formal).
The arithmetic sources retain the Arithmetica4
[license](BV/Arithmetica4-LICENSE) and [notice](BV/Arithmetica4-NOTICE),
with the copies in [BV/WithBV/Circle](BV/WithBV/Circle/).
