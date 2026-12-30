# Finite choices for the hidden flip decoder

All references are to Jeffery Kline, Hexagon 2612.07930 v1.0.0,
Part V, in flips.tex. The implementation is an experiment at small
orders. No asymptotic success or bit complexity claim transfers to it.

## Channels and projections

Section 4, Two splits and Bit costs, uses a common validation split,
a grid of attenuations and an enumeration of prescriptions. We keep
both splits and only the full strength endpoint of the grid.
To avoid hundreds of additional solves per matrix we try five core correlations
0.95, 0.90, 0.799, 0.76 and 0.7155. These span nominal flip rates near
2.5, 5, 10, 12 and 14.2 percent. They include Section 1.1's example.
Each trial has its own second split. We use rho = 1/64 for both splits.
At orders 16 through 32 the suggested dyadic rho = 1/8 would reduce
even clean sign correlation to (7/8)^2 before the core. The smaller
split preserves more information but leaves weak validation, and there
need not be a trial matching the actual training correlation.

Section 1, Fixed channel and Polynomial path, and Section 1.1 prescribe
the smoothed observation X and constrained polynomial projections.
Use gamma = 0.001 throughout. Use degree 13 for odd singular polynomials
and total degree 9 for odd entry polynomials in Z and X. Solve the two
moment constraints with 70 decimal digits to reduce cancellation in the
nearly dependent monomials. Use the unrounded formal variances for the
next fit. Stop at v <= 0.001 or after eight pairs, twice the worked
example's length, to bound the cost and limit extrapolation. For 0.7155
this bound cuts off the descent far above 0.001. Return the last scalar
score in that case. In the other cases append two cubic pairs, enough
to apply the quadratic variance reduction twice. Even the bound
24 v^2 from Section 1 gives v below 1.4e-8 after these two steps
starting at 0.001. This calculation concerns the formal variance.

## Truncation and line weights

Section 1.2 takes t large and J growing. Use t = 2 for the radii and
J = 1 so the two runs at radii 4 and 8 share X. This gives a direct
check for sensitivity to clipping at the cost of one extra run.
In Section 1.2's line statistic use the RMS difference between levels,
with no exponential multiplier. At these orders the proof's multiplier
would overwhelm any nonzero floating point discrepancy.

Use Section 4's observable Z_obs and line loss, and Section 3.1's
product of linear ramps. For the RMS difference start the ramp at
0.125, so a score difference of 1 at a single cell of a line of
length 16 gives the line zero weight.
For the loss start at max(0.25, 4 b / sqrt(n)), where b is the
coefficient of V1 in Z_obs. The second term allows twice the standard
deviation bound from independent validation signs for a score of unit
RMS. The floor is a quarter of unit squared error and is
inactive at these orders. Both ramps reach
zero at twice their starting value. The powers of two in Section 3.1
are too small to resolve on short lines. Use Section 3.2's fallback
unchanged, including the added noise, operator projection and polynomial.

## Optimization and return value

Section 4, Optimization and selection, caps the score at n^2. We do
this and maximize the sum of entrywise products of C and A, with
absolute entries of A at most 1 and singular values at most sqrt(n).
We use the alternating direction method of multipliers (ADMM), with
a box projection and singular value clipping. This avoids a general
rational semidefinite programming solver.
Use overrelaxation 1.6 and penalty max(0.01, RMS(C)) to follow the
score scale. Every eight steps test the paper's additive target 0.0002.
Stop after 2048 steps even if the numerical gap is larger to keep the
batch cost bounded. Retain the best feasible objective seen.

For any split C = (C-D) + D an upper bound is the entrywise absolute
sum of C-D plus sqrt(n) times the nuclear norm of D. Use the ADMM
dual variable for D. A lower bound comes from scaling the operator
projection down to fit the box, or its sign matrix if exactly Hadamard.
Use the smallest upper and largest lower bound seen. These are numerical
checks, without directed rounding. Section 4, Bit costs, uses rational
rounding and Bernstein polynomials. We use NumPy binary64 arithmetic,
direct SVDs and pseudorandom uniforms for practical cost.

Round zero to plus. Verify every rounded result by integer Gram products
and select a Hadamard by agreement with the first validation signs,
breaking ties by trial order. Return an already Hadamard input directly.
When none passes, Section 4 permits an arbitrary default. Return the
smallest Gram error among rounded trials and the original input, then
minimize distance moved, keeping the first tie. This returns usable signs
without adding any local search to the comparison.

## Checks on the finite path

For the split in Section 4, the training sign correlation after both
splits is (1-2p)(63/64)^2 at independent flip probability p. At p =
0.14257 this is 0.692695, below every trial's theta. The fixed grid
and finite splits lose the matching trial used in the proof. The
weakest channel also has a large formal variance after the last fit.
These differences matter when interpreting the controls.

The following values come from the Section 1.1 moment recursions in
`filters.py`. The last column is the variance before any cubic tail.
These are model variances and do not measure errors on the samples.

| theta | q | Fitted pairs | Final v |
| ---: | ---: | ---: | ---: |
| 0.9500 | 0.90189833 | 2 | 3.31768e-9 |
| 0.9000 | 0.80946000 | 2 | 0.000235753 |
| 0.7990 | 0.63797540 | 4 | 0.000303284 |
| 0.7600 | 0.57721493 | 7 | 1.47941e-11 |
| 0.7155 | 0.51159896 | 8 | 0.781045111 |

For theta = 0.799 the computed values satisfy all the published bounds
in Section 1.1. The table gives variances in millionths.

| Pair | Computed s | Bound on s | Computed next v | Bound on next v |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 980928.134 | 980930 | 366544.053 | 366545 |
| 2 | 502957.681 | 502960 | 189477.717 | 189479 |
| 3 | 220338.192 | 220340 | 42464.397 | 42466 |
| 4 | 43856.136 | 43858 | 303.284 | 304 |

The tests also evaluate the fitted polynomials independently of the
moment matrices used to solve for them. Spectral coefficients act on
words by the rule in Section 3.2. For the entry coefficients we
integrate over the shifted Gaussian and the smoothed report by
Gaussian quadrature, including both signs and the mass at full weight.
These checks cover the means, the vanished linear terms and the
variances of every pair.
