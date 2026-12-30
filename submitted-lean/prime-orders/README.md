# Hadamard orders 4P for almost all primes P congruent to 1 modulo 8 via Young's construction

This is the fixed Lean snapshot for Patrick Farrell's primes paper.
Young's construction works on the odd part of P - 1 because a mean
square estimate in short intervals controls the exceptional cofactors.

For almost all odd primes P, write P - 1 = 2^j m with m odd. Then
there are real Hadamard matrices of orders 8m and 4 times
4^max(0,3-j) times P. The common multipliers are 64 for all primes,
16 for P congruent to 1 modulo 4, and 4 for P congruent to 1 modulo 8.
Each conclusion allows a set of exceptions of relative density zero
in its own sample.

## Inputs

The unconditional declarations in [Orders.lean](PrimeOrders/Orders.lean)
use the Lean theorem LFunction_ne_zero_of_half_lt_re in the GRH
package at cd181234705059a5719c24808d66945e79a23cab, src/Main.lean.
The other proofs keep their input explicit.

* [G](PrimeOrders/GRH.lean) is Dirichlet nonvanishing to the right
  of the critical line for every character of power-of-two modulus,
  away from the principal pole.
* [PaperSI](PrimeOrders/Primes/Grids.lean) is the mean square estimate
  on the original grid in the paper. It allows an arbitrary fixed
  logarithmic power. FullSI uses exponent six on the full range of
  real lengths and scales. G implies both estimates.
* [NE](PrimeOrders/Primes/Grids.lean) bounds the sum over reduced
  classes of the measure of starts of empty intervals. It gives the
  qualitative statements without using G or PaperSI.

## Statements

Names in [Orders.lean](PrimeOrders/Orders.lean) are in Young.PrimeOrders.
All other rows below use Young.PrimeOrders.Primes. File names in those
rows are relative to [PrimeOrders/Primes](PrimeOrders/Primes/).

| Paper | File | Declarations |
| --- | --- | --- |
| Theorem 1 | PrimeOrders/Orders.lean | orders_g, prime_orders, prime_64, prime_16, prime_4, prime_valuations |
| Theorem 1 | Quantitative.lean, Theorems.lean | orders_paper_si, joint_si, joint_g |
| Proposition 2 | FullSI.lean, GridTransfer.lean, Quantitative.lean | full_si, full_to_grid, paper_si_of_g |
| Theorem 3 | Quantitative.lean | misses_si, failures_si, misses_g, failures_g |
| Transfer for Theorem 3 | Success.lean, Matrix.lean | failures_subset, matrix_width |
| Corollary 4 | Quantitative.lean, Theorems.lean | smooth_of_g, uniform_g, uniform_failures |
| Proposition 5 | Alternate.lean, Theorems.lean | rare_ne, orders_ne, joint_ne |
| Limits of the test | Limits.lean | positive_length, unavoidable |

The [test definitions](PrimeOrders/Primes/Tests.lean) distinguish a
miss of the specified procedure from failure of matrix existence.
Both upper and lower bounds count test misses. Only the upper bounds
are asserted for failures of existence. The original grid under
PaperSI gives the factor (log x)^(-1/40) relative to x/log x. The
extended grid under G gives (log log x/log x)^(1/4). On this grid
the latter relative bound also holds at fixed valuation j uniformly
for 2^j at most a sufficiently small constant times sqrt(x)/log x.
The first test alone decides eligibility for the second test.

## Build and audit

Use Lean v4.38.0-rc2. The [manifest](lake-manifest.json) pins Mathlib
at 3b556f815b813d7d43e156c4ffc2c07abb413ce0 and all other dependencies.
From this directory run

```sh
./prepare.sh
lake build
lake env lean OrdersAudit.lean
```

The preparation script fetches the Mathlib cache, checks its targets
and applies the [compatibility patches](compat/README.md). The GRH
proof and its Tau Ceti dependency build from source. The project
includes the local import closure of [OrdersAudit.lean](OrdersAudit.lean).
It uses the proofs for the earlier papers in Young, WithBV and
ButsonTowers, the row construction in Eight and the factors in OddPart.
In particular, Young.Eight.finishRows is in Eight/FinishRows.lean.
The dyadic specialization of the GRH proof is in PrimeOrders/Closed.lean.

The audit prints the axioms of the declarations above, followed by
their statements and the main definitions. Each of the 26 lists is
exactly `[propext, Classical.choice, Quot.sound]`. No additional
hypothesis about prime counts or the construction is required.
