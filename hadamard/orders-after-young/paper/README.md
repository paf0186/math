# Hadamard orders after Young

[Version 2](v2/main.pdf) ([source](v2/main.tex)) | [Version 1](v1/main.pdf) ([source](v1/main.tex)) | Lean proofs for [version 2](../../../submitted-lean/hadamard-orders-after-young-v2/) and [version 1](../../../submitted-lean/hadamard-orders-after-young/) | [Hexagon 2612.09452](https://hexagonmath.org/2612.09452v2)

The full title is *Hadamard orders after Young: almost all multiples
of 64, prime targets, explicit bounds, and a formal verification of
Young's theorem*.

Young proved that real Hadamard orders have positive lower density by
adding widths of labelled weighing matrices. The paper shows that
almost every multiple of 64 is a Hadamard order, which gives lower
density at least $1/64$, and that order $16m$ suffices for a positive
lower proportion of odd $m$. It also gives order $4096P$ for almost
all primes $P$, and order $4P$ for almost all primes
$P\equiv1\pmod{64}$. A separate argument gives at least $2^{-1678}x$
distinct Hadamard orders up to $x$ for every real $x\ge1$. Lean
proves Young's theorem without hypotheses.

## Changes in version 2

Version 2 keeps the mathematics of the density and prime results and
updates the formal verification. Lean now derives Khale's zero-free
regions from the nonvanishing theorem for Dirichlet $L$-functions, so
the four asymptotic results need only Ter&auml;v&auml;inen's Theorem
1.1 as a hypothesis. All declarations cited in the version 1
verification tables are present and audited, and Lean also proves the
three results of Section 7 on complementary sequences. The text
adds the author's email and cites the notes on multiples of sixteen
(2612.09468) and on prime orders (2612.11821).

## Submitted versions

Version 1 was submitted to Hexagon on 27 December 2026 and version 2
on 29 December 2026, both by Patrick Farrell under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The
folders `v1` and `v2` hold the source files exactly as deposited:
each file matches the SHA-256 digest in Hexagon's source listing. The
PDFs are Hexagon's reading copies, downloaded on 29 December 2026,
not local builds.

Version 1 links to the Lean snapshot at commit
[514cc34](https://github.com/paf0186/math/tree/514cc34d7cf037eb1009772ab61e8814a96215ea/submitted-lean/hadamard-orders-after-young),
and version 2 to the one at commit
[4f61a5f](https://github.com/paf0186/math/tree/4f61a5f0ba1c0d4ef48c8b5d6ca2297955a85395/submitted-lean/hadamard-orders-after-young-v2).
Both snapshots stay fixed.
