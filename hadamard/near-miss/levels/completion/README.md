# Completing one row from each matched pair

A matching defect on both axes does not guarantee that any choice
of one row per pair can be completed to a Hadamard matrix. Short
integer vectors give an upper bound on how many rows one can add
to each choice. The bound is sharp for two explicit examples.

Let X be a sign square of order n = 4q, q >= 2. Each row of
XX^T - nI has one nonzero entry equal to 4 or -4, and likewise
for X^T X - nI. A transversal takes one row from every matched
pair of rows. These rows are mutually orthogonal. We ask for a
Hadamard matrix agreeing with X on the chosen rows in their
original positions. All other entries may change.

The [Lean inventory](../LEAN-STATUS.md) lists the audited statements,
checked computations and remaining external inputs.

## Counterexamples

The table gives the maximum over every transversal of the indicated
square. Each upper bound is proved for every choice, and explicit
added sign rows give equality. A set bit of the mask chooses the
second row of its pair, starting with bit zero. The links give the
input data, certificate format and generation method.

| Order | Kept rows | Most added rows | Attaining mask | Certificate |
| ---: | ---: | ---: | ---: | --- |
| 32 | 16 | 8 | 464 | [Short odd vectors](certificate/) |
| 36 | 18 | 10 | 21402 | [Residues modulo sixteen](odd/) |

In particular the answer is negative for both parities of q.
The order 32 failure is the first. [FirstAudit.lean](../FirstAudit.lean)
checks this statement for all eligible orders without a census
hypothesis. See [the certificate](wide/Support.md) for the coverage
proof through order 24 and [the obstruction](Ternary.md) at 28.

## General results

[Proof.md](Proof.md) gives the arguments and precise definitions.

* Every input has a normal form from complementary ternary matrices
  U,V of order 2q and weights a = q-1 and b = q+1. The transversal
  is specified by diagonal signs S. The form is reversible, including
  the correspondence with a completion in the original labels.
* For any q, distinct possible added rows up to sign are automatically
  orthogonal. The line count therefore gives the exact maximum for a
  fixed choice. The criterion uses integer c,d with Vc = -S U d,
  squared length a for c and uniform parity of the entries of
  [c+d,c-d]. It suffices to count the c up to sign.
* For even q, the lattice of integral c admitting integral d is
  unimodular with product (c.x)/a. The equality with its dual holds in the ambient real space.
  Its units need no further test.
  A choice is completable exactly when this lattice is isometric
  to the ordinary integer lattice.
* For even q there is an exact congruence for simultaneous changes
  of signs preserving a given unit. The individual tests suffice
  under independence modulo the primes dividing a. This applies
  to any two changes, and to any three if three does not divide a.
* At any q a factorization of the entrywise sign ratios of VU
  and UV, with equal magnitudes, gives an explicit completion.
  This includes commuting pairs. There is an example at order 12.
  A separate [ternary quadratic sum](Ternary.md) excludes matching
  inputs at orders 20 and 28.

## Computations

[Small orders and samples](wide/) gives algorithms, scripts, all
counts and row witnesses. The results below are finite computations
with the specified coverage. The two sharp counterexamples and the general results in the
preceding sections have Lean proofs. The search programs also supply the counts below.
[FirstAudit.lean](../FirstAudit.lean) verifies the matching class
counts through 16 independently. [SmallAudit.lean](../SmallAudit.lean) checks
all choices for the displayed representatives at 8, 12 and 16, and
one successful choice on each of 74 distinct normalized pairs at 24.
It also checks that any full choice exhausts the possible added
lines and that k distinct lines suffice for a partial extension by k rows.
[SigningAudit.lean](../SigningAudit.lean) checks sign normalization,
the exhaustive search for orthogonal signings, and its connection to
the full extensions. [PrefixAudit.lean](../PrefixAudit.lean) checks
the coverage of the unsigned support search, including every row
and column permutation used to reduce a prefix.

* Orders 8, 12, 16 and 20 use the [full census](../census/).
  There is one matching class at each of the first three orders,
  and every transversal completes. There is none at order 20.
* At order 24 exhaustive support and signing generation gives
  74 normalized inputs, each with a completing transversal.
  They are not claimed pairwise inequivalent.
* At order 36 a search exhausts a family of pairs built from
  circulant blocks. Eleven of the twenty reduced inputs have no
  completing choice. At orders 32 and 40 the samples use a single
  sign word per periodic autocorrelation vector. One of seventeen
  inputs at order 32 and four of 102 at order 40 fail. All masks
  were tested on these inputs. No census is claimed from order
  32 onwards.

[Paths and permutations](search/) gives the additional experiments.
On the study's order 32 records 800000 and 800001, allowing at
most two signs to change at a time leaves six and eleven starts
respectively with no nondecreasing path to a full choice. Three
signs suffice from every start on both records. Some steps must
replace old lines. The prescribed block permutations, shifts and
reversals fail the product magnitude test on all nineteen study
inputs at orders 24 and 32, even though eighteen admit completion.
These are exhaustive tests of those move sets on those inputs.

## Relation to the original questions

Section 1 of the second repair memo proposed the pair reduction,
the even q lattice and sign change tests, and the product
construction. It tested single changes on two inputs. The proofs
here establish the criteria, extend line counting to odd q, give
the small set independence tests and disprove universal completion
with explicit bounds valid for every choice.

The [threshold study](../../THEOREMS.md), statement 3 and
"Equality examples", gives a skew construction with a particular
repair. See also Farrell, Hexagon 2612.11970, Theorem 1.3 and
Section 6. The present question permits arbitrary changes on the
discarded rows. It is separate from shortest distance and the
rectangle problem in Farrell, Hexagon 2612.11583, Section 5,
Theorem 3. The order 32 input is the study's record 800015 from
the array in Getting stuck, Hexagon 2612.04791, Section 9,
Theorem 9.1. Its obstruction to every transversal, the order 36
example and the counts here concern completion of the selected
rows. We make no general priority claim.

## Lean and reproduction

Use the [levels project](../README.md) with its relative paths,
Lean v4.38.0-rc2 and Mathlib 3b556f8. The aggregate module
[Levels.Completion](../Levels/Completion.lean) imports the
matching results and the branch study together with Young.Widths.
The threshold definitions come from the frozen snapshot. Run the
following from the parent directory of this README. Fetch the
Mathlib cache before building.

    . ../../../tools/lean-env.sh
    mods=$(awk '/^(public )?import Mathlib[.]/ {print $NF}' \
        $(find Levels -name '*.lean') \
        ../../../submitted-lean/near-miss-threshold/NearMiss/*.lean \
        ../../../submitted-lean/hadamard-orders-after-young-v2/after-young/Young/Widths.lean | sort -u)
    lake exe cache get $mods
    ./completion/audit.sh

The [audit script](audit.sh) writes a build log and one log for
each file below in .lake/completion-audits or a directory given
as its argument. It checks all 146 axiom reports and accepts only
propext, Classical.choice and Quot.sound. The data checks use
kernel reduction. Neither search programs nor externally supplied
lemmas are trusted to prove the two failures.

| Statements | Audit files |
| --- | --- |
| Pair, addition equations, lattice and units | [Completion](../CompletionAudit.lean) |
| Expansion, sign choices, normalization and transport | [Transversal](../TransversalAudit.lean), [Normal](../NormalAudit.lean) |
| Line count for all q | [Parity](../ParityAudit.lean) |
| Changing choices and product construction | [Move](../MoveAudit.lean) |
| Order exclusions | [Ternary](../TernaryAudit.lean) |
| Partial extensions and the short vector bound | [Bessel](../BesselAudit.lean) |
| Order 32 pair, eight additions and conditional bound | [Bound](../BoundAudit.lean) |
| Order 32 finite cover and unconditional Counterexample.failure | [Witness](../WitnessAudit.lean), [Failure](../FailureAudit.lean) |
| General residue bound, order 36 cover and unconditional Odd.failure | [Odd](../OddAudit.lean) |
| Small orders, partial extensions and uniqueness | [Small](../SmallAudit.lean) |
| Independent sign changes and exhaustive signings | [Signing](../SigningAudit.lean) |
| Coverage of the support search | [Prefix](../PrefixAudit.lean) |
| First failure, smaller orders and matching classes through 16 | [First](../FirstAudit.lean) |
