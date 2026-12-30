# Gram error at and above the repair threshold

The boundary has exactly two types from order twelve on. A parity
test distinguishes a unique nearby repair from a pair of matching
defects that force every repair to change at least a whole row's
worth of entries.

Let X be a square sign matrix of order n divisible by four. Write
A = XX^T - nI and B = X^T X - nI. The energy E is the sum of the
squares of all entries of A, equally of B. Distance counts different
entries in fixed labels. A claim about every Hadamard target does
not assume that a target exists.

The [Lean inventory](LEAN-STATUS.md) lists the audited statements,
checked computations and remaining external inputs.

## General results

Assume n >= 12. Each of the following results has a Lean proof.

* At E = 16n, if some pair on either axis has dot product two
  modulo four, there is a unique Hadamard matrix within two entries
  and its distance is two. Otherwise each defect is four times a
  signed perfect matching. In this case every target has distance
  at least n and no rectangle reversal lowers E. See
  [Boundary](Boundary.md), [Mixed](Mixed.md) and
  [Homogeneous](Homogeneous.md). At order eight there is also a
  distance four example, checked in Lean.
* For 16n < E < 32(n-4), every target is either three entries away
  or at least n-3 away. A single change followed by the boundary
  test or the strict threshold detects exactly when distance three
  is possible. Its energies are 24(n-3) + 32j for j = 0,1,2,3,
  keeping only those in the interval. Every Hadamard matrix gives
  all four values before this restriction. Neighbors of the known
  matching family attain j = 1 and j = 3 at minimum distances n-1
  and n+1 respectively. See [Spectrum](Spectrum.md).
* When both parity minorities have size three and E = 24(n-3),
  a change in their intersection gives the lower two edit level
  for n > 12. Thus the distance is three, with no rank assumption.
  See [Three](Three.md).
* Suppose n is four modulo eight. After independent signed
  permutations suppose both defects are +2 on the cut of four
  against n-4 and zero elsewhere. This is equivalent to the block
  replacement in [Hall](Hall.md) on a Hadamard matrix in Orrick's
  displayed Hall form. The energy is 32(n-4). The distance is ten
  at order twelve, 22 at order twenty and either n or n+2 above twenty. See
  [Distance](Distance.md) for the repair and first bounds,
  [Lower](Lower.md) for the exclusion of n-4,
  [Exception](Exception.md) for the exclusion of n-2 above order
  twelve and [Twelve](Twelve.md) for the ten entry construction. See
  [Twenty](Twenty.md) for the exclusion of distance twenty.

The full spectrum between the endpoints remains open in general.
An additional energy would have to occur far from every target.
The Hall result requires the indicated defects on both axes.
It does not classify the entire upper endpoint. We have not
settled which of the two remaining Hall distances occur above
order twenty.

## Finite results

The [census](census/README.md) is exhaustive at orders 8, 12, 16
and 20 for 0 <= E <= 32(n-4). It contains 56604 classes under
signed permutations of the two axes, with distance bounds meeting
in every case and a nearest witness for each class. Transposition
is checked separately. There is no sampling in these counts.

At order eight the boundary distances are two, four and eight.
In the open interval no additional energies occur through order
twenty. Four classes there have distance greater than three,
including a counterexample at order twelve to extending the result
on two minorities of size three. At order twenty all seven Hall
classes have distance twenty-two. The distance follows for every such
input from [Twenty](Twenty.md). [HallCensusAudit.lean](HallCensusAudit.lean)
also verifies seven pairwise inequivalent representatives and the
real rank of both positive Hall defects. The [marked choices](Marked.md)
give a checked upper bound of seven conditional on the three
Hadamard representatives covering order twenty. Coverage of the
full census still uses the external C++ and Python programs.
[OrientationsAudit.lean](OrientationsAudit.lean) proves that all positive
Hall inputs at twelve are equivalent and counts the 128 retained forms.
[CensusAudit.lean](CensusAudit.lean) checks each of the four distant
examples, as well as the occurrences of distances two and eight on
the order eight boundary. [HomogeneousAudit.lean](HomogeneousAudit.lean)
includes the distance four example.

Run the following from this directory with distinct scratch paths.
The second calculation enumerates the Hall forms separately using
the Hadamard representatives in the committed census.

    ./census/run.sh /path/to/scratch
    ./census/hall.sh /path/to/other/scratch

The [census instructions](census/README.md) describe the inputs,
canonical reduction, distance checks, tables and file format.

## Relation to the sources

* Henriksson, doi:10.5281/zenodo.24491094, Lemma 3.1 and Corollary
  3.2, gives the support bound and homogeneous lower bound. The
  [near-miss study](../THEOREMS.md) treats the strict threshold,
  gives a matching family and proves the matching obstruction to
  rectangle improvement. We use these results. The classification
  of equality, the recognition test and the intermediate results
  above address the next levels in Henriksson's Question 10.2 and
  question 4 of the repair memo.
* Mark, aiXiv 2611.03103, Theorem 2.1, quantizes the rank two
  energies. Proposition 2.4 gives the order eight rectangle used
  here. The cut hypotheses isolate a particular rank two pattern.
  The two directions of the Hall construction and the distance
  bounds concern this pattern. The intermediate results allow
  arbitrary rank.
* Orrick, arXiv:math/0507515v4, Section 3.5, equations (3.3) and
  (3.4), gives the Hall display. Question 5 of the repair memo
  proposes replacing the corner and wings. We recover that display
  from the two defects and verify the replacement in both directions.
  No assertion about normalizing an arbitrary quadruple is needed.
* Farrell, Hexagon 2612.11583, Sections 3 and 5, studies minimum
  trades and repair by one rectangle. Here the distance allows an
  arbitrary set of changed entries. For the obstruction to strict
  improvement we import the matching result cited in
  [Homogeneous](Homogeneous.md).

## Lean checks

The project pins Lean v4.38.0-rc2 and Mathlib 3b556f8. Lake imports
the [frozen threshold](../../../submitted-lean/near-miss-threshold/)
and the after-Young module Young.Widths. The relative link
[Levels/Study.lean](Levels/Study.lean) imports the branch study
root with the shared NearMiss modules supplied by the snapshot.
Keep this checkout layout and the link when moving the project.

From this directory fetch the Mathlib cache before building.

    . ../../../tools/lean-env.sh
    mods=$(awk '/^(public )?import Mathlib[.]/ {print $NF}' \
        Levels/*.lean ../../../submitted-lean/near-miss-threshold/NearMiss/*.lean \
        ../../../submitted-lean/hadamard-orders-after-young-v2/after-young/Young/Widths.lean | sort -u)
    lake exe cache get $mods
    ./audit.sh

[Levels.lean](Levels.lean) imports the final modules. The
[script](audit.sh) saves the build log and fourteen audit logs in
.lake/audits or a directory supplied as its argument. It checks
all 118 axiom reports against propext, Classical.choice and
Quot.sound. These files list the statements to compare with the
proofs above.

| Subject | Audit files |
| --- | --- |
| Matching and mixed cases, recognition | [Homogeneous](HomogeneousAudit.lean), [Mixed](MixedAudit.lean), [Boundary](BoundaryAudit.lean) |
| Intermediate energies | [Spectrum](SpectrumAudit.lean), [Three](ThreeAudit.lean) |
| Hall form and repair | [Hall](HallAudit.lean), [Distance](DistanceAudit.lean) |
| Sharp lower bounds and small order | [Lower](LowerAudit.lean), [Exception](ExceptionAudit.lean), [Twelve](TwelveAudit.lean), [Twenty](TwentyAudit.lean) |
| Census examples and supporting counts | [Census](CensusAudit.lean) |
| Rank and Hall representatives | [HallCensus](HallCensusAudit.lean), [Orientations](OrientationsAudit.lean) |
