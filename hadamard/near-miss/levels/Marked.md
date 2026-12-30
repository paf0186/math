# The Hall class count at order twenty

There are seven classes with the prescribed Hall defects, assuming the
classification of Hadamard matrices at this order. The upper bound
uses a set of four rows of a repaired matrix and one distinguished
column. This leaves a much smaller computation than listing the
outputs of the inverse construction in [Distance](Distance.md).

The input `Marked.Classified` is that every Hadamard matrix of order
twenty is equivalent by independent signed row and column permutations
to one of the three specified bases. See Orrick, arXiv:math/0507515v4,
Section 6. The bases are the Hadamard rows of the [census](census/).
[HallCensusAudit.lean](HallCensusAudit.lean) prints their entries as
row masks, prints the hypothesis and checks `Marked.exact_seven`.
The existence of seven inequivalent examples and the [distance
theorem](Twenty.md) hold without this input.

## Marked choices

Take the repair with corner V and lower wing Q from [Distance](Distance.md).
Mark the four small rows R and column zero of the corner, called k.
The products of the four entries on R are +1 on the four corner
columns and -1 elsewhere. Column signs do not change these products.
Row signs multiply all of them by the same sign. Thus the columns
where the product agrees with column k are exactly the corner.

On each base try every four-element subset of rows. When the products
split the columns four against sixteen, try each column in the smaller
part as k. There are 1140 choices per base. The checker needs only
the following numbers of starting choices.

| Base in the Lean audit | Choices checked | Starting choices |
| --- | ---: | ---: |
| base0 | 1140 | 3 |
| base1 | 1140 | 3 |
| base2 | 1140 | 1 |

[Parity.lean](Levels/HallCensus/Parity.lean) proves that the loops
over increasing indices cover every eligible mark. A certificate
gives a parent for every choice except the starting choices.
[MarkProof.lean](Levels/HallCensus/MarkProof.lean) checks that each
parent has smaller depth and that a signed automorphism of the base
takes its row set and column to those of the child. The permutations
and signs are checked on every matrix entry. No assumption on the
generators or the size of the automorphism group enters the proof.

## Recovery from a mark

Let H be the base. Form the quantity

    H(i,k) H(i,j) sum_{l in R} H(l,k) H(l,j).

All row and column signs cancel. In the repaired labels, column k
is negative on R and positive on all other rows. For j outside the
corner, the small rows sum to two in that column. Thus this expression
is twice the positive form's entry on R and minus twice that entry
on the other rows. This recovers the outside columns, up to the
common relabelling and global sign of the positive form.

Each missing column corresponds to one small row s. Its entries on
the small rows are +1 except for a minus at s. On any large row i,
its entry is half the inner product of rows i and s restricted to
the outside columns, by the field sums. Thus a single mark determines
at most one class. [Recover.lean](Levels/HallCensus/Recover.lean)
and [Unique.lean](Levels/HallCensus/Unique.lean) prove these identities
and produce the signed equivalence. [Reduction.lean](Levels/HallCensus/Reduction.lean)
transports each input to a starting choice. [Classification.lean](Levels/HallCensus/Classification.lean)
uses the seven inequivalent examples to show that their classes exhaust
the possibilities.

## Reproduction

The checked data are in [Base0](Levels/HallCensus/Base0.lean),
[Base1](Levels/HallCensus/Base1.lean) and
[Base2](Levels/HallCensus/Base2.lean). The [checker](Levels/HallCensus/Marks.lean)
stores the row mask in the low twenty bits and the pivot in the next
five. The remaining fields are the parent index, generator index and
depth. At depth zero the parent index names a starting choice.

To regenerate the files from this directory, set NAUTY to a build
of nauty 2.8.9 as in [the census](census/README.md). The first
command below sets up a fresh output directory. The Hall script
extracts the bases from the saved census.

    out=$(mktemp -d)
    ./census/hall.sh "$out"
    g++ -std=c++20 -O2 -mpopcnt -I"$NAUTY" census/mark_generators.cpp \
        "$NAUTY/nauty.a" -o "$out/generators"
    "$out/generators" < "$out/had20.txt" > "$out/autos"
    python3 -B census/marks.py "$out/had20.txt" "$out/autos" "$out"
    for i in 0 1 2; do
        cmp "$out/Base$i.lean" "Levels/HallCensus/Base$i.lean"
    done

The 52416 distinct labelled outputs of the earlier inversion are
a separate external count. The proof above does not need that count.
