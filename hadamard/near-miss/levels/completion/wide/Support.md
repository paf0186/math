# Certificate for the first failure

The least eligible order with a matching input that has no
completing transversal is 32. The proof of minimality checks all
inputs directly in Lean. It uses neither a classification of
Hadamard matrices nor the completeness of a census.

[FirstAudit.lean](../../FirstAudit.lean) checks the statement
`Small.first_failure`. The eligible orders are multiples of four
starting at eight. The predicate `Extends` asks for a Hadamard
matrix agreeing on at least one row from each matched pair.
The following are the ingredients for the lower orders.

* At eight the lattice modulus is one. The identity matrix supplies
  a basis for every choice.
* At twelve and sixteen every choice succeeds. The stronger
  `Small.every_selection` allows any prescribed orthogonal subset
  of rows at eight, twelve or sixteen. The proof signs the matrix
  back to the original labels after completing the choice.
* At twenty and twenty-eight the ternary obstruction rules out
  matching inputs.
* At twenty-four `Small.all_twenty_four` proves existence of a
  successful choice for every complementary pair. This includes
  pairs where some choices fail.

The theorem `Small.below32` combines the cases. At 32 it uses
`Counterexample.failure` from [FailureAudit.lean](../../FailureAudit.lean).

## Unsigned supports

The checker in [Support](../../Levels/Completion/Small/Support/)
uses the same two matrices U and V as [the pair reduction](../Proof.md).
A row of U has q-1 nonzeros. Distinct rows have even support overlap
because their dot product is zero. These are the only two restrictions
used in the search for unsigned supports. In particular the search
does not need to sort columns or to track column weights.

After k rows, encode the support by an array of k bit masks. Start
with the empty array. In every extension the new row must have the
right weight and even overlap with all earlier rows.
`Prefix.weight_bit` and `Prefix.odd_bit` evaluate the corresponding
truth tables at an arbitrary bit vector. The tables have one bit per
possible row. For each prefix the checker requires that every bit
of the right weight is either excluded by an odd overlap or covered
by a supplied edge. It checks both permutations on each edge and
compares every entry with the designated next prefix. The same
permutations are applied to U and V. They preserve completion and
carry arbitrary choices bijectively to choices of the new pair.

The table gives the sizes of the successive lists of prefixes,
starting after the first row. These are lists sufficient for coverage.
The certificate requires no claim of pairwise inequivalence.

| Order | Prefix counts |
| ---: | --- |
| 12 | 1, 2, 3, 4, 5, 7 |
| 16 | 1, 2, 3, 5, 3, 3, 1, 1 |
| 24 | 1, 3, 9, 31, 77, 172, 186, 143, 46, 21, 6, 4 |

[PrefixAudit.lean](../../PrefixAudit.lean) checks the induction.
`Prefix.pick_row` finds an edge for the actual new row.
`Prefix.move` transfers success back to the original labels.
`Prefix.step` proves a whole stage from the next one. At full width
`Prefix.both` recovers the two complementary supports.

## Signings and full extensions

[SigningAudit.lean](../../SigningAudit.lean) checks the independent
sign changes of U and V. It also checks that each normalized signing
appears in the row search. For twelve, six of the seven final
supports have no orthogonal signing of U. The remaining support
gives two pairs. At sixteen there are six pairs. For both orders
[Short.lean](../../Levels/Completion/Small/Short.lean) checks
explicit added rows for every mask on every output pair. The
tests in `Prefix.finish` also cover supports with no outputs.

At twenty-four the four final supports are the supports of the
[separate search](README.md). The proof checks every normalized
pair against the 74 records with their explicit full extensions.
Thus an error in the external programs could change an experimental
count, but could not supply a missing case in the minimality proof.

## Signed equivalence at the first three orders

The same support reductions also give the counts of matching classes.
[FirstAudit.lean](../../FirstAudit.lean) checks `Small.Orbit.one8`,
`one12` and `one16`. Each statement exhibits a matching sign square
and gives signed permutations taking any matching input of that order
to its entries. This part also uses the order eight support search.
Each row there selects one unused column, so a single column swap
at each step suffices.

[Orbit.lean](../../Levels/Completion/Small/Orbit.lean) tracks the
original square throughout the prefix and signing steps. A sign change
on just the U part swaps the corresponding two rows or columns.
Changing both parts negates the two rows or columns.
[OneClass.lean](../../Levels/Completion/Small/OneClass.lean) checks
the remaining permutations and signs between the terminal pairs.
Thus no assumption about completeness of the census is required.

## Regeneration

From this directory use the same nauty 2.8.9 build as in
[the original search](README.md). The following commands write to
a fresh directory. Set `NAUTY` to the directory holding nauty.h
and nauty.a.

    out=$(mktemp -d)
    g++ -O3 -std=c++20 -mpopcnt -I"$NAUTY" prefixes.cpp \
        "$NAUTY/nauty.a" -o "$out/prefixes"
    "$out/prefixes" > "$out/prefixes.txt"
    python3 -B prefixes.py "$out/prefixes.txt" "$out"
    python3 -B short.py > "$out/Short.lean"
    src=../../Levels/Completion/Small
    cmp "$out/Short.lean" "$src/Short.lean"
    for f in Stages Early Layer{0..7} Data; do
        cmp "$out/$f.lean" "$src/Support/$f.lean"
    done

The prefix generator uses nauty to find permutations. Only the
explicit permutation checks enter the Lean proof. The search data
are split by stage to limit memory during kernel reduction.
