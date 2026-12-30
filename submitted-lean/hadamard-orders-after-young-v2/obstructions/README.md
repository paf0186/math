# Restrictions on complementary sequences

The three theorems of Farrell, [Hadamard orders after Young](https://hexagonmath.org/2612.09452v1),
Section 7, have Lean proofs here. Each uses only Mathlib. The
[combined audit](Audit.lean) prints the definitions, statements and
axioms so that the hypotheses can be compared with the paper.

## Statements

All names in this table are in the namespace `Obstructions`.

| Result in 2612.09452v1 | Theorem | Source |
| --- | --- | --- |
| Theorem 7.1, integer horizon | `prefix_bound` | [Prefix](Obstructions/Prefix.lean) |
| Theorem 7.1, real cutoff | `prefix_bound_real` | [Horizon](Obstructions/Horizon.lean) |
| Theorem 7.2, count and failure of finite additive order | `finite_rules` | [FiniteRules](Obstructions/FiniteRules.lean) |
| Theorem 7.3, cyclic coefficient identities | `square_obstruction` | [Square](Obstructions/Square.lean) |

For Theorem 7.1 take N = floor X for an infinite word. For a word
of length L extend the word by zero and take N = min L (floor X).
Only letters with index less than N occur in the hypotheses and in
the prefix correlations. The bound is 3r times 1 + floor(log_2 X).

For Theorem 7.2, [Rules](Obstructions/Rules.lean) allows repeated
states and independently chosen inputs. A rule can have arity zero.
A vector determines its length by the quadratic of its state.
`System.Reach` describes finite derivations. `System.Valid` requires
a natural length for every reachable vector and the prescribed
length identity for every tuple of reachable inputs. The quadratic
is bounded below on the whole vector space. The bound counts each
reachable length once, including zero when present. For every k the
proof gives arbitrarily large integers that are not sums of at most
k reachable lengths.

For Theorem 7.3 work modulo z^n - 1. The coefficient of z^d in
V(z)V(z^(-1))^T is the sum of V(t+d)V(t)^T over residues t, since
each pair of exponents with difference d has this form. The theorem
rules out the identities with nI at zero and zero at all other
residues. The proof derives the block matrix identity from these
equations. There is no restriction on columns.

## Finite rules proof

Call a set sparse if its elements up to X admit finite covers of
size at most C(e) X^e for every e > 0 and all X >= 1.
[Counting](Obstructions/Counting.lean) proves the counting rules and
the assertion about sums. The following steps prove sparsity.

1. Freeze all but one input. On an unbounded state the resulting
   length map has nonnegative slope. Write a and b for the first
   two distinct reachable lengths. A positive slope is at least
   1/(b-a) since the two outputs are distinct integers. At zero
   slope replace the input by a. Thus an output y has a witness
   with each input bounded by a constant times 1+y. See
   [Levels](Obstructions/Levels.lean).
2. If some state is not sparse, take one minimal under reachability
   by positive slope affine maps among such states. Each nonsparse
   predecessor of that state admits a return map. The quadratic
   hull argument in [Center](Obstructions/Center.lean) supplies a
   common fixed value for all loops at the chosen state.
   [Transport](Obstructions/Transport.lean) gives compatible centers
   mu at its nonsparse predecessors, all at or below the respective
   minima.
3. Normalize a length n above a by (n-mu)/(b-mu). Replacing an
   input n above a in a nonsparse state by b leaves the output
   unchanged at zero slope. At positive slope the old normalized
   output is the new one times the normalized input. The new output
   stays above its minimum because b gives more than a.
   [Reduction](Obstructions/Reduction.lean) applies this identity
   one input at a time and then inducts on finite derivations.
4. [Factors](Obstructions/Factors.lean) counts the seeds and outputs
   of rules whose nonsparse inputs are restricted to a and b.
   The resulting normalized factors are sparse and at least one.
   [Products](Obstructions/Products.lean) bounds their products by
   summing negative powers over dyadic intervals and bounding finite
   Euler products. Undoing the normalization and adjoining the state
   minimum now contradicts the choice of a nonsparse state.

## Reproduction

This independent package pins Lean 4.38.0-rc2 and Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. In this directory run
the following commands with prebuilt Mathlib.

```sh
export LEAN_NUM_THREADS=4
lake exe cache get
lake build
for f in *Audit.lean; do
    lake env lean -j2 -DwarningAsError=true "$f" || exit 1
done
```

The clean build took 27.88 seconds with four workers
after cache preparation. Lake gave module system advisories for the
Mathlib imports. All six audits passed. Each of the nine axiom lists
for seven distinct theorems was `[propext, Classical.choice, Quot.sound]`.
