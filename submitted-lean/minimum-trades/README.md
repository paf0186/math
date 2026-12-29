# Minimum trades in Hadamard matrices

Patrick Farrell

This Lake project contains the Lean proofs for the paper. It runs
independently of the rest of the repository. The paper's appendix
lists the declarations supporting each result, including the two
interpretations of Question 3 of O Cathain and Wanless and the
weight bound in their Question 5.

[Switch.lean](Switch.lean) imports the proofs. [Audit.lean](Audit.lean)
checks the axioms of all the listed declarations. The smaller audit
files check particular groups of results.

## Verification

Install [Elan](https://github.com/leanprover/elan) and Git. With a
POSIX shell in this directory, run

```sh
mods=$(awk '/^public import Mathlib[.]/ {print $3}' Switch/*.lean)
lake exe cache get $(echo "$mods" | sort -u)
lake build
lake env lean Audit.lean
```

The [toolchain](lean-toolchain) selects Lean 4.38.0-rc2. The
[manifest](lake-manifest.json) pins Mathlib to
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The cache command fetches
the precompiled Mathlib modules used by the proofs.

The audit prints 221 entries. Four use only `propext`. The others
use `propext`, `Classical.choice` and `Quot.sound`. The finite checks
at orders 8, 12 and 20 use kernel reduction. They require no external
data or native decision procedure.

## Examples

The row codes in [Separate.lean](Switch/Separate.lean) use bit zero
for the first column. A set bit means a minus sign. The four-row
product distinguishes the two classes at order 20. The same encoding
gives an order 8 repair needing three rectangles in
[Obstruction.lean](Switch/Obstruction.lean) and an order 12 pair
attaining the gap in [Sharp.lean](Switch/Sharp.lean).

OpenAI Codex agents developed the proofs and formalization under
the author's direction. The paper gives the division of work and
the independent checks.
