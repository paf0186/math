# Sign matrices with Gram error below 16n are within two entries of a Hadamard matrix

Patrick Farrell

This Lake project contains the Lean proofs for the note. It runs
independently of the rest of the repository. Every numbered result of
the note is stated by a declaration listed in [Audit.lean](Audit.lean),
which prints the definitions the statements use, each statement and its
axioms. The note's appendix maps each result to its declarations.

[NearMiss.lean](NearMiss.lean) imports the proofs, which are in
[NearMiss/](NearMiss/). The main statements are in
[Threshold.lean](NearMiss/Threshold.lean): the threshold theorem for
orders at least 12, the existence corollary for Mathlib's real Hadamard
matrices, the sharpness statements and the example at order 8. The
family is in [Family.lean](NearMiss/Family.lean) and
[Obstruction.lean](NearMiss/Obstruction.lean), the rectangle theorem in
[Matching.lean](NearMiss/Matching.lean), the distance bounds in
[Bounds.lean](NearMiss/Bounds.lean) and [Sharp.lean](NearMiss/Sharp.lean),
and the tensor traps of Mark in [Mark.lean](NearMiss/Mark.lean).

## Verification

Install [Elan](https://github.com/leanprover/elan) and Git. With a
POSIX shell in this directory, run

```sh
mods=$(awk '/^(public )?import Mathlib[.]/ {print $NF}' NearMiss/*.lean)
lake exe cache get $(echo "$mods" | sort -u)
lake build
lake lean Audit.lean
```

The [toolchain](lean-toolchain) selects Lean 4.38.0-rc2. The
[manifest](lake-manifest.json) pins Mathlib to
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The cache command fetches
the precompiled Mathlib modules used by the proofs.

The audit prints 40 axiom lists. Each is `propext`,
`Classical.choice` and `Quot.sound`. No theorem from a paper is
assumed. The checks at order 8 use kernel reduction and no native
decision procedure.

## Matrices given by masks

In `Eight.H`, `Eight.X`, `Mark.A` and `Mark.repaired` a matrix of order
8 is given by eight row masks: bit `j` of the mask of row `i` is set
exactly when the entry in column `j` is -1. Rows and columns are
numbered from zero.

OpenAI Codex agents and Claude Code developed the proofs under the
author's direction. The note gives the division of work.
