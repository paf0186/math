# Signed symmetry in Young's construction

The proposed finite lemma holds. When the gap is a sum of three
squares, the starting matrix that controls the parity of the width
admits a signed exchange without duplication. The paired corrections
preserve that parity. The [proof](proof.md) checks the construction
and the [Lean endpoint](Signed.lean) includes the quaternary fill.

## Statements

The namespace is `Young.Eight.Rows.Signed`. The following theorems
refine Young 2612.10047, Theorem 2.1, with the same bound on width.
The cofactor application uses the width addition in Farrell
2612.11821, Section 6, with paired padding.

| Theorem | Conclusion |
| --- | --- |
| `signedWidth` | For a constant $C$ independent of all parameters, there is an odd $d'\le C B^2L^{14}$ and a signed $R(2n,4d')$ with a free involution on labels. |
| `cells` | With $H(4r)$ and $r\ge C B^3L^{14}$ there is a real Hadamard matrix of order $8nr$ in rotation cells. |
| `Cells.quaternary` | A real Hadamard matrix in rotation cells gives a fourth-root Hadamard matrix of half the order. |
| `quaternary` | With the same cofactor assumptions as for `cells`, there is a fourth-root Hadamard matrix of order $4nr$. |

Here `x` is the packet cutoff and Lean's `k` is the exponent in
$B=2^{k+1}$. Thus the gap denoted by $k$ in Young 2612.10047,
Section 4, is `u+1` in Lean. `Packets x k` supplies the common
packet order for all positive lengths at most `x`. The arithmetic
assumptions are `2 <= k`, `Dimensions x k 10 n e u Q` and
`10 <= Real.log u`. In particular $L=De$, $QL=n+u\le x$ and
$p=n-u-1$ is prime. The hypothesis `ThreeSquares (u+1)` asks
directly for three natural numbers whose squares sum to $n-p$.
No theorem about the distribution or existence of such representations
is assumed beyond this input. The density and prime counting
applications are separate.

[Basic.lean](Signed/Basic.lean) defines the signed action on an
actual matrix. The two signs on each orbit are opposite, so each
signed permutation squares to $-I$. The field `rotate` is the
entrywise form of $D_rW=WD_c$. The field `labels` gives the column
action. The sum of squares in `hits` is one at every seen label,
so the ternary entries give exactly one nonzero in that class.
[Interface.lean](Signed/Interface.lean) defines the intermediate
conditions. They are discharged in the final theorems.

## Proofs and audits

The [endpoint audit](Audit.lean) lists the final statements and
their axioms. [StatementAudit.lean](StatementAudit.lean) prints
the definitions of the parameters, matrices, actions and correction
hypotheses, and checks the frozen inputs. The remaining files check
the following parts.

| Proof | Audit |
| --- | --- |
| [Initial matrices and exceptional degrees](Signed/Start.lean) | [StartAudit](Signed/StartAudit.lean) |
| [Paired moves and exceptional cancellation](Signed/Correct.lean) | [CorrectAudit](Signed/CorrectAudit.lean) |
| [Direct sums](Signed/MatchSum.lean), [matching](Signed/Match.lean), [padding](Signed/MatchPadding.lean), [filling](Signed/MatchFill.lean) | [MatchAudit](Signed/MatchAudit.lean) |
| [Width bound](Signed/Assemble.lean) and [cofactor reduction](Signed/Finish.lean) | [AssembleAudit](Signed/AssembleAudit.lean) and [AssemblyAudit](AssemblyAudit.lean) |
| [Complex conversion](Signed/Quaternary.lean) | [Audit](Audit.lean) |

The integration run of [audit.sh](audit.sh) checked every file
above on Sookie. The [distinct axiom reports](Axioms.txt) name only
`propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Use Lean v4.38.0-rc2 and Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
The project imports `Young` and `ButsonTowers` from the after-Young
port at `6cc4b6b8849c652d30b47942ffa18b42e065cdc1`, and `OddPart`
and `Eight` from this repository's frozen
[prime-orders package](../../../submitted-lean/prime-orders/).
The setup creates ignored directory links in this package. Build
products stay under this package's `.lake`.

Use a private detached worktree for the port. From the root of this
math checkout, with the pinned commit available locally, these
commands build and audit the project.

```sh
port=$(pwd)/../signed-port
git worktree add --detach "$port" 6cc4b6b8849c652d30b47942ffa18b42e065cdc1
cd hadamard/primes-8p/signed-lemma
. ../../../tools/lean-env.sh
export LEAN_NUM_THREADS=4
./prepare.sh "$port/hadamard/after-young"
./audit.sh
```

The separate [local checks](check_signed.py) run with Python and
NumPy. They include nonzero mixed parities. Their scope and counts
are in the last section of [proof.md](proof.md).
