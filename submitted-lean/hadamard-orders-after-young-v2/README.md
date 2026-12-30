# Hadamard orders after Young, version 2

These are the Lean sources for Appendix A of Patrick Farrell's
*Hadamard orders after Young*. The positive density theorem of Young
(2612.08633v1, Theorem 1.1) and the three restrictions in Section 7
use no analytic hypotheses. The four asymptotic conclusions in
Sections 3 to 5 take Teravainen's Theorem 1.1 (arXiv:2610.03707v2).
The explicit bounds in Section 6 take separate prime estimates.

The [main audit](after-young/BV/AfterYoungAudit.lean) prints the
statements and axioms for the four conclusions and the derivation of
Khale's two regions (arXiv:2210.06457v1, Theorem 1.1). The proof uses
nonvanishing for every Dirichlet character, including imprimitive
characters. The [status record](after-young/STATUS.md) gives the
axioms and the hypotheses of the individual results.

## Contents

The directories below form one source distribution. Keep them side
by side. None requires the sources of the first submission.

| Directory | Contents |
| --- | --- |
| [after-young](after-young/README.md) | Main library, pinned dependencies and compatibility patches |
| [after-young-restore](after-young-restore/README.md) | Inventory for 2612.09452v1, Appendix A, restored declarations and mesh check |
| [teravainen](teravainen/plan.md) | Reduction of the remaining input to eight estimates and the applications at order 17 |
| [tera-sieve](tera-sieve/README.md) | The mixed Cramer sum for the reduction |
| [tera-primes](teravainen/primes-inputs.md) | Maximal cutoff and progression estimates for the reduction |
| [obstructions](obstructions/README.md) | Prefixes, finite rules and square multipliers |

The [reduction audit](teravainen/bridge/BridgeAudit.lean) states
the eight hypotheses and gives both the full family implication and
the applications at a single order. The estimates remain hypotheses.
The [Section 7 audit](obstructions/Audit.lean) prints the definitions
of the rules and the statements of all three restrictions.

## Build and audit

Use elan with Lean 4.38.0-rc2, Git, Bash, Python 3.11 or later,
curl and sha256sum. Run the commands below from a fresh copy of this
directory. They use the committed manifests. The preparation script
downloads Mathlib at 3b556f815b813d7d43e156c4ffc2c07abb413ce0, Tau
Ceti and riemann-hypothesis from their source repositories and uses
their upstream build caches. It checks the Mathlib and GRH targets
with Lake's `--no-build` option. Stop if preparation fails.

```bash
set -e
export LEAN_NUM_THREADS=4
cd after-young
./prepare.sh
lake build
for f in *Audit.lean BV/*Audit.lean; do
    lake env lean -j1 "$f"
done

cd ../after-young-restore
mkdir -p .lake
ln -s ../../after-young/.lake/packages .lake/packages
lake env python3 check.py

cd ../teravainen
python3 use-port.py ../after-young
lake env bash check.sh
lake env bash ../tera-primes/check.sh
(cd bridge && lake env bash check.sh)

cd ../obstructions
mkdir -p .lake
ln -s ../../after-young/.lake/packages .lake/packages
lake build
for f in *Audit.lean; do
    lake env lean -j2 -DwarningAsError=true "$f"
done
```

The two symbolic links share packages inside this distribution.
The reduction uses the same pins through Lake package overrides.
The primes check fetches one external proof at a fixed revision and
verifies its SHA256 before compiling it. The compatibility patches
are local changes to the arithmetic packages. Lake may report those
changes and advise using the Lean module system.

The audits check dependencies of proofs against compiled imports.
They do not independently verify the upstream caches. The only
axioms reported are `propext`, `Classical.choice` and `Quot.sound`.
Some declarations use fewer. No additional axiom comes from GRH.
