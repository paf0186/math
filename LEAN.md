# Lean

How results are formalized and built here. It adjoins
[AGENTS.md](AGENTS.md); the research workflow that decides what gets
formalized is [RESEARCH.md](RESEARCH.md).

## Conventions

- Every result worth keeping is formalized in Lean. Patrick prefers a
  Lean statement checked against the claim to a refutation run.
- Use the current pin, Tau Ceti's: Lean v4.38.0-rc2 with Mathlib
  3b556f8 (30 December 2026). Follow Tau Ceti as it moves.
- A hypothesis not yet proved in Lean, such as a theorem from a paper
  or an analytic estimate, is stated once as a named `Prop` and passed
  as an explicit hypothesis, never as an `axiom`. State it exactly as
  its source states it.
- When the hypothesis has since been proved in Lean, discharge it. The
  generalized Riemann hypothesis for Dirichlet L-functions is a theorem:
  `LFunction_ne_zero_of_half_lt_re` in the `riemann-hypothesis` package
  (Alpoge and Lean community contributors, revision cd18123,
  `src/Main.lean`). `submitted-lean/prime-orders/PrimeOrders/Closed.lean`
  and `hadamard/primes-8p/package/Package/Closed.lean` show how results
  proved from the dyadic case are stated without it.
- Each formal result has an audit file that prints its axioms. Only
  `propext`, `Classical.choice` and `Quot.sound` may appear. No `sorry`
  and no `native_decide`.
- An axiom audit shows the proof is sound, not that the Lean statement
  is the claim. Before a result is called done, a fresh agent that has
  not seen the work compares the final statements and the definitions
  they rest on with the claim ([RESEARCH.md](RESEARCH.md), statement
  checks).
- Import existing Lean rather than copy it. Build on another agent's
  work only at a commit hash ([GIT.md](GIT.md)).
- Each project keeps an inventory saying, for each claim, whether it is
  formal (with the declaration and audit file), a certified computation
  in Lean, or on paper (with the reason). Examples:
  `hadamard/near-miss/levels/LEAN-STATUS.md`,
  `hadamard/repair-library/LEAN-STATUS.md`,
  `hadamard/primes-8p/package/status.md`.
- Mathematical symbols in Lean source are fine; the ASCII rule covers
  prose, comments and commit messages.

## Builds keep their outputs

Most of a Lean build here is spent on dependencies that several
projects share: Mathlib and, for the after-Young work, packages such
as BombieriVinogradov, GRH, PrimeNumberTheoremAnd and TauCeti. The
after-Young snapshot took about 41 minutes from scratch. Builds
therefore keep their compiled outputs in shared caches, and a later
build with the same inputs restores them.

- Source `tools/lean-env.sh` before every `lake` or `lean` command.
  It turns on Lake's artifact cache (`LAKE_ARTIFACT_CACHE=true`),
  which stores every compiled module keyed by its inputs, and
  `LAKE_RESTORE_ARTIFACTS=true`, which copies cached outputs into the
  work tree so that `lake env` and the audit files find them. On
  Sookie it also selects the toolchain and caches described below.
- Get Mathlib with `lake exe cache get`. Never build Mathlib from
  source.
- Never delete a cache or a toolchain: `~/.elan`, `~/.cache/lake` and
  `~/.cache/mathlib` on this machine, and everything under
  `/mnt/data/paf/lean` on Sookie. Delete only your own work tree when
  you finish. Clearing a cache is Patrick's decision, made when a
  pin is retired.
- Reuse needs identical inputs: the same Lean toolchain, Mathlib
  revision and dependency revisions. Use the current pin, which is
  Tau Ceti's (Lean v4.38.0-rc2 and Mathlib 3b556f8 on 30 December
  2026). For dependencies another project already uses, copy that
  project's revisions from its `lake-manifest.json` rather than
  taking newer ones.
- The cache works: on 30 December 2026 a second fresh build of the
  after-Young snapshot compiled nothing and took 20 seconds, against
  91 minutes the first time. That first build, with the README's
  `LEAN_NUM_THREADS=4`, ran only four Lean processes at a time, so
  most of the cores it was given sat idle. For a build nobody is
  waiting on, set `LEAN_NUM_THREADS` to the number of cores you were
  given.
- The after-Young snapshot's `prepare.sh` still downloads Tau Ceti and
  GRH into the work tree on every run (about 11 of its 14 minutes),
  because its GRH scripts set their own cache directory. This is a
  property of the frozen snapshot; do not change it there.

## Where to build on Sookie

Sookie is the host for large builds and computations. Access is in
the `sookie` skill or your brief. It is shared, so check `uptime` and
`free -g` before a job and cap it with `taskset`. Its storage:

| Path | Disk | Use |
|---|---|---|
| `/mnt/data/paf/lean` | HDD, about 3.4 TB free | The Lean toolchain, the Lake and Mathlib caches (`env.sh` sets them), logs, and work trees in `builds/` for builds nobody is waiting on, such as filling the cache or rerunning an audit |
| `/var/cache/ltvm/paf/<task>` | NVMe | Work trees for builds someone is waiting on. The caches stay on the HDD. Delete the work tree when done |
| `/mnt/data/paf/hadamard/<task>` | HDD | Large results to keep: search output, census data, logs. Each directory gets a `README.md` naming the commit and command that produced it and how to regenerate it |

Small results belong in git. Sookie's home directory is nearly full:
keep nothing large in `~` there.

## Keeping results

When something took real computation, move it to the HDD rather than
delete it. Delete only scratch that is cheap to regenerate.
