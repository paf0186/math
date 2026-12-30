# Working in this repository

Instructions for any agent (Codex or Claude Code) that builds Lean
here or runs large computations for this work.

## Lean builds keep their outputs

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
