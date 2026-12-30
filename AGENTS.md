# Working in this repository

This repository holds Patrick Farrell's work on which orders admit a
real Hadamard matrix: papers deposited on Hexagon, the frozen Lean
proofs they cite, working notes, searches and a literature survey.
These instructions apply to every agent (Codex or Claude Code) working
here.

## Focus

Our focus is the line of work in the papers of Caden Young, Jeffery
Kline, Viktor Diakin and Patrick Farrell.
[hadamard/references/README.md](hadamard/references/README.md) lists
them, with each paper's result in a line and which of them cite
which. Copies of Young's, Kline's and Diakin's papers are in that
folder, and Farrell's are in their own folders under `hadamard/`.
Start from these papers: read the relevant ones before other
literature, and say how new work relates to them.

This is a starting point, not a boundary. Follow a lead into other
work whenever it bears on the questions. The survey in
[hadamard/survey](hadamard/survey/README.md) covers the wider
literature through 19 December 2026, and the references index ends
with the outside works these papers cite most.

The questions so far, as of 30 December 2026:
- Which orders Young's weighing matrix construction reaches: density,
  prime targets and the formal proofs (Young 2612.08633, 2612.10047;
  Farrell 2612.09452, 2612.09468, 2612.11821, 2612.11823).
- Partial Hadamard matrices and how close they come to full ones
  (Young 2612.00752; Kline 2612.07897, 2612.07927; Diakin 2612.00559,
  2612.10770).
- Repair and recovery of Hadamard-like matrices: how far a near miss
  is from a Hadamard matrix, and which moves reach one (Kline
  2612.04862, 2612.07930; Farrell 2612.11583;
  [hadamard/notes/repair-route.md](hadamard/notes/repair-route.md)).

## Layout

| Path | Contents |
|---|---|
| [hadamard/README.md](hadamard/README.md) | Index of folders and of the Hexagon papers |
| `hadamard/<topic>/paper/` | Each deposited paper, its source exactly as deposited. Do not edit; a new version is a new deposit |
| `submitted-lean/<name>/` | Lean snapshots that papers cite at fixed commits. Never change them; continue the work in a separate project |
| `hadamard/references/` | The core reference set |
| `hadamard/notes/` | Shorter write-ups that are not papers |
| `hadamard/survey/` | The literature survey and table of orders |

## Conventions

Formalization:
- Every result worth keeping is formalized in Lean.
- A hypothesis not yet proved in Lean, such as a theorem from a paper
  or an analytic estimate, is stated once as a named `Prop` and passed
  as an explicit hypothesis, never as an `axiom`.
- Each formal result has an audit file that prints its axioms. Only
  `propext`, `Classical.choice` and `Quot.sound` may appear.
- An axiom audit shows the proof is sound, not that the Lean statement
  is the paper's theorem. Before a result is called done, a fresh
  agent that has not seen the work compares the final statements and
  the definitions they rest on with the source.
- Import existing Lean rather than copy it, and build on another
  agent's work only at a commit hash.

Writing, in everything meant for the repository:
- Write for a working mathematician, in plain English: state the fact
  and the reason, with no slogans and no emphasis.
- ASCII only. Do not use a dash as punctuation; use a comma, a colon,
  parentheses or a new sentence.
- Cite every claim taken from a paper by identifier and section or
  theorem number. Claim novelty only against sources you have read,
  and name them.

Choosing a model, for whoever launches agents (Patrick, 2026-12-30):
- Research runs on Codex `gpt-6.3-astra`: new ideas, choosing which
  directions to pursue, assessing results for extensions and
  connections, and the new mathematics a project sets out to find.
  Brainstorms Patrick asks Fable for are the exception.
- Labor runs on Codex `gpt-6.2-sol`, which costs much less: all Lean
  work, including the owner of a Lean task; computations and searches,
  write-ups, statement checks, builds and audits. A research project's
  helpers are labor, and its Lean goes to them.

Commits and deposits:
- End each commit message with `Assisted-by: <tool>:<exact model id>`,
  for example `Assisted-by: Codex:gpt-6.3-astra` or
  `Assisted-by: ClaudeCode:claude-opus-5-5`. Never add
  `Co-Authored-By`. Follow your brief on which branch to commit to and
  whether to push.
- Deposit on Hexagon only when Patrick asks for it. The procedure, with
  its scripts, is [HEXAGON.md](HEXAGON.md).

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
