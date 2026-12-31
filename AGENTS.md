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
| `submitted-lean/<name>/` | Lean snapshots that earlier papers cite. Never change them; continue the work in a separate project. Newer papers cite commits of `main` instead ([GIT.md](GIT.md)) |
| `hadamard/references/` | The core reference set. Papers whose license allows redistribution are copied here; others are linked from the README and their reading copies go in the private repository `paf0186/hadamard-papers` (local clone `~/hadamard-papers`), which must stay private |
| `hadamard/notes/` | Shorter write-ups that are not papers |
| `hadamard/survey/` | The literature survey and table of orders |
| `hadamard/WATCH.md` | What the [daily Hadamard summary](https://github.com/paf0186/hadamard-digest) reports; edit it to steer the summary. How the summary works, and how to change and deploy it, is in that repo's README |
| `tools/` | `lean-env.sh` for Lean builds, `hexagon/` for deposits |

## How the work is done

Read the guide for what you are doing before you start:

| Guide | Covers |
|---|---|
| [RESEARCH.md](RESEARCH.md) | Research work from idea to paper: who decides, which model does what, proofs, statement checks, assessments, what a paper must say, writing rules, agent teams |
| [LEAN.md](LEAN.md) | Formalization conventions, the Lean pin, named hypotheses and the GRH theorem, audits, builds and their caches, Sookie and where results are kept |
| [GIT.md](GIT.md) | The two repositories, agent branches, integration into `main`, verification before pushing, backup, commit messages |
| [HEXAGON.md](HEXAGON.md) | Depositing a paper on Hexagon |

## Rules that always apply

- Every result worth keeping is formalized in Lean, and every formal
  result has an audit printing only `propext`, `Classical.choice` and
  `Quot.sound` ([LEAN.md](LEAN.md)).
- Write for a working mathematician in plain English, ASCII only, with
  no dash used as punctuation, and cite every claim by identifier and
  section or theorem ([RESEARCH.md](RESEARCH.md), Writing).
- End each commit message with `Assisted-by: <tool>:<exact model id>`,
  for example `Assisted-by: Codex:gpt-6.2-sol` or
  `Assisted-by: ClaudeCode:claude-opus-5-5`. Never add
  `Co-Authored-By`. Follow your brief on which branch to commit to;
  only the coordinator pushes ([GIT.md](GIT.md)).
- Deposit on Hexagon only when Patrick asks for it
  ([HEXAGON.md](HEXAGON.md)).
- Never use, print or commit credentials, including anything under
  `/home/paf/.config`.
