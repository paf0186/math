# Git

How this repository and the private team repository are used. It
adjoins [AGENTS.md](AGENTS.md). The rules exist because papers cite
commits of this repository: a cited commit must stay reachable and
must hold exactly what the paper says.

## The repositories

| Repository | Local path | Contents |
|---|---|---|
| `paf0186/math` (public) | `/home/paf/math` | `main` is the published record: results, Lean, papers as deposited |
| `paf0186/hadamard-work` (private) | `/home/paf/hadamard-work` | The team directory on its `main`: briefs, notes, assessments, statement check reports. It also holds a backup of every agent branch as `agents/<task>` |

In `/home/paf/math` the remote `origin` is the public repository and
the remote `backup` is the private one.

## Agents

1. Each agent works in its own clone, `/home/paf/hadamard-work/<task>/math`,
   on a branch named for its task. A helper's branch is
   `<owner-task>-<piece>`. The clone is cut from `main`, or from its
   owner's branch, at a commit named in the brief.
2. Commit at every stable point. Work in progress may be committed.
   Commit only inside the clone, never in the team directory around it.
3. Never push, and never change another agent's clone or `/home/paf/math`.
4. An owner takes a helper's work by merging the helper's commit into
   its own branch, never by rebasing or copying files, and reruns the
   affected audits.
5. Use another agent's work only at a commit hash, fetched from its
   clone.

## Integration

Only the coordinator (Patrick, or the Claude session he names) writes
to `main` and pushes.

1. Merge a task into `main` only after its statement check has passed
   and its findings are fixed. Use `git merge --no-ff`, with the subject
   `Merge <task>: <what it adds>` and a body naming the statement check
   reports and the commit that was checked.
2. Before pushing, build every Lean project the merges touched, at the
   exact commit to be pushed, and rerun all of its audit files. Push
   only when they pass with the three permitted axioms. This applies
   even when the merged projects look independent.
3. Push with `git push origin main`. Never force-push, and never rebase,
   amend or reset a commit that has been pushed. A cited commit must
   stay in the history of `main`.
4. A paper cites Lean at a full 40-character commit hash that is already
   on `origin/main` (check with `git branch -r --contains HASH`). New
   papers do not make copies under `submitted-lean/`; the snapshots
   already there stay unchanged.
5. After a deposit, the paper's `main.tex` is never edited. A correction
   is a new Hexagon version from a new commit. See [HEXAGON.md](HEXAGON.md).

## Backup

`/home/paf/hadamard-work/backup.sh` fetches each clone's branch into
`/home/paf/math` as `agents/<task>`, commits the team directory, and
pushes both to the private repository. Do not create other `agents/*`
branch names by hand.

Run it after every merge into `main`, before ending a working session,
and at least hourly while agents are running. A task's clone may be
deleted once its branch is merged into `main` and backed up.

## Commits

- Subject line in the imperative, about 72 characters at most. The body
  says why. ASCII, and no dash used as punctuation.
- Last line: `Assisted-by: <tool>:<exact model id>`, for example
  `Assisted-by: Codex:gpt-6.2-sol` or
  `Assisted-by: ClaudeCode:claude-opus-5-5`. Never `Co-Authored-By`.
- Never commit credentials. Build outputs (`.lake`, `*.olean`) stay out
  of git. Large results go to Sookie as [LEAN.md](LEAN.md) describes,
  with a README naming the commit that produced them.
- The team directory is committed by `backup.sh` and by the coordinator
  for briefs and the backlog. Nested git repositories inside it are
  excluded automatically.
